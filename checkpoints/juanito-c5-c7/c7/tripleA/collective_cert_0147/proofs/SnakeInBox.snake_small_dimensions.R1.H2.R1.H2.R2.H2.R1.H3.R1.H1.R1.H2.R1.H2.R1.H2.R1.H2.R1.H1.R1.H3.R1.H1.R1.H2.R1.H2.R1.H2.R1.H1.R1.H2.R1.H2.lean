import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc3d8023c)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1388c0)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf0dda256)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14c868)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x12589a)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x134e6227c)) (leaf 0x1e23bc68871))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x106605262)) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x13623c4688b) (leaf 0x1fe3ec5f8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xd1d9c244)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12964b494)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12e8ac)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x181efc2a8)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x128820)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x149e8c288)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x110619268)) (leaf 0x1c236464899)) (.fork (leaf 0x16a2744a885) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 5 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 37 7 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 24 5 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 34 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 43 7 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xcad8e240)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13a844)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf55e33c4)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1706d95b0)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xdedb636a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13ee764ea)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x133836)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a625c4a893) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd5da4346)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13d84a)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xffdf825e)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x2bb)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xea5cd252)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x1546a128e)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x115623444)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1762744d893) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 54 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 13 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(start h 5 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 46 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xc758730c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11fe38270)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xf35df258)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x14e86c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x140850)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10960b264)) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2344280d) (leaf 0x2023fc7c8f7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xd3da0246)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12c651278)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xfc5f13e0)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1578fe)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe75c738c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x14fe9828c)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x1921a42c849) (leaf 0x11361f43c)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1b22644a889) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 31 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 10 2 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 45 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 100] (by decide)),(prev h 28 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xce595242)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x126e46274)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x152874)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12781e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1438d6)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x10d613424)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd85a9350)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x13165b27a)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1035ff260)) (leaf 0x1de37c6788f)) (.fork (leaf 0x1922a444885) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xeddd4254)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x14a864)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0x13783e)) (leaf 0x1c237c6785f)) (.fork (leaf 0x17626c4581b) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 11 4 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc4d82302)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e635270)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14d86a)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xdbdb024a)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x136e6627e)) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1328b4)) (leaf 0x1ae35469853)) (.fork (leaf 0x19626c4788b) (leaf 0x2023e4708d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xd2d9e244)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12a64d498)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfb5ef25c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x1857032aa)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xe5dc4386)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14ce9228a)) (leaf 0x2023e474879))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13583a)) (leaf 0x1f236464899)) (.fork (leaf 0x16e2644b893) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 34 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 15 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x121892)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x124e42482)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x173ee05be)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xe05b924c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x141e7c284)) (leaf 0x1111f7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10c611420)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a626c4b893) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd75a7248)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13065927a)) (leaf 0x10e1ed))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1015fb260)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x1922a444887) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xec5d1254)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10416f) (leaf 0x1576a7290)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x11762726c)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 33 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 55 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 11 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 36 5 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 17 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 47 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x120890)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x121e3c272)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf45e13c0)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14f86e)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12681c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13b66f280)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x10a60d264)) (leaf 0x1aa34c62895)) (.fork (leaf 0x19e27c4780f) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd4da2342)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x12d653278)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xfddf425e)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x2b3)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1298a2)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x1478de)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x114621440)) (leaf 0x1f636c6989b)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 10 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 35 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 22 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(start h 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x122894)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x128649490)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf8dea25a)) (leaf 0x1121bf)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1538f6)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe2dbe24e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x144858)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x10e615428)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd95ab354)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x133e6027c)) (leaf 0x1fe3bc6786f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x104e02262)) (leaf 0x1c234464891)) (.fork (leaf 0x1922a44c889) (leaf 0x1d232454889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x12b8a6)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x14b866)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11ae2e26e)) (leaf 0x116a2b)) (.fork (leaf 0x1422744d895) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 11 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc458123c)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11de34270)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1656c3298)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xdb5af24a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13f84e)) (leaf 0x1e23b468871))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x107607262)) (leaf 0x1131d1)) (.fork (leaf 0x13623c45883) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xd259d244)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x129e4c496)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfadee25c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x15587a)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe55c3250)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1458da)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11161b268)) (leaf 0x1f23846c899)) (.fork (leaf 0x13a25442815) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 24 7 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 9 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 34 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 15 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xcbd90240)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x124641274)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xf5de43c6)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1736df2a0)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xdfdb824c)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x142854)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10be10266)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a625449883) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd65a5348)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12fe5827a)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x130830)) (leaf 0x1a232444849)) (.fork (.fork (leaf 0x15222443885) (leaf 0x2bf)) (leaf 0xe21a428849)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xeb5cf252)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x148860)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11662526c)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1762744d88b) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 7 7 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 33 2 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 55 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 26 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 10 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(start h 7 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc8589310)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xe218428849) (leaf 0x120e3a272)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xf3de03be)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x16c6d129c)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xdd5b324a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13a66d280)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x109e0c264)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x13e2444780f) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xd45a1340)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12ce52278)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12f82e)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x158880)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe7dc838e)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x150e9a28c)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x113e2043e)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1b22844c889) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 32 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(prev h 10 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 35 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 45 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xcf597242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13b8c6)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf85e925a)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x17aeee2a4)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xe1dbc24e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x145e84286)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x10de14426)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd8daa352)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc217428821) (leaf 0x13e8cc)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x131832)) (leaf 0x1e2384688cf)) (.fork (leaf 0x15226448889) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xeedd63aa)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x15e6b5294)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x119e2c26e)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 20 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 14 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 11 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xc6585308)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xa213424811) (leaf 0x11ee36270)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf25dd3b8)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x168eca29a)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdc5b124a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x137e6827e)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x108e0a264)) (leaf 0x1aa34c49853)) (.fork (leaf 0x15a2744888d) (leaf 0x2023fc708df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x123816)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x13c8c8)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfbdf03de)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x188f0a2ac)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14685c)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xb214424847) (leaf 0x112e1e26a)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x16e25c49817) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 6 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 31 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 44] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xcd593242)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x125e44274)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf75e725a)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x104a07) (leaf 0x176ee62a2)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe0dba24c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x142e7e284)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd7da834e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x130e5a27a)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1025fd260)) (leaf 0x1be3446788f)) (.fork (leaf 0x15226444885) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xecdd23a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x15aeae55a)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0x11862926c)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1b62744d81b) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 56 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 11 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(prev h 48 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0xc9d8c240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x122e3e272)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf4de23c2)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x16fed829e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xde5b524c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x13be704de)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1a22444788d) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd55a3344)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12de54278)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xfedf625e)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x2b7)) (leaf 0xe21a418829)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xe95cb252)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x153ea028e)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x114e22442)) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 13 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 10 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(start h 3 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 46 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xd0d9a244)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x128e4a492)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf95eb3d4)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x17e6f52a6)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe3dc024e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x148e8a288)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10f617268)) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744c895) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd9dac356)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13466127c)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x105603404)) (leaf 0x1e238468891)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf05d9256)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x161ebc296)) (leaf 0x2023fc708c1))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11be3026e)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x13a26c4a88d) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 20 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 43 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 37 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 50 6 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc3d802fe)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11d633270)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf0dda3b2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14c8e8)) (leaf 0x2023e4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdadae24a)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x134e624c2)) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x106e06262)) (leaf 0x10e1d1)) (.fork (leaf 0x15623c4688b) (leaf 0x2023fc608bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd1d9c336)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc216424819) (leaf 0x129e4c276)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xfa5ed25c)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x181efc5f6)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1288a0)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14585a)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x110e1a268)) (leaf 0x1c236464859)) (.fork (leaf 0x1aa2744a885) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 31 2 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 18 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 12 2 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 37 7 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xcb58f240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba15429815) (leaf 0x13a8c4)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1508f0)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xdf5b724c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x13f6774ec)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1338b6)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a626c4a893) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xd65a5246)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13d8ca)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1005f925e)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x2bd)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xeadce252)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1546a1540)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13683c)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13a26c4981b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 10 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(start h 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 46 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xc7d8830e)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x139842)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xf3de0258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14e8ec)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xdcdb2362)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1408d0)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x10960b414)) (leaf 0x1b634c49853)) (.fork (leaf 0x15a2744680d) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xd45a1246)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12c6514a0)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xfcdf225c)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x18c7112ae)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x15069928c)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x113e2026a)) (leaf 0x1be36c698cb)) (.fork (leaf 0x13225444819) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 45 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xced96242)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13b846)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf7de83ce)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x17a6ed2a4)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x12789e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x145683286)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x10de14266)) (leaf 0x1c23646b899)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd8daa248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x13165b4b4)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x103e00260)) (leaf 0x1c2344678c9)) (.fork (leaf 0x15222442809) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xee5d5254)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x14a8e4)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1378be)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 20 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc5d84306)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e635468)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xf1ddc3b6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14d8ea)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xdbdb035e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13766727e)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x108609264)) (leaf 0x1b635469853)) (.fork (leaf 0x15a2744688b) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xd2d9e33a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13c848)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfbdf025c)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x1568fc)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xe65c5250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x14d69328a)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1358ba)) (leaf 0x1f236464859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 6 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 31 4 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 38 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 44 7 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 3, 99] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xccd92242)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x125643274)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf6de625a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x151872)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe05b9370)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x14267d284)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x10ce12266)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xd7da8248)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1306594b0)) (leaf 0x1161ed))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x101dfc260)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x15224444885) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xecdd2254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x157ea8290)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x10314b) (leaf 0x117e2826c)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1762744d81b) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 41 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 47 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 1 (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0xc958b240)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12263d272)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf4de2258)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14f8ee)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12689c)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13be70280)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10a60d418)) (leaf 0x1ea35469895)) (.fork (leaf 0x1422444788d) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd55a3246)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12d6534a4)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xfe5f525e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x2b5)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe8dca252)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x15369f28e)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x114e2226a)) (leaf 0x1c23746d89d)) (.fork (leaf 0x13e2744d893) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(inc h 7 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 10 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 35 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 16 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 46 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xd0599244)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128e4a276)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf8dea3d2)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x17def42a6)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe35bf24e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1448d8)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x134838)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a2644a885) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd9dac248)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x133e604be)) (leaf 0x1fe3bc5786f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x105603262)) (leaf 0x1c234464851)) (.fork (leaf 0x1922a444809) (leaf 0x1c23745089d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xefdd8256)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x14b8e6)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b62f26e)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1422744d88d) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 9 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc4581300)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11de34466)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf15db3b4)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x165ec4298)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdb5af35c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13f8ce)) (leaf 0x1e23a468871))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x132834)) (leaf 0x1151d1)) (.fork (leaf 0x15626c4788b) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xd259d338)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12a64d276)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfadee3da)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x1558fa)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xe5dc4250)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14c69128a)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x111e1c268)) (leaf 0x1f23846c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 31 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 12 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 25 0 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x121812)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x124e42274)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x12d82a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x173ee02a0)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xdfdb836e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1428d4)) (leaf 0x10d1f7))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10c611266)) (leaf 0x1be35c69897)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x124898)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12fe584ae)) (leaf 0x3d83f0780ed1d43906606c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1308b0)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x15226444887) (leaf 0x63e)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x12a8a4)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x156ea6290)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x116e2626c)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b62744d88b) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 55 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 41 1 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 36 4 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(finish h)⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 47 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x120810)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x12163b272)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf45e1258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x16ced229c)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdd5b3364)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13ae6e280)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x109e0c416)) (leaf 0x1ba35469895)) (.fork (leaf 0x11e22c4380f) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd4da2246)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12ce524a2)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12f8ae)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x12621441803) (leaf 0x18ff182b0)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x129822)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x14785e)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11462126a)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1b22844c819) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 32 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 35 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x122814)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128649276)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf85e93d0)) (leaf 0x10d1bf)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x153876)) (leaf 0x6a0940a805)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe25bd24e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x146685286)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x10e615266)) (leaf 0x1f23646b899)) (.fork (leaf 0x13a25449885) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd95ab248)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x13365f27c)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1318b2)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1922a448889) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x12b826)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x15eeb6294)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a62d26e)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x11419b) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 34 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 20 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 42 7 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xc6d8630a)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x11f637270)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x12c828)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1696cb29a)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdc5b1360)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13866927e)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x108e0a412)) (leaf 0x1b635c69853)) (.fork (leaf 0x15a27446885) (leaf 0x2023fc788ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x123896)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12be50278)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xfc5f125c)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x15787e)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe75c7250)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x1468dc)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x19216428849) (leaf 0x11361f26a)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 6 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 25 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 100] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xcdd94242)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x126645274)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1776e72a2)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe0dba372)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x143856)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x10d613266)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd85a9248)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x130e5a4b2)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x102dfe260)) (leaf 0x1de3446788f)) (.fork (leaf 0x19226444885) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xed5d3254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x15b6af55c)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x118e2a26c)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(prev h 48 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0xca58d240)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12363f272)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xf55e3258)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1706d929e)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13e6754e8)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x10ae0e41a)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a224447889) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd5da4246)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12de544a6)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xff5f725e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x2b9)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe9dcc252)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x153ea053e)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11562326a)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a26c4988b) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 35 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(start h 4 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 46 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd159b244)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xb215424819) (leaf 0x12964b276)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12e82c)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x154878)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xe45c124e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14968b288)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x10fe18268)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x12581a)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1346614c0)) (leaf 0x1e23bc76871))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x105e04262)) (leaf 0x1e238468851)) (.fork (leaf 0x113189) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf05d93b0)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1626bd296)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11c63126e)) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ba2744d88d) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 18 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 50 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20fc41b883901860fe43844cfb910221fc46188c10fea1fdc06283fb0e1133de6798cf7117d33ce4588cbf116533de67b8cf119ea22b44578899113633cc420886116d6224467cc87f0eaa22025b5cb6b10ed33ce44d8899106e1d3c41c4cf599e233d44234cf199e22dc44184cf199e232f44104cf199da33c44084cf799d233da676cce919da1ffa674cce919761faa674cce919de33943ea87d70f9a1f3c3df87ab0f4a1ccc3d34cf799ee33b46788cf516e232f444b8b6b10ee2254440887f0ffe20444108831108e21844208843106e20e4417881f101e1ff43fa87f7018e0ff43844b6b99ea33a465d8ced19e232f45b88ce716d633ac42287d510be1fac43c87ff10b620444208821106133d667a8b71106533d667a8cbd104533d66788cf5102533c66768cf1100533b66768cbb0fd933b66748ced0fb533a66778ce90f8133be3dc8cb90f7533ae675886699ef33dc5b88cbd19ea33c465d8ced10f621f44338ce710be2dac42288331046204c40187ed0fb233ae3e6873d0f9d2dae43388370e9a20e2673c867109a1d444274cf799ee33c467a8b71197a32ec674886310ca21344278ce70fda200c40988231066211442388371062208440887ff0fd62dac3e087d501321f325b5c7b916d61eea673cced19d21f643ed87cf0f8230143dd4cf799ee2dc465e8cf519e232ec6768ce919ca212442588371066208c409880110061fd43f687d90fb61f343e180190f4a1eaa678ccbb19e21fba65dc7e319761f9267bcb7119ee20d25b8c827198a20a267bccbd19ee209265ec817197a206267bccf519ee205267accf519e2201440387f50fde1f8c5b887e499ef33dc67a880899ef33dc67387f299ef33dc67587e099ef33dc67787ca99ef33dc67987b699ef2d945b187a299eb339c67887f099cf33ac67387de99d733bc67587c899df33cc67787b499e72d8c5b087a099e3339c67687dc99cf33ac67387c699d733bc67587b299df2d845af879e99db339c67487c499cf33ac67387b099d72d7c5ae879c99d3339c67287ae99cf2d745ad879a99cb2d6c5ac879899c333845974ce3965a338638e8b2a99ab335450f4cdf99aa287266eccd51435336e66a8a1899b3335450b4cd7942a335638a8a1299a700243b9800a99a300243b8800a999f00243b7800a999b00143b68006999700143b58006999300143b48006998f00243ac800a998b00143a58006998700043a38002998300043a28002997f00043a18002997b00043a080029977000439f80029973000439c8002996f1c7c38b872c996b1c7438a872a99671c5c38f872899631c5438e8726995f197c0054cad8cba002a655c65b001532a632c800a994f195c0054ca58caa002a651c65300153286328800a993f18d40054c9d8c66002a64dc63100153266317800a992f18b40054c958c56002a649c62700153246312800a991f188c0054c8d801618840044c8b8016187c0044c89801618740044c878016186c0044c85801618640044c838bb2001a640c5d7000d31fe2ea800698fb174c0034c7b8ba2001a63cc5cf000d31de2e6800698eb16ac0034c738b52001a638c5a7000d31be2d2800698db168c0034c6b8b42001a634c59f000d319e2cd800698cb16640034c638b2e001a630c595000d317e00385930009317600385910009316e003858f00093166003858d0009315e003858b0009315600385890009314e2b8800298a315bc0014c4f8ada000a626c49d0005312e24d8002989312640014c47892e000a622c4950005310e2498002988310c40054c3f885e002a61ec42d001530ee20d8002987310640014c37882e000a61ac415000530ce209800298630ec40034c2f875e001a616c3ad000d30ae1d5800698530ea40034c27874e001a612c3a5000d308e1d1800698430e840034c1f873e000a60ec39d0005306e1cd80029833000c1cc8000982f000c1cb8000982b000c1ca800098270e240014c11870e000a607c385000530361c1800298170e040014c0986c6000a603c361000530161af800298070b0c0044c01858200225ffc2bf00112ff615e800897f70aec0044bf9857200225fbc2b700112fd615a800897e70a640044bf1852e00225f7c29500112fb6149800897d70a440044be9851e00225f3c28d00112f96145800897c70a1c0044be1850a00225efc0090506002a5eec0090502002a5edc00904fe002a5ecc00904fa002a5ebc00904f6002a5eac25b00092f4e12c800497a3095c0024bcf84aa00125e6c25300092f2e12880049793093c0024bc7846a00125e2c23300092f0e1188004978308bc0024bbf845a00125dec22b00092eee11480049773089c0024bb7844600125dac22100092ece10f80049763001410e8006975f001410d8006975b001410c80069757080c0004ba9840200025d3c1ff00012e9609080009747047c0004ba1823a00025cfc0f100112e760778008973703b40044b9981d600225cbc0e900112e560738008972703940044b9181c600225c7c06300092e3603080049717017c0024b8980ba00125c3c05b00092e1602c80049707015c0024b8180aa00025bfc05300012df6000805100052dee000804f00052de6000804d00052dde000804b00052dd6023800096e701140004b71808600025b7c04100012db6017800096d700b40004b698056) (q (ReplayFast.packedGroup 6 0x1c2274ec241196138b6716870e9d37019c74cc07719613a5e74a832b0e413a5636f83290e213a4e0fa871a9d2335fc18286d49d1f034c3844e8d976639ea745c4250e113a263878e85097a04f43884e87815a1cc40584e8582ca1c3a741c5170a261c3c388813d02c93a063878b851706059273fc4870e1539f60b987109cf71c6c0db81f29cf30db422d4e778e421bdc34b85170ddd39d638d82091ce706b40f94e718e4206141828d6c9cdf16e42d78cb29cdb1c242068777081539ae32386cc9cd303343844e6780e201946584e65991632141708e550e41398e38784b10a4a13ba730c249049a1c642bb85689cbf074c38c4e5d8e161c247258725081230442444e5b8cde19b465b4e598c1a183c2ee85e91965395e0b1870e9cab19d433b8cb69ca7097c1938dcc981b1c4438483e5081630342804e5187ba0f943924e4f82fa068a726c7091bb632cc1f0840c9b1310d46c44e4b87160e343924e498aee15ec17a4e47885210940d04e458c1a1e3430a4e439a0e01d42684e418252128c0cd4e3f863e38f619b8767066938ee0be81a09c73082c17a4e378e1e064470a4d8f824a363a71ac71107fa11fc2804e338e1e1c442588d8b08ea141a718c2cf04be387a717c18d02fa3774716c4b10e2138ae1e084c89c53377c17d4e2781ea03f46ef4e258e4205f419b81a305d60d426c5c70f1b1613ba711c1cf03a20bd26f3c25f1bcd38861e084d09c3f0c7419c4e1d8b96386e12587189c3312f42588dd89c2f0be46e3812908b538560b0870e9a2b1bd468a4e13887612842304e118e16190c31e8459196e121c653848e9c1f1bd437f87211bbe0bf2706c7070e6a00943834e039c062aca700ce0115f9382e7018ab49c13380c55b4e079c022bfa702c7090bb60fa42054e03955e332c5584e0195f2334457d4dff8e1e06140b04dfd9bb632cc6fdc4b509a137e638582cb05a232d42448cd11b4711d46d14ded8e1e06146f64df7830a1c3c0c2817d031a1c4425884ec9b6336c45634df59b622b226f9cdb1159537c658c82e1163537be28685130a2a1c3c3908ded860a05826f5c1430e1937a638484070816319c6118cb29bcf0c741994de58e12376c65983e10811378e21484210165378666782889bbf0b6416a8cb49bbb14143884ddb87720f1c6594dd982d21c3a6ebc2690e35375666482249ba71c2c243848f194e368a6e8c1430e19373e0ed87189b571c841a78dab05b232d26e6c2cf0665372e1f580c10e2136fe325864f1b7e1c626e4c713083e15026e3c2fd0eba0be26e2c6f70e42370e18f83329b831c4c21287030a8136fe1058dbd83b21c626ddc71903ae1d940ed4db983ae1c626dbc23f047232c26dac23d046e32c26d9c445020e1c3a6d8cac3199a2b126d7c2a9051136b638980df033536ae1a78bfb06a536a616781f29b4f17b46594da58dda1c826d1c46d196d368625884ce9b3f1b443c886cc9b3b12c42674d9b8dea17143694d99976e0cba5f8cbf11969365e01b83730e0d36566388c211965364e38784ef09d212d46c8cc711965363e09484609b1b17846594d8b9ad636262218cb69b0f18f43218cb69b0b11bc23c8cb69b071c4c09280df033536062f085db0c2535fe35086990e1e0c3c3904d7d855a0abc1bc845a9af709a41974d7984c21c6a6bbc247049a183a6bac3210dbe1c826b9c5c70b8a16fc055803d0e3135c61aa87209adf051c3864d6d86a61c826b5c70f086a12cc2774d698a821c4a6b3cb5716cd342e6858a8e9acb342c5464d639a162a2a6b0cd0b15112dae5b589629abf2dac4b04d5d96d6257a6adcb6b12b935665b5895a9aaf2dac4ac4cf799ee23d267dccfb11c5355667d88e09aa733ec46f4d5199f623726a7ccfb11b533ce67988bc9a9b33cc45d4d4b99e622e26a4ccf3116d351e67988b499eb33d44554d4599ea22a2678ccf1111d350e678888c99db33b442c4d4199da215a684cd09107934fe684883a96e32dc44164d3d96e220aa65eccbd103934ee65e881a99d333a44064d039a061fea69ccd030ff132ee65d87e89a6f32ec3f34cef99de1efa69accef0f79339667287ac9a6733943d54d3196b21e5a697c71f0d4934b638a81e898c718343078c630f1632ca695c14b0e1934a626d81669a4f00a43834d2589623484691c3050e1d348625884bd1a3f059c3874d1d89921c3268dc2a3053a32d419282c5066d34660bc81669a2f10cc21e8cb69a2b1a5c3674d138872112c65b4d118e3215fc38d8d0f835a074a686c2d705b632d2685ca8519862a1a5b5c9551982255a67accf1112633d45b54d05811e02443878cb1079e33246594cf199da33c46824cf599e233d44304ced9a1233b441f4cf199da33c44214d09906e20e4683c0730e120f1403c87069a0b2174439887519ce215a676cced16e220ba676cced197a207a676cce919da203a674cd0319d21ff2681c7f50fee33f667e870907261c2a67ec0490e0e0e443854cf799f633dc4724cfb91ae331c46c4cf799ee33d467888d31182340467d887710be21844268841012e20da67dccf319ee33a46768cbd19e22dc44698d0111aa22f467f88a9112233ec3fe880f19fa207c41788429a03230c460875310cd33fe46188c111321d5c44d4cfd99d233b465e8b7111862304448889310fe2204439885d19f61ff4407881f105e) (ReplayFast.packedGroup 6 0x3d843844e259c4a1c4a6fcc2c51bf137f66fe870c9cb3360472c4fcf86f23f3a77eccc91df93dce1de8f729e933c8c3864f5982fa3d62715ce2b0e1939fe0948e7e9d073aec7414e219c421c326d7cccf1b5d36766ce870c9a2315dc6884d339a661c2274ace951e91349e71d87129c1b3834693504582ee1c42821c1710e2141060af870ea07f0d3c390503d8a121c4281dc5430e253306660849ea0731234385503789161c2a81ac4890e1540ce2a28712a0631404388502f8a061c42816c1f90e3540ae0ea8718a0531ba439050278dce1c82812c40d0e11408e0118706a04313a4387501f8a0e1c4280ec4f10e1d406e277870ea03313ac3875017899e1c3280ac4cd0e19404e2048708a02333141d94d05810a3412807ccd10c6d403666585aca0170d4439050098ad61c62803cccf0c5140161ad8706a00705143864d2f9afe34ba800c19d0e253ffe0d287129ffb068c3894ffb83361c4a7fcc1a10e253fde247870a9feb102c3844ff3880e1c227f8c40f0e113fbe1ae87069fdb033c3844feb89961c327f4c4c90e193f9e0fb871a9fcb33241124fe383fa1c6a7f0c1fb0e353f7e01387069fbb00843834fdb8ad21c627ecc5670e313f166558fc49faf04c425f870e9fab083c17a4c47988e19c43924fd380ea35d601a80aa9d2f3a5c6ba87109fa3191431f8cb69f9f365c1b88eb50e0d3f36041808d19613f2e664859c9f931c641248fc7841600d46874fc599363d527b1cd8908c131862038e9f18c231ec7b14fc38e1a0ef468e4fc199a20a6a7dfc4b11d1133be67787d29e6b3cd44b44fbd9e6a25aa7ddcf3512d93ee64dd89be9f6f26ec4e04fb5937626f27d9c9e313cd3ec64f189e89f5f278c4f24f339e6627da7d6cf3313f13eae79989f49e633cc45544f2f9e5e2b42796cf2d15e93cae7958b049e533ca45864fa996622cca792cf2516753e9e79a896e9f4b3cd44b84fa39376270a7d0c9bb13893e7e4dd89c69f3b278c4f54f9b93c627b27ccc9e313dd3e5e79989fa9f2b3ccc4fe4f939e622aaa7c8cf3115593e3e7978ad29f1b3cbc56a4f8b9e5a2bda7c4cf2b160d3e1e7948b0e9f0b3cd44b94f839e6627fa793cf27169133ee67d88f29f032cc459a4f7f9e4a2cf267bccf712193df625584ad05e93dee23e8471196d3de607980fb19693dde10782789eeb0b8c1728cb49ee7341c1e080ab00661c1a7b8c649095e116a7b7c70d099e309c2644f6d86ea0d9c3924f6b8d2e1c827b4ce2b0e193d9e046870e9ecb01ec6584d199a321c3a7b1cc2f19653d863088f5f880e102c6408dda9ebb05e40d14f5b8c92193c17a4f5982f205fc390870f0d2e1bb27abc45b08c618f47aacc3d196d3d4e361845a9ea313443864f4f896613427a6ccab196d3d2e390831f0e213d266bf83430de13d1e6138ddc9e8b30a46158ddc9e871c2c1c78cf29e83036403780aa9ba337445ca8d6e9e7f2f4c6584f3d8962134279dcb8919613ce61f083e919653cde25884d29ceb33f41c78e750e0d35160c385310e1d33d60ee81e10e4534ce5e68bd501a1339618e83529a0313443864cf3890e1c2a65dc70b08da1232681c4250852066a67fcd8909dd33ae675886e99ef33dc67dccfb19fe33b46848b71197a33a46818cbb19de1f4c3e68cf3119e23046a0809b109933fe67f8cf119e6233c680886e99ff33cc4688d4d119e33fc4524ceb99d6339c6a0887099d733ac67787d31976340c6748cbd16e23424673885299df33bc6728d310f2a1e4c69987a50e5e1e9a679ccf319ea350c440887f1a8a22643aa889a9e6b1c2c4b384a912c93cce79987111e6a1c4c4f9817f13e13cce799872113e614ac4f84f3593e63aec4f84f3393e63ae44f84f31954a33245534f2f959e375c5664f2d95e2333c5794f2b96063bdc5804f299612334c5854f279e4e1c445a38d7516893c9e5a38e9716893c9659b8d7f16713c8e09581469dbf192c76f4f21996a377c15082f69e3f377c6b84f1d86e2116a78dc4a31d893c665198a350ac215543924f17804e004400687229e27021c04487229c8339047894f158d2e1b4a789c4a30e253c46276870e9e1b3c343854f0f833e1c4a786c4a3090d3c2e6668cb29e1312dc09e870e9e0f13443864f0596a22d4a781c1750e213c0665c87249de33bc43904eff85f22f9417a4efd80fa089277dc8f7088a23e277cc4410e493bde159864d0e313bd61ac87069de705f40bc817f0e421c3c778c6971dd93bbe65d8d029ddb1bbc3904eeb946628d40de81c70e453ba63258d9e9dcf04ac6954ee587920f2c6594ee38de21c82770c7210dd61dfc3784eb78dd61c8275dcebb1d6d3b7e1b8845a9dbb0be417a8bfb17ca32d276dc7051db315dc3064ed78e3607dc39a81fc9dab144c28b871102561c3a769c2cf0e353b460a4870c9d9f037c75a8db51d9b3a6404680ac9d9715cc764c5ef0c213b1e38680691add3b161bc864b08b535f61558d7d0e313b0e05b80b919613b06081810119693a6674380ab0e923a6275fc12b027a134275ec70d0256052275dc18f0a2a1c4275cc18d03221c4c75bc5190e1d3ad6041806701653ace3898eb1830a0672757c5510ab23942756c0bd1b9632c2634c61118d21832755c70706ba1dd41ad4ea98e1e04f40b34ea78cc232da752c1f30e353a8e264870c9d43043465a4e9f8822))) (q (q (ReplayFast.packedGroup 6 0x3aa66908ea90e2142e609281a6a16f083c1098e58a16b33cc6e9864319221b32859c1a91fc942c6384838f07763fca857c5750c1942b66c68612977736f45dd8e5ea15731c46314e839d123a0c75c8720a15324a47bd8926a14f416482d50a58e32082c72f50a397062f1c65850a192ea3c244bb509f9636343458c4f4b8a2214747a5509d91f2041447b4d8d8bd2363284dc095012632c2750cdb31d4142666638e5497db2fb465a5097813e3a12836d039197641b284ac68f0c861b32849c63d0d9e32742305091910202ec43f508f946a07145194e739ce61c6a846cb911d4136466148d90a1171a5c78850898e223f5c80f4bf19dca1a7c7884b9b97362fc2842c63b2109421e31e8461193a1b42842c641196d420e6208cb6a1030a741518cb4a0ff32dc72d86931dd941f65e38dd8a0f72c6c3398b18a0f306e46f0507783623f9283ac1b51bc141ce19e83471d0941c61628bfb05f941b623a8cb6976b2ed46584cbd948a290465e906ca0df303c392506d94b229545368a691f5a41ae7cb8a99152e34e47dd8ae91f1541a628685171e95419e18d832520cb1c842898710a0c7146c2878f4aa0c32fbc65a505f80721c1a82ec70f203a408425886971e95416e3078c6f18c541667248ce9842e1c627c0ca4f14cd335e5138a3699b7289c51e4fab9f56336a6d8cdb119ad3ede7d58cd69f1b3e347db4fa9931a3eda7dacf8d1f693e1e4c68fb49e573cac4bd4f359e6a25ea794c9131259380648989329a7723ac47e4d4f91d6240a6a3cd471a9d3e567ca8d3b1f073e0c6d8cdb11f1f3e3c7c6cf8d1c023cae7958f899f123ca46a8cd511f0d3d866348f609aa335447d48ceb1f013d767ae871299df33bc6744d4199de3502676ccef19d934c66778d309f2b33bc7ca4d3b99de34ea7c1ccef1f0536c66778db09f1f33bc7c74f8d99de3e32700ccef1c013cae6778f2a9f1333bc7c44f2999de3ca27c3ccef1f0d35466778d509f5333bc7d44f8199de3e02777ccef1ddd3c966778f2499d733bc67550578bf2161a82ac67d0b09414e33e837ea0a31aac354504f865a07aa826c6e10d4d33c6370853699db33b46784d3199da22226a0cd411a613bbe77788849e4b3c944424ce999d22212698cce9111533ae6748cea9e4f3c9c5a64fa59f4a2d32670cb2119c134de58f8ce09f0b2c847c24fbd963e3e127c5cf8b162d3e467c88fbc9f5f3ebc7de4d399f222b82685ca731a153cce5398f32997b29c47994d3d949229725b8ca4714b93e665248a5e99ab33545184f9f9f3e3e62701cf9f1c0537d66fa8e029a7f26144ce4d49930a267a5b5c93d16d533de67b89249a9b33dc4914d439a863532678ccf11a913bbe777886a99d333a44354f2599d23c92684cb4f16a534d63d28d349aaf1e9c69a4f7f8f4a3dfa7d3c7a71efd3cb67968b149f273e4c7d34fbd9f262b8a7ddcf9315b93cc67988ada9f4f3cc456f4ce999d2214a676cce919d93bbe6748eee9e4f2d0c7934fa596823c9a670cb2919c13e165938ce099c72c946714f8b95d63e2a7c8ca9d1f213ebe54d8f909a172a0c6854f339502342a6b2ca7f1ac93eb653e8d649ac729ec6b14f9794f2358a6b0ca771ac13e567ca8a389a7734ec5144f959a76289266aca1119a9337e5078cde99bb283466e4cdb9416336a66cca0919b53e0e7c18cd899af281466c4d3b9a76335a7c1cd3b140d3e664f08f989c07277c7cc4f9b93ba3e6a705c9db1f353e764ec8f9c9c13275c7ce4fb193aa3ec27d9c9d31f6136c66d88fb29f57273c7d94d3b9a763eaa6d8cd3b13a13e7e4dc8f9e9beb26dc7cf4fa1936a3e826f9c9b31f413e8e4d88fa29e5f26bc7d14fb7935a3eda7dcc9ab1f6d3e3e7c78fb89f6b269c7dc4d3b9a763ed27c7c9a91a7734ec4c54f8d931e34ee69d89789c0334ec4be4b6b92a62daa6afc9511abd381e4a78d5e9abb25346ae4d59929635726adc9491ab53cae7958d589e6b25146ac4d3b9a763cd2795c9471a7734ec4954f89925e34ee69d89109e53245469dcd3b11f53e1e47f8d3b9a7623a26a8cd3b11d935564668d549aa7232c6a94fa99f5235426a7c8c71aa134ee69d8d4e9f5334ec4644d4d914e35326a4c8a51a99352e4518d4a9f033e046a44d47913e352269dcd3b1a8d3e064508d3b9a76220a675cd3b110d33b66768cea9a8335046754d3b9a7621a2792c86d1a7734ec4284eef9a762152677ccef1ddd359e5aa8d669a6b1e4c69a4f7f8f2a34d2670cce11efd338e6718f2499c333847c04ce399c63ea27c5cf8b1f0d3cb67968f289f173e2c7c44f2d9e5a3caa7c5cf8b1c0d3cb67968e009f172bbc7c54f2d95da3cb27c8cf911f193e4e7c98f8e9e633cc47974f919f2237ca7c9cf931be93cc67988db09f233e445604f939f262afa798cf3115793e467c88e089f273e4c7054f319e62380a7c8caa31f213e4e5508f929e632a7c7984cd79406335a7cccf991f053e6e7cd8f949f3b3e747cb4fb19f623eb27d9cfb31e653eae7d589cd1f5d3ed64d28fb496d72dac7c24d5f9abe3e926aecd5d1f4d356e6ad8fba9ab335647de4f359e6a250c6ab4d4f918a353a6a3c89d1a8d33a66748d089a7734ec69f4ce999d22dc269dcd3b1a7933a66748cbc9a7734ec4058d390fa234da69acd351a621ea2825c2450b861c62824c37906f6411e68380aa9ec3) (ReplayFast.packedGroup 6 0x43742ee8ff2a18b3fd48bd90c49fab0b3c7ea51c9806a3b325fac721063635c45fa8336a38f471c8e4906a997b471c8e48cbc9a7347248e38d389f2747247c9514f91ce453c7ca4f8391ce453c7c14f8f91ce453c7c74f89a29e239c7c44d5191ce453c6a84d4d9a9a2daa677d14f19dd35068a78d409ddf453c7774f25a29e3c92675d14f19d5353e4738d4e99db33b46aa4d31a29e34c27d7d1c91f5d3e36473914f1f193e468e48f909a77239c69d4f8ba38e3e2a796d1c71e593eee8e48fba9e6347247984fb591ce453c7da4db1a29e239c6d84f2ba29e239c79551fb91ce23ba8fcc8e711e133ee67d890aa3ef2e5c7ef51f58e1a12c471051f3858a419c19b4bed9a0e0f046f550c58c1a31a430885bb21892fee5fd8bec9e2f1c1c10381ef03e23c5a8f8c129207147be74b8334a3db363465986dd1b49398e6a28e63203a377463a8f38a3d71c2479c9024a3d311cc2348724a31f33f48c78e68a3cf3bdc3439058a3cb12bc2a351e39f9a02ba8f0c29f1969477e3908697205147768568720a3b70f0426951d98e2240bc3be9030a3af152480351d585b20a8417d51d39dca32cc34f8df6a3a30a748e7d1cb066d2e365c68fdea39b1c8481f900b17ce472e18d8cb4987331c461c8cb30bbe1c9283ac2a520e942263898ffd1a5635148444d43859e049467cc2ad05e933de167832e9faf04dc7eb87109a9b33ec6a6890f19ee23dc3ad88f899db453c676889b113233e46a151c99572171c55d51c796260b445884cfb91ce33ea8a7c7cf229e1c641bd87cca29f1f3c01f87cc99ef242467b4d439a62350a866d0cd229e1c628a1c4a322853bd61b88ef4a38b144c2a351c38d2a1b3a8d7c12f235d426e426909b109d470674b8336a37f36f45fe9060a37b46c438d51bb81ee05326f0c0ff1bc146e65fe8cb4a36f03dc83051b5842a085c30651b3825e37628d8c267065d46be0418e84a35b14342a3510599fa39a47399104a35702ac0598bbd171632c278fcf1f0e4146a638391a7835a3f728d2cd1308c1468e74987611fcd4686215860ca33f10ac82c519d85f21d9417d5059a0b20bd283fd07f0e41466e8178c2f203d30c66168c311bb943f6390902121f946663888da3203d465e11d8cb09c3b387405551958daa1e1c3695193998a1784737519185a20cbc8c7c2670e35463636786e50c25462e1058f5a9a8b3ae46a25189994e36228c3c1af0e31416682c860ca00703dc0969002a30b1a7436751838902368c239846908be111c3925181871e33ca8bfcc6f1bed45f630887850c2545068a084609e031c84182812d1e3d304e531914b18263c028bdcff318463fd28bcc709071e39b47f98c8121dd45de2a58cb2a2eb1c241c783c11fe545ce0998ed0a1d31c3c137826d21d145c65b48722a2df1c3c291916d8962362a71cc2ab1c7145ae1a68ad6a2d32c6c84c8b18a2cf02046585165952615ec5484fc98e320aac7e45099a132343286dce6321b5458e51a87631465458651081bb1445457e79c9012a18f365c1b890c7015545760c28ff8a2b705e47fc515991020fac43f4c2b9f6624c46158fb8a2af23e466988f6985730ac4c8515595ae2b648a9c26f04da32c269ac84d011e213a7bfcf7f06ae34d28a8c70d01f237aa8a7ca210a9a288a6dcd02b0ec236e28a6cd8d1cde185a8a5ca6314c2079c0ef8722a26f00f489b4c999d6e32646d2514991f2344c47b5147830a1c3a8a2ca35038628ca8a1c71302523fea7e9cfd30e3145063bc846297ff3ecc54b8cd91f2e28ac5358a3b14a134161e68d0497cb2f945ff8cb4a27f32c489ec1351add44ee1248718a2730dc46cb8719226f092405551359b2e116a899ca6303ca2982898c5230d2e406a897c437088e32da896c84d079a213a895cfcd1bfd44864c89120a2531c3c7e68e85061a32c288bc3ed222d449e72f8be9196944960978ec6a2471a5c36a4cd39a26334c75051219f723ecc66c511f9f9a1c3a835ccdb14ae29bc7d68cd714a629ac835511d9c3a16ec058911b996633347e651198e2604947fe50e5a1de0f0c87251179d5a0f8c6658cb2a22b03e48828cf2a2270ac471c51118a963f2a7f0cad70bea2b625fbcbf71fc1443e26c9016a21b11847e29038a21702446585103a2063fd2884c7091a0e01d4883cff3220b0e3c3835103890640c2880c63d0d9d43fe7e2901aa1fb36346d250fb9b4640ba87ccd890d3a406a87bc6930dad43d632587189a8b35143904f0b879e3c2c65850f39b121182878c23f216543be1db83c3196543ae39083e121d63ce2876d0eb196534e65208a5514de3eb454c8d391f162ba47dd8a971f2e29a45358a6314c229440f18a3b196228d40e48a329b2332046c850eb9b1a1a546d250e999623f340978e84a1cf16c42dd8f38a1cb16c485650e3826204ac81850e1826204ac6ee50df8112021c67a8fcc9eeb2c6c7ba8b18a1bb1c246598f39076e3a7a86dc17d0e2143662df8ed8a1af02c439d80b2a1ab16c43678c6f0c25434e6179024a1a30fb41f18cb2a19f1c1c38483b71fe230b47f750cb87b6432a615cd5b12fd40868108c2b2035433651081af1445432e1ef8724a1931c342599016a183309c86050c780ea1c1a862cc8119653be621d8ef8a18731c478850c198423c4285fcef720b23d6a85ec43b0882394285dc4ad0e15)) (q (ReplayFast.packedGroup 6 0x14ec6a28ff8979f2f3c94a8d93176602aa8f8c2412355398e6cb8bb91cc62e0c055522580fa489260dc45b217612bc7fd4e639b2e2ee40558bc71ec9364e94a929aa313462438984250e361c2416791b09de30c7c7784f0f8d3a362a94cd2990e1d3a3e74b83271bba419618e832720c94a661e78f10995332a46d250ff99623f34048908aa313462487f86af0d7a4a64070868f098a3a3c3878f0f177a3d8a787cd8b025235147875189a53203847fc918901c2364c65692512071364e6a28c8921fe1a3c262870b233205f437a8720a31343fc35786bd2532038434784c505a247048c48ca71ff2351480f817d0dea1c828c4c0e11d1e1c3c6c58d891a8a363c7874e8f81c2457437a8720a1ff4a6407086910d1e131487f82d1238246443848e8f0e1e3fe46a291891a4e3bcc7ac8721194217843718d891b2546266a2870f0e22407c8c48e629d1f038487f82d123221c248e092990d2213148ae8ff91a8a05e438890eb1bb93f9e5e98fe6a16708fc03d8263216539fe3888da31e7240f43c09030a22f445c0bc9044a31f0e3c8c750359b4640d25dec1251ff543fe94c80e10d1e43fc387915d177a39fc74786b30c06306c6a2817920521c447fd8d8f193647c260dc0e11ff147c6094906c9cff1a3c0708bbd22ba1ad47fc8ffb1a8a05e438887211b1e39fc9018c070e1647c460d8fc5205230cc2f791e8977b18f45de4e8f81c24a6487f870f22ba1c8436790ff0e1e4a64070868f0d262ef67fc8ffb02f204a48368710a1ff4a6407090ff1a8a3fe287fd29901c23fe438d929901c21a3c26282cf1ff646c48e08e7f0e1247c41fd8ddd1c5e3d640bc8ef30e421b8c87f529f859e0cba94ec31f23314a86358844f20354a66215853f01c2131494c8cf319fa4a8494e929f0e0e43d40598bbd084a3a3a699c08521153a3e3848e691d1e34cc1329252a54301bc721870923021c1a94fd181231d4a7619b83350ece1c6a94dc0b3177a494a87ac03521ea4a5294cd191084a1c22655cca1195640e294bceb51b6d4a560198d9708b54a4e6eb91ea99c340fc80591cb8616472a844d0890e19479e8f3860c9e5b3cb46704f859e5a3e1267dccfb124147e667d891e99db33b48fc4d05909a213c69a8d050e1d4a462f385eb0e494a3e06d8709084e03843894f1784223c5a872c3b721c944762d8911ca3db47b43904d2b9a561c328c7d18f0e1141b6836870a98c33184384528d9e7a1c3293dd27b0e1149ae037926a9c7738ec3894cf784d233da945c2cb20e94a2633191bca007400c38650c786f2431a884c06f221144d601e9134a26344c4387513986da44e28c0d1810e154a1e1c7870aa4db01ec9364de1859a378290ed21d0e254a163488fcaa5070c8c19d52818e2205f418f8f02a4ff0c9419b4beb97222fac65a4bff803e02ba927cbc90665499e5288a5324ce29328fdcb3f16963e926a9cd311a96354c8fd870f134634d47978cef1c12351c66e8d4f249e28b44988a3f1ab629544bf8a6f13223eb47dc8bff1f2131ae63586d4a2db45b4387527d96e61c8a932ca3f147629545288a6f24c9369e2f28da6a4f7107c1de8ff2a4f3192c38c820b0e353df617a8f7d24f142ee85d927982521c4a93bc70908423fca93ac64b0d9949ce77b8647215549c63908eb91ad936a638d82631b5149be4ba8fd712ed2ef60558bbd016539c6387812b1ce149b61208fe4a4d7341c7f452699afe0c5436952679496458c66b526594d635949309165a41a459454b8f909e8f308c7a352639aca3e4454b926194ea3e5a92fc69b0d9d4976849906ca4b70c1418c525981f2118261ecc3d2071495e61f8cb6a117422c38752558e12107c8585253970e32c2928c1290a7e3fea927c9171232243c84e8d3aa49b406c63a901ca0ff1c84379907e9d871c247348e8f04ca3b0a5dccd9701592f466d58bd11e3d3c063908305025e04b47808cb1177236aa925c20b05560bf26e5cd311a82372c84d4efd836e3bf2756c88110fe456475687109b9722046e5887ea4932b9c923cf2d163949163838d57002a3e9a921c84d010a213a920cd5323f537861518de0a47f03640708ff49ce33f347424bc9979a2f24738523d9b2e02aa6f0c1b91bc13c060968721060a3c045e88daaa47706ec38352398ae6185291bc48108c1488e4948477124d3e4654c8f911f76488a914d229146948d61b6837924673f2438352318e121084858522f9c721c62916c3bf196548ae7228720a453157c519522789723402866c5b10b7632ca8afc70921de457a8b0d161219a1c1a912c06b1961488e5748f8aa4431094800521f9b1a1c8287bc63b21ed48760c29118a14325d44bb90a1097a1c4290dc4b3202d4866494892708ee046c38852178972405a90ac7110d3e1a7479c8da323b133e60928cf8a25f1c3c80e877f2031345e388845f1a2e460c7fb9031181644bc3925213986e30ec870521199323d3475b520f868e0be2906cb231be23ef2905ca350ab628ca904cea111ed481e6c68ee29887310c6229038a40b135c38752038252049422d5201859e1c6a8ffc70f0a1a1c428fed1510e0d355628685130e1e0c143904b6b859a0a8c17a4f959f2a0a741518cb51bbe0b1c17c4d2b8e1e04b46958b911a3d3e5617b82f5059a377a855c2d105e9308661090ab0c1d41ae702870921de) (ReplayFast.packedGroup 6 0x1c6c8aa8bdea6d7352c9884c27a0121dd47ed4c239846309c81e53199c3616fc6dc535fa6be4d0a685c719139232f448d932f0e22488c49a8d5f265626646f98e0b19be4c9c6a08d4b2622240448b89311aba4cb44ca8f2f1c12337499493031a9a37d466a8a4b1a7a428466c933314824d0c52a8fb714de3e1c6858f351e5234ec6a38cef110221fc1f883ef263134e62f7861297bf2f7c69c8cb4a6774cec69d535fa6be3eda785c84d109e024478550278d2e409a9b4ccb326cf1a54367536594de4c6a9b1c11919694d8676a8f09202d318e631860e9e172134427912d24863c2a966d155198a4c1a9aecd4726b92f665ec92cca5a304bc968535f9e6a3e1a9aecfb71a76354c7c3535b859e0ce27cbcf9726494d666a38d3aa6af416c36753558e36099c167832ea6a7368c81853458d1e36726eac1b71ba92f7e53a871b17be44cc7ba9344a6a33e7498b5023973e408a7c4c1b91fb938066a68d311a964c44676891b265e381c99589991c0633545228f9919de351c6a789171a7638046ad933513223ee47d98cd9266629047c88a5b14c629849a181df1f6e355c7c38f891e694d3e6678ea0a38b1bf48e2534d97de36f2890d33522424cca9a5cce90c294ce639082cb058a4ce29a4d043173a39f29a3ccd9266629049a153459f223ef290dd21b196d355e3838fa71aae003c0098722a687336c52b916124c729bc9315163a2c61c1a5f8c70f17e232ca931cd0b24c540ce3c19032985730ac38753419ac24cc2986d30d1e094cfe704931799ba4ca298cc71914963c6452a9318a38f471c66d92ab14ae4c5a99ecd5b26694cee6778d46a6733c7c1808cb4a66f33649994d3f894635f2975c0ff25d54246848887e9aa73ca479a5241a07213cc80b526799b6295c8b08a6924c229949928d611f764cc45748f3115ce3cb46f89246985732cc7728c2a9c5f06143878c8118fe38ba615c6a31e2142868508c2aa2c345849335311a622490297fd0a12622458497f8d52a38f458497f91c69a734bfc69c514fa1424c448b0914e9f0742849888f829f1f42849888f8e9f134c447c44d51a62235426a3d3111a8d335e8b08cd69f5f4bfc7d74cdba2c2336a7c6d0a126223e327dad31121423ed26d8d0a1262236c266ad16119a93cae98890a11e553cd68508f349a9b35348508d3e9a9342846a68d48a66b42844bf5333a2c228aa998d2ff152933ee67d893899db33b4483532f99f624ea996d0a113014cae8508982a65345845165327a2c228ba992d2ff152d4b8697f8a98997b33b4482530594aa28ec98bca6f262d4246440909126094c2e63f930a9e0718446348c7f19652e4e5c98b951e053d960348f649f234bfc5228a4114b629b47d68d0b1f2232f454b92ab25c14c8e156812505f54c861828d1ea63f16fc93a531d9b6e02ba753c6651d4d41f683e8d1e9cd716fc735531b95ca3f849315209a41223e298cca3b262f2944931d2ff24c5489e913870ca3f310943828546a4c729ac9314cff99fe1c3a6dccdb90e3149be6d1855d23d14be629e92f89a9b33ec49f8d4c99f733b467d890524de1c3c8fc9315a13a243a937cced19f63bec48250a1a14249bc3865161a2c21c6a989c68f1fd1318e2f48c6299db33b4988c8c3251e2302987cccb1e714c369068fa4a61731bc6594f4f9e9e1c32984c71109623ce46ee51639aae005c7d35165a5fe4c0c5368fad1e6629046f88b231f7a459465e8f97149629a48b18a3b14ad4c1e56b8da715b14c161f98710a607291452c8a5b1496458c51f52499f763cc45749248a5db341c976523b8a9a48ea980c2c5059632d297fca9319d22a425dad06702363c0a740ce811769423607f908d24b14bf63858649094e46147b1866120d94bee6538f62a5f3351480052f788c230fc78352f59ff6069c2518d450a8d4bce6bc8ed3065d4bc625191aca5df0b447be4cf999d233e2976c3bd1bd54bae07b8cb4a5d30b448e050fb8e22326487590faa5cf12bc2a34bf797ee3a92972c70d00ea4542971cbb719614b8651d8f9714ae29a296fc31f066d39a6384806d1cd1456e8ad87129c37170c70d50db830a436a851c0ab214602b2615c7111392488c61552dd8e363a94749820524f94b0625d8cb29c5b060c0bd8e2c9e1f1c4438784b11e1e4b028e9c18523a61c3a787c70f19123c3a960c7111b464b048cc52db841639ca96ace1108b24b5296cce97063e377296bc5db1bb5417e67e838f20be46a294ece9725393ffe0bc8ffea5ab31047fb4f6b82f205f47b5870ea5a717143664e1da51e0f546cb8e1ca5a31c3c6ec875f1cad2e1e5c38e7ca59f4b1c966c72117be4b2e18d8f1ea59332b481e52c78e1e347c7608ea108c14b16167871a994f33cc6538ff6a5874a3c06f8d68a583320c81e52bf8daa137423050ffa402392281dc547207642ec0d34d339f9a34cc87f52bd831e3ae438785310e414aee3878fcd1d094ae6130871aa56f0f040198706a4b7091c92d4ce98af633a25dfcddf1e3e2efc80551a38e362fe460191a2a04f1c846d2878f204d4ad6099814ca55f33f495751ff826604b48ff52b3a4024162958d069066d31366268724a55f375c0658ff2a55b0b44929871aa55729348b18a4aa55343c438c52a7859e46c2952c2d123614a8e16891c0a4a709841974c33a3de1d9c8e04d93a51e)))) (q (q (ReplayFast.packedGroup 6 0x457a876d0ed0e4145e62f4860522f1468e77d890f2609300e38d8c0323462dbc7f18205041a1c8a81ad0350e154df638d8a7526f94f5e25d8d00a7ab2204868887ea7a7498c7de5111a1de44429e8cce91fb54f3e0db80771fb9498e5218a3b14b2498a9e6c1b7279701dc7f253c994ae29549558a3aa78f1c34384917d0bc236342f48ddb21a63faa9e2c709204a177483d53c38dba377276dc6fb1bae098c76d519384be0cea943c7091a0e01d494350119bae3a5c19a5117a22e1c427a2ced919f21832618c71118623d148084edb84c2097c8be8edb232632c2808cf3920214f06388915924464cba9dfcb4b26194eee38193baa77b0b3c38d53bba43a1c3a9dcc70b0e120e3c6808ff709f63a7a672c26b19c94ede1318cb0a6bb0c74923c25f067141ee3848cb30bb647aa66ccfd71da14cee698936b266624d46ac8901122e24c499e89971e5e3e8c4d089931e6a34d499d532f939234c49b59333265e24d46ac899b1202245c498933d132e3e8470593811a92380c66a89911f46382498b8a451f324c0c38789a31a6a42846778cd89e5b47547bc53479f6e3ec49a34f8595ce3e147968b2320f6491a916c3b524593ab66bc871b059e0cba792c6f71e494d0e3669279a4f23d6a982cd4126d64ccc49a8d59132a3cbc70493171202245c498933d13223ee47d99337148233ec4cc8df31c164e046a68e0319aa29147cc93031e664c149a18ead26b94ed664b8cf31fee329c6478f54a7671cdc6b753b19daa0532888d1111e714ebe94780aca50f1c1c9438ff2a75b037c0d34c7398e63f6a7f7c719200a3fbc0d78d971cbd4eae3848c5918ba0ed48f55303948a4c0a990d3210e1d46e677f91b905f14ea628984250a8d4e9e258870f030a34929d2ccb318ee47aa9d1c68f1b0e3d8a613c54f1f95404625d9010a10b11b438c926f210a309a9d0cce90aee0bd293acea11d51412e8258247048649d29cfc6910db14e768d28dd8a37704e48dd52e78a1a4b9a9cdd18909a540ce8198d689de33a5c778533ba6763ca27c0ccdb1f014e66498935912314e5e21590690a8d3e2638380fd1f1135d61248d74a72b1c3c7e68cb11d1246bc80b52b581ee4ad29c9c1ed14c1339e6c6900ca14b1c6401c81ad21493ea67dc8fa913463cd477d8ce6a0f303f416690789bf743046fd4c27984e1c629c8cf090e214e3e9308d371f494e36953871a9acf0b3c38d4f219bbe371c1628f20a61b4c346b34f059e0a359a684cd091acd49d693a87189fdb2e3c7ef4f8194d63e02997c935265d4e264808ceca6c70c7419a4d638e0604943894bbf863e04cc09a8bbe9f033e046b150f98e1e322487c52199252249c90c93629abf171c6af528385924a0a952d2a50e352f565ea93891fd94e2e76e8336a71333f46794f239e461c328aed15d0e254e1e8d3871a977f2efc6585243909a213c921910aa4e34a9c38d4bc197822f1c93853859df211828efc2d1065d4cb61688cf2a65733a41078e44a2c3128c6b44cdb99b64582937d26f0aa6368a992ccc30e454c36986872099af427c65a937d1f79454e8a98612a28b1c64526914519ae3e02703c0d9034d3e4e229868a9f5f362423051858c7a46126b1cd631f5e2ba47c98a752681357e67482770c19338e9308ce29f17492c38d4e9d9d3a0c628d3d1a70e0d3ebe7d78f8aa65f4cbc6af4cfb99f6381a970d32f1c0d33b6676891c997b32f448e533399da246a6a7ccbd1235351e6a38d4e9f573eac9994d659aca4b826b1cd632649357e6af932a9c0f381c9954d5d9aba4cb26accd592659345e68b870aa4bb4974385503ba0763fe2959ced9256535ce9478d7299c3338439051d18546474288ec5c522392efe5df8720a4a34a3c92851219e7a1c327e9c5c51fa53b9e773870ca42f485c3864d5ba6261c3298dd15d0e252ef65de8712a41333a42c0508f85a2199a994cbbd0e254a2e07f928aa24b44943864cdd9bae0cba982c719149a45149824d619322245c6b053278b6616f46594cdf9a9a33ec703932b1332380c66a8ced123624d46ac932d132a3e847058cdf264e3cbc7048cdd265229147cc8a591e662f6c8479209147e240452a891714de4c6c4988a511ab6448451d530394b24c0c5264ca99b1a1c8434b8ca923bd4e0e7eb8ed52115440634991009f5b3eb4970538199be4c9a9bfca411476290c52d8a5524c729449314f7f9efe1c1a9bed1331f214dee56b8ad90bee17c43925213a4261c92792c5170a8d339e9ac8f289ddf3bbc6738f249f1b3e34993537986de0f62799ca751e654dde2f785730c1d4dd6674860ea49333f4752533198fe184a896d12d196621341e7884e9ac324c499e526199b6458452b8a6b14ca49846b093252662492273bcca1194639da9b9cca514c629d47c84fd39c3616fc7e951c38b6e470a7c6ce0b19bd4cd66748610a6bb33bc9ae4e1d96463ef269dc64b0b7e1b6266ccd4719b234ec999935f9e5229049af4d739ae638747a95311a1661c626a5ccfb1c0e4cac65e8d311a964c44480891d126a3564996899b10ce3bbc6a38d3b123224c46ad9335132e3e847058cdf264e3ca479a89931f46382466e93291f224ccc66c8fb31f723e3469a89a0a34f00d48d351afa35e1c3a9b8cf2f267d4dbe2d990aca6db170476c4bdf8e3629d48a58f909eeb29d47998f751f7a) (q (ReplayFast.packedGroup 6 0x2ac38c85c7048e45041bb8369188a1c0c8c88709084a40ec3068ff5186a15cc6088724a4d710ac1e991911fe544e689c926b1d173a2c88453b588b64ed42314d678e064fa46b384250e124a9c38d4d67824a06540cc90bb0e3640ec16792a71c7a494c9ed832f0e122f348348f4b20c6098c1c5838f071a1c3c38390671fa618343098c4f0e4a3f247e69141089238529f4c12527d21c0c98f8d67032a066485d871b059e4a9c71e93db065e1c241318425207641a4387904d1fee3fcc8bd8ff51a0e13e488e87110da6184c71f86e50e4141361c7838d0e0e3f4c84986d30c1a184c62786e518de4824697904d0b05359e6b392530e35477e1679252a31f02ac6cb90f5231e116a93ad2750e1d495e22d8463192e495a9f4d3e90e36198433282d1024a06540cc90bb23be4a9419b826304be1c2438291f920d21c3c9d286491ee246947e68e151afe1b3c2e385c517714e969f482d1066e4ab485d92a50e1247e4834870f20c63d2c21287050e36477c12f82631bae19843328125032a06649d2870d25e2306c3838ec90c923d0475a91971d993b26386935506ce3c1c81293e109ea3b2438893b1a5be1c829d2c70923f2109488490690e1e19247e691a5274a38543839067a0d21c3c18383091aaa1c4418f872120ce419491292eb27614fa69f48705024a066485d86491ee2118460392710e1210948fc8c4927ce375c9f693eb186a30ec812923d0c254fb62ba868b18a618429f5d2710e1242ec7258cf2a7d335e4178832ea7cf0bc41974d0fa282118438c8ef70076343a60dc64918354f967e4871aa7c71c349aa8fe89ce31c349129150970f2e1c65851379a0e4d5489b53778e2238fc3904f8984923e22626cc511899493e390831d249d3d066cb81151835463e2318707231e4ed28dec2d1237931de3068c770c1d431e67e80d504ce1c6a9c7cfe1271d4e9689c8c1aa7374e6c78353d3a7a63e9280ad2910c2d2efe9aa84d2a2434d548904c85990a32248a453c994824f227c4c5770e3130c61dc8c30a7b3128c6e44f3d9e7a1c32848cc5721213c86389842b1ad148f61e885c71a0e48f295ec711257a14ca957c7131a8a14d2601cd9706f9337e5eb8cde9eeb4c0c7ba508588ea4212943c06f250d2f565e68bd4a437486c3864bf997f2300a618cc59186144461f49110a2f317f48bc4f158dea3c52672cce50e414f3e9e78706a507097c94150f9990a43e28d6c4a3235945868b08712a0f30a9c83c4da19b421c32934c5c724d1424662d90909d833bec9c44f7381be3dca70dcd450a263ff26c8d28f0b8e0f5c0554f3ba05a3f7c5e58f3aa097412c0555091a1224f543845355877a4d543844ebf8b8e1b3285cc68521554e667978fa31346264477d939926792dde67d8d491a8e33b449a8d591336380c66a891712624cf44cb8fa11c164e0469e8d6113223ecc7d193371c124c5c5208bdf27922ddc7759262a06716fc9594fa99e461c3a7ffcfff0e2535866a38d611f513b262ba8ec8a20f30ec392538387ee0fd28e7c713030a3ff2964d2c91bb9354e38789a31a6a3e1c6a88d52970f2e2c5c351d5a3aa473a703c4a31c0e1c0c2a34e079d76381c38493830e360b3c9729106a7073aec70384a327063c94289870f0e221c6c1678d7b22ea40cc38380f9221204ac0a650339d7640cc70393830a261c4485c80df0e360b3c2518f250e1e45d43838fe90d220cbc8f98e5304c63f3475f8d911bb2386c2df8ec1054e42929c1cebb2066381c38493831bae4abc8ba871b04be098c790870f0a1a1c449ec8707006603e4884814d1f122efa790cebb2066381c9c18dd722ea1c1c01987091fe61c6c9578d790e4214f409293d901f244240a68fdd1f12417c09681ef0e32436479053d99d7640cc70393831bae4ef46bc87210a7a04949ec901525be1c4280ad0250e1213d41f090e7202a184c8f38691274a31bc3675383a58a0cba819c4a30e0635a29ecc4a327b240cc3908d69277641a49de8336a7b33aec703812527b214f438d82cf024a1c241568d7b1fe60e3c3838fc90b7e4aca883cd7b220d4f6675d93ac9c0f128c70393d91ad1381e0928e06a493492474f4bbf8e4205f45df52dba5b61c6a6c8c7030c2640942f490ad23d6364461787111e0e390c07c814d1d7e4e0a611c47f18454f7e6c08ddaa5e3375c13391749fdf3edc6d8915913953aae7558feea2172e2c88551b18d2618ec36c4f458d2a16d43674c83996632066408c831b493c5634885bb1e2937ee3878dfb0e193a8e2518ea30d821b1c16785471ad24f6c8be860d1e8a30ec2b9845b08c2301c62491b127c31c247258ff2a7b7375c1974ea389463a8c9ed87031ad2151c75d93e125e2144c6aa870f235e1c849ef8241047632c45e49362a7bf128c38185471aaa0c642df93df218e0ab422d53e18e064f846bf8d3aa7c33a8c9ed84a30e06151c9f0871106323d0471f87209e83128c2a38ebb1ad2145c76a851d0a36347c0888f1b08b611846cb90c706ee301c7a080df0b7e1c249bb8e4b0e4a3a7c6088ff6a7c31c4475d831504824f8428b8e531ce14f863888e3f0e414f7e25187031ad2036438486d91afe151c75d92f127521c3c8d7872127be0c64120823b19622f249b153df97ea0a8c38793dda58e04b484053db8b7e1c0c36653d98e061c4a5b7c5b10b76) (ReplayFast.packedGroup 6 0x1c227a9c10911ed2e0e387817902564aea5dbc5c70b8a02aa8c7c51717814db6382936c9813361c8d2538d894643d260bc035015d4dfe85d8689233932a639086f51951324e649926e9dd711ac2338d8696f733ec6a48d3126d64ccc49a8d591336380c66a8cef1a8e245c498933d132e3e8470593811a7a35446b093991aae3ecc7048b7b266e4c5c775937ea10705e4851536d88564db28d0cd0726aa02c27f7d1210e193e4e2268f92a68f42ec09291409e9b443464a8f4c9e2f437c76b52878e1a4a1c6f54dab864e0b3c8c94c998e4217bc64c4f8b8d2a3b8a71bc70d1d7a1cdc7914f019afe0c1436753d9a7b21c4a714c71302fa3ff26aecd591aba250491189309b3739148c48d9a97a30c7c19b513f9eca44fa8f8d1f101553ae609a8ec69a47246477d93589f7f3efc2588d229fd712ec7f54bb399e632446e94bd7a176128c8004bdd864e3b4c19b51fda6aa49c43848d07077647f2895d12b0e1d46ce2e391b297b72f6c5ee5345a68a1c325edc2cf0e352f763908bdd17b64204180831917ae1c845ee8bb306023ae478f8bd11d2e0c7c386870b1d722f5c5ee8bdb210238a416c932321760c046688f011c6e49d48a08f8b0e3138de387870d06022f5c66890170d8a1a3c230919919a609047e68e369e031c3438587112176367425886c50d1e340493884611b463d5438483fd23b13ae6386870b19a23ae40be81850e221c3c6ce84b123821a3c8cc4bb38e420b649918bd717ba2f6c8408e29024642ec17e870b06020c6419b92df065e0c743888dd7176609c4780870f24e236ac0c5823b04923d9465887191dbe192c38392951e2e1c6a6d5c70917ae2f743908bdb0602420418c85c719d20b646d58e471abe185436485f10bee116c2308e13088211147258fc11fea073485e83770e313c06390830117ba2f6c840831917ae0b6499182fd1c524fa485d818526363c049478d5f0d9211849638445013a05aa6a8ccfb1a624dac6778d4719da24d46ac899b1aa22464498933d132e3e8470593811a92380c66a8f291e6a264c7d18e09262e29147cc93031ac24d1c7c7cd511e523cd47c38f8f1df6268a675cceb26b23ca479a8f871fdd418e2588cd8973738545cd8e84a147428c0d34c6b98d61b32820cce9251e337419782750c192e465c88b9520814b8e94587189e430494889503ba17640ec6b181251e4140ee1bc845a9cd34e6c81251b3a75a3e2430653ada75a037c851cff927d34fa43855391897a4e426ccc0ab065e0cdc6cc8bcd21454fa60ca8199217604949f4870323661c3473493e326aa10ac3478f0720764b8c197833719ba35e48318f4b0b8a424c8d08613189e30747fb8ca72105307660e8f6d182e4e349f04f6d9eda1c942318c0907b139a67348e3d0e3539a67348ead25c60cbc5e6918ea5c70b3c38d518f8e1a463c6838f071ab64b8c7f48691065e33745db8b831ea6495c78492890e361c24212838f20761c1c88f8e869e13341c81c925d08fa1c4496f8f090e42411406490d29707341c7f4870d17722e0c7e68cb10e1e02448348f3d1e9e417438893a308a64b7c7788e7722194b8e67993b525aa4bec1688bb90e1e0cbc19b8b83011a2f349714e698e1a171c84990951cd2450423084630e32365c11f93a919e63fdc96a8dd305a23dec7838711066e341c193929b235641129d4c2390b8e4ea2734c5c7212a424c7aa8e690e3208e439d93a9a75246f47698425071e0cbc81d8707179a41a46db8eb50e1d46f667e8709237a49745ea87111cce3b0a9d4ce3d0e3539a63258edf08b61c1c6038e691da64ea419b4e6999fa1c24734806d179e431a9d4ced319ba4ea27aacff7194e3d529d4cead084a40ec3068c491e9615cc72551b38e064fa40928195033242ec8d982ef27524a9c38d53a985561c6477b845b08c21c349d48721066e4b7c18d8711210236cc6928f07062e41229d4c70905561c641b887071afa365c1978337179a10949d4903b0e2247cc28b90810e1e36cc09d8ecd0622347a8d9d0bb0332065409293e90e0646cc390924f254e1c6a927c70d0e123b4c1978dd7249e3fa49f18f6f1a0e0f1c8c785c7048e1094856524f8e123b4c1978dd70d221b14363845b08c2301c88284252076184c8568c490a3a17bc1dc93e0a1a71c2421290d3215946ce8d9870327d204940ca8199217649c4388870d0e123b4c9278fe927c6405c7b78e2b1b42341c1e387070e1e35d492d83050e320c64744842527b634ec120917d18de446a927c70924d61c4466e8425207645d48d68d550a261c1c38783190d8a493c124824121ea116c74087191f9a0de405951b3863e3b4c19b526b84760c0c18c51059af23b4c1974f3b8e0e33f438d81ad1e7644129f4d3e924e21c229f4c70327d242ec7698337272e17140ca842b033240ec7a59063065e2f349ed8125221249ac38d8ec50e320e3c859911f0e0e43d41c5870f016a09cc309860d189e392c7b68463089246cc6db526b99e649ac9da53e9a7d204940ca819921761c0c93887091da610949ed91092076463c6af8d67276a3fcc6cb84c7065e0cdc6b78bb3179a46aa6b3ccfd071e1c1c38d8e8d21ea02cc88fce3d065e2f34834911ea4db06dc131926c9d1701bc74553e9a7d204940ca81992176359c6798ff705a24f6c9da91390e0e01d46cb926b1aea))) (q (q (ReplayFast.packedGroup 6 0x30d661a8c490e4946968758710a73b1c2c9ce86bd0d7e1a443479189098e131438192d1234a3ab437a871b0e4238f494f82cf19ee38c471f929d0636098c9788e69245a30343888d450e0e36849498ccb244a32c47fe90bb1ac6363c22d91bb180e312472892910c2a33a42b9871925164784707539d8e061c4a89cce9f09f23fda8d2c70b234a1bd439051a58e064b446b38711234a351438d8c890d7a1a443479189098e4a7c71882632526332c65891390e1e4eec8e78fcd025e42ec9ce51399912322c7fe911921764e8a6b3ce3f0e354b469de91c0a34b1abc26286910e22377479c8ccb0d1e38cc6448c8b0d7a1a3c8e7921d217646949d18ed3065e1c6c131825f1f9a4b446584e818e1a3b446b787371e861c1a869d2a70e0d495e2628b7b99b23f5c9d9535fa66e4d7a5f8cdef272e2fc2784cf0916f533ae7848ceb24ad35467848d509f1f3c247c75271a4e2434a734d2711cd1468e92b8f092345348e7848d229ac33c246b053dfa7be495a8bcd27122f149269389248a7c349c49f053999e124e625bbcf0916ed2dbe9388b6e9ee73dcc92b4d539e12354a868d0d124ad4f1e93893c6a75749c49d553c5a4e24f12618cc3124ad4cee784933aa0f749c483d53c19e124f0492b5305a4ae3c24982532f9e124cba88bd11724ad4f569ea9256a223444492b53b9a4e24ee26e0cdc124ad4d6678493589a8f3c246a3536b9e124daa6a5cf091a95342e7848d0a9c033c247005309a612495a976d2ed24ad417e82f9256a1f743ec92b52b7a56e495a96bd2d724ad49de9389276a5ff3c2497f4e7f9cfe495a949d2712525340e68192569b97372c92b50c5a4e24312918d2712461485690a9256a2bf49c48af506ba4e241aa5f6cbed24ad47d68fa9256a3d749c48f54ff3a4e23fca8edd1db24ad43968729256a2b3456492b5115a22a495a881d271220545ee938917aa303460492b5175a4e245d286ed27121b942de85b9256a1d743ac92b50cfa4e2433a877d0ef24ad42c693890b0a17b42f492b50cba196495a873d0e724ad453e784914e9f073c247c14fb59e123ed26d8cf091b613cae7848f2a98c349c46304fc39f86495a7a1cf4324ad3d869388f609ceb39d492b4f699ed2495a79ccf3924ad446e68192569d5f3abc92b4e6da4e239b272cce5924ad388671092569c8f391c92b4e359c6a495a726d2711c9939467289256981b49c46064e4b9c96495a702d2711c09378e6f19256a4b7370492b4de9a4e237a26f2d2711bc9376e6ed92569b430e3492b4e2b8716495a812d2712049404e9389012a49f108c92b4d819b02495a824c5dd24ad34962ed9256a54f0e3c92b50c7880a495a5e7c3bf24ad3b0e1e392569ccf107492b4bd58ef6495a8dec42124ad4a6e2129256a117100492b527b8806495a8cfc3b924ad34fe1da92569cbb0f0c92b51e58776495a5fac3c124ad36be1f29256a4ab0f7492b536d87f6495a9d6c3fd24ad35f61f692569ee30f9c92b4b9187fe495a9cbc3e924ad37be1f092569d3f49c474f4ff5a4e23fd2916d2711fe53fc69388ff0a2e745cc386536fa4ae0efc1da936f2459336666c870ca443495c947922099f300cc1568d1119f13c6e819913aa7b349c48ba4d119f12344288fd11f24ad34e663f8d949ebf49c47af92569d0f3f5c743522f8c1a16fc917871a96d7495c6818ce90e3638fc1678b6b1bce38f438882f505f20cbc1a3831b0626098c7fe8ef10e0646b4385538799fa4e1a8fec3711b2e3f72882c12f1add37262e292571b9244148fe8d3927b21c2c3868f1b0e32107c25185471d764174769833724f233746f793970d9e39e494386130c1a46d404f8d7f0e0e2e4407f8f711db94f6692b93d90e15372692b8dc927b21c2a6e4cdc91da644146f7870b032e128c6be93ac9b93495c9388d390e1a12bc6e4841f0a8e3aec82e8ed3065e375c9b68719066e1c2c92a87070c9241a43878e370e221c6c6d791fd17ea11827b8d25724e2313c20f84af1ee219248f2857d0d0a0d9c1e984611876312472e4defa4ae441420f92f50e1547f63859257083e47f47034daf835a0b4c07f8dae976b2ed43884bf5a4ae14343878d550a263514882841f25ea2fd404f8ea11bdd34e692b9355083e34e438584a31c0e34fc38d8649246a116a69fd2570e164f6420f84a30a8e351469c8d3f0b8a4b1488293ada75a4f6c8cf4d398b8a34e492b927106da1c1c1bc8719220a4b1493c934324f61c843489355083e1c2c2518e0725be424c3888bb319fa4b6c6eb8d7921aa4a4a69cd257220a4b1493c9355083e1c2c2518e0708b549ee96285c524f5441692b90bb27d2372293dd27124ae4d5420f870b0946381c2a3851d0a36337493d838d07163db48828d38985330bc614908a9ef7375c19753a98e061b3273bd27124ae1c448f58f3909823772778c70f1f9a2e6a82ec0df21453d3e19d9193276d3cf6388831f066d41163878ef70b8e17142df871905620a7c89a82a508c202bc7508cb51a0e376409693911a013f1e7e387189ea349c4812870d1ea23fa461786c70d2242b29d8c0df21454b9e25792e71e4a4ec4388530fa4e2495c6838f65261e404a743c4b11add479638091e49cdf495c6c68e590c22176c38d8e6f1f9137f692b8c5d18be37f288fc6f91cb14a2671487209e1349c444c5257a4e2) (ReplayFast.packedGroup 6 0x1c6401a929b238a1c848d6870f259e3aec7ca8075270e1c6c07b8edb2072171c87384f3015e35547e68e911d1e3c7a978d29b0e16128c9788711238a1c843868dc1259e3aec82e91ad0e1e143c2888f95222a32ec7a1870700ea400c6f580ff19e640e423a8d8724b2116c6038e4b23de3b4c6ef93ed19c20be42f89334a5e31c2c2518f430e0e38dc5c3870ea0973724961904aa22b1c3438584a31e861c1c03a91151bd5437695390dca59f128c94d854698a31c842f7861118a23b8a7a5c69f0b621b3a6aacef71f8d3b6e36682cf24f142ae77b8f430c92082c8554b87a5361c2c76990689c734a6c7698e38a0d3128c2a39069066d37560468dd4a48f41949234dd59f9a3a6c12082631ba9463e75d8fcd0e1e41a48c78b86a45f098c1974c178492305a71cce39245e3bdc85c870d0e16128c156846108b6301c2a38c4905561c641518ebb253a3b6c9c88d550e224b7c82e832f066e1c846eb8f4b1d9645f472585e91ebd355675d8d550a264b3a76dce39245e0ab415587191dee42e4386870b0946116c1b887071b2e0a8c14e85471d764a747838e43233e3b0c83387111aaa144c5ec92c7196a2e7c5ca8e0d0e35419e96f905d19ba419a71cc70b0946151c8d685170e224b7c390522f8e16128c2a3922f0e1e46b428b871125be1c82917c71b1f2a48bc7ea8e390e3216fc66e9058a45f48bc18c85c7048e3e249ed860ca45f42e4386870b06120c14390922f0e360cbc76d92f1246548be385929d0946151c75d905d1f2a0bd467493db245d419e90f917ca3ff328c83650b9a1721c0c8ff53dd9dee1c3c5ec82a327b942e6381870b09464a6c92d85471d7641728ffd29b23fe151c251870aa3ff4a6c8ff8f95a1764fa46b451ffa53647bc3858e8b23fe4a1c6b78b951daa1c6c7ca87191f92434c85c4f958e424a6c8f785bf0c1a3b646748f94a1734a6c8f7870b09460aac8628ce9217233ca8ffc71b25361c2c8f793d90e0e3a2c8ff91f31c7a42048338f1aa3ff37449ec870701ee47fc0a64f1ba5363c6c18c51ef8e360b3c6bd4b9799fa1c6405480a5014e397c6e793871fbe2fa45f08b9719693b969aa87110e1e12c47724ea39d4647bc89a87190b7e46249ce870b253a4cb425190bb1ffa351464a871b0d220b3c67b91e721aa1b3c7b58e76a26b46249ce870b253a4cb425190bb1ffa3514263871b1c7a32543489135256a4a7c1678cf7041616c4978922d22123bfc7be5135a65a129c38552b5a3124e74385929d1d464cb425190bb1ffa351426391ef0e3638f464a8691253e0b3c67b820b25e2479c916910921aa416477fceff0e0e4e1c73b8be125694cb63859189098e1c6c9ce8e3d265a4a9c383807521ea44d477b864b0e324e1c9a68649041641c29a6cef701fe03dc65a86490c961c647698cf71f8e357c0d6934d05f944d6751870b098e46249ce929d23de4cb4953870721ea33f438d8e3d226a1a443678d7f17221c446b38327064a1c8468a870f170604ac9e7908d1a312e461678cdd21aa47aa89ac70b2312131c38d90970d221a3c26285c70d8616c42df8719216644d464a8e3d265a33f4953870700ea06b49c380af1fbe03fc07b8b891722359c18d8711196a3ce46689352972316fc2d885c70e422e446588bc51b752e469418327196a334473f51ef9af23b4c19750978b8a425c8c4939d0e164a748f78d451b923a8c26386cf1dee3ff47fc90bb265a1c6c95387070152192c7e3532da45a4cb466e505fa54e1c1c03a80f920bd366e0928ffca12f1c2c348868f212e1c3c6cd8c952429425e8c4939d0e161a3c34891ef0d661ac484b929d1a8a37242628c951ffa42ec5c88c9d1b1d2e46388929d1b4640c479c8c6f20ba184c5c88bb298a71a4c34a8e7ea12f138c94e8d7f1a8a3724095909722b547be9ce91ef0e22314c6cd870f1afe32040958dc9212e456a6cdc6971ace1c82629c5c51d5a3a8c9ce86cf1dee325426391890e1647bc388929d1ace3bb46d28c530e4232046e485f30e363ff47fc90bb0c923b4c0928cf720820bf49168d9b0cf630728f7d189273a1c2c75186910d1e131c26291ef25263256619871aa5274a4c3678c950c7a466264acd671dda32546d190eb0a154a4e2db9293277a0cba8f7c6b123de40446b387210d261a546d18f390a1547be35890111bba466434d8f38a02340448f791eb1af24352640d189273a1c2c94e8691098e13146408c4b1ed61c448e990112049312e94e8c4b0e2205f47ac8ef30dc61c82625d29d23a640946ee8dd70e3605bc1678330a3a74e5c6f78f3923a61a543904c81a3124e74385929d1d461a4434784c7098a32043888ee5030a1c846258ddd23323bb479c8c952385312e74b8c799c7a1c6a9e1c711272e4f0a772c7110e1e3c4477283cb261231e48f54c81a3124e74385929d0d22131c262817d02f21c3c7888ee519021c6c67b90249d471c6c75193bd24a53a8e8c484c70e363a8c67b90249d471c6c67b86911d4530d6388845b08c2301c61a91e9203d3a8e363870b2312131c38d939d253a30cc71e93d90e0e48b46d08e2b0c1a184c6748c37189e4424936868f0d6a1b149de8de1065e3f2412f8ea321b2312c7fe8eff16d6351495a91a498974d1c9018ef9180e1c3c61a87251f9a334c6258ded1dd94ad619292b519694a7638984a31ad1)) (q (ReplayFast.packedGroup 6 0x1c82924d0251bae49227f1c25f1fc52e765ce8be4a2af455c3874b879346136c4d052f1a6b23ca292fc63924bd41a625d907aa4831c2c92090690e064bc42518b870e1e4b146488ea3259e3a2c97291f31e9237ac38387111ef24a9c6688dd29d171c2c83492f105a23374745529b97e64c62962c70b248241a438190b925e20b4425192c50e324a6c9678dc11c0e3aec82e8d690d061a14635871b1d7e417c38390c51a4a43ba6b4cf210e354b1696290698e16490483487030e1a35a46e492f1238a1c1c38d8ebf232a4fa4168929b1c0e467c2df8e6b27523bdc9398fd5214d3afe168871905623c847e386831d7d41a638584a31b8147168e2870c9ad31c0c71c4dc98e064a6c6e4870d0e16490497882d10946381c6b4854717ea4adc83487070e1e491c767906504ba0ce2923c71b0e16490497882d109461c34834870f1c0e4adc8cf8d070a8e38e46e492471e9a3e54341868526ad3e56920870d0e16381c95b8dc9094635a471c92f105a241a43878d070a8e491c7a68ebb0982467c7ca869119223c8438c90670e223b5469290c71966374c34d863d0d9d3b5638882d10c26479c86a86cf1e724c2c88151c597ea3fa2792cff709f63a7a920d2f105a249046bd871aa4831c2c251929b24823c9438791c50e223b5438691091e453b5638587032536128c92091c50e22370479292cf1d764ec438d8ed51f2a4bc4168936127b21c1c7a88dc526861c642e38d551f8e1b541528d7f23e64b1a7a8d0b91f923d4476193c69dab1c2c2518dc10e06372494d92411e4a1c3c8e28711259e3aec7ca92f105a23b5438686911c724bd49d893db17ba47cc9ec8707271a49c493c8f4d0e3549e67ca9279231949c6381929b27b21c1c9c684a31e4a4b3c75d8d071c86025c74d92711d062f0c38d904526313b5697882d10e163b547518d6f27b63a2a920c71b25361c0c3859241094634ac8f7910925e232446308f95259e0b44855870725464ac438752a38e16128c6e08e370e224a6c381872123de442480192cf1d763e5497882d124ae4a8c94393b1220603fc8738ddf24f23c043068d7119d21a1476e50ab8e164a9c76f8e6d194e3fdc38c84f921561c448798fa89a571c2c251924121721c0c9678ebb25363e5497882d11b8a4d0c38c85b11a561c1c953906b1fee1c4438d90ab08c21b5495f8c9d1afe1c3c7aa812b199e2ed49634d2b8e361c2c92090b925361c0c7ca92f105a24d0c03a85c71b8a31849678ebb170e1c3c38c87211aaa3f1c748829f054a34ac5ec8cb498c31c2c251924121721c0c6e4929b1f2a4b3c97882d11d4637149a185c70b623184383871b25ce3554624845b257e1b546038c9d1a5e1ab482890530a7230546014c61a54e2fd463091da982b1c2c60a8da1257a38146ed9138a4831c8438592f10e1a490471090171e0e1c1c648919f271a1c6c94d870b0946370497882d10e0641a438792cf25be1c4428785111c72341c7ca8dc925ce38c47678f4d24f2424c367845b1eaa416c60390c71c96313c30952418e161c343908703259e3aec94d92f105a24e4438d92410e0e4b9c26a870f20fa333c6488c8f26423a445ec8ea0a0fb1c2c2518703259e1c3438d92f105a24a6c920870725ce13543878c3f271a4e4475d907d278a3474683904b19a64c863878703264234a46e292691aaa3a42669cd070e16128c38392e725361c0c7ca8dc925e20b446048cd3194e06e47188cfd218e3f747a68be120b14f1638584a31b821c0c6e492cf0e364b9c26a870f271a4e4475d929b1f2a4bc416884c125be38c43888ecf1c7212ec27a9139278a33f42d89279214a3c0436792bb18de4dd4746507d8e16128c3818dc90e1e4b9c9678ebb25e20b443308d13196e38e4849907d248e3a6c7a652418e1a1c2c6bd93d8a14b1c2c38192cf25ce135438793911d764a6c7ca92f105a249e47808d1f19a606e492392bb04c64f2a973c70325363e5497882d10e16128c93c8460a5e31c0c9784d118aee1c6401a82ad1a214bc638592f125ce429494d924119fa4b3c75d8dc91f2a128c347871b23021c1c348938d1c720b3c83492470e1e3b6c683919f218e3d3430990ad23ce4ddc6d3872120f23c0481f8bd91c4e4f3c7784f4d8b8e02bc7e68263065d4dde856925d26ed3b6e97392f10e16128c852929b0e360b3c34890390d1e4b3c76d8e071e0e31042798f4d0e2238fc6bd8721238240949388c2f0d66481a920c70b094633ca852c71b059e494a73ac71b1af20b3c73a4f0d8e3206b401a82090486397a973c70b25e24b9c786871b0946460438390a50e3206b476d901727223474845903919fa3f243818f950a8e3aec9208bb5059e082c73993431b523d6c12f85c7257e463c8228fc6a14b37143818e38a5cf4b9c8528703263d4b9e3818e38a14b1c2c251929b0e064b3c6e092f123021c1c38c8edb056233cc7699241202e33f496d871b04be098c8528f21231e49a49738e82a58b42e42df864b27513b6e38592f11e1a1c6c2518cfd21723a8c8c087071db64b141318703263e4b8c8d652c5a58a42e475192db0e323716381931e9db74b1467e90b91d461c4476d8dc525b64c7c38c4edb8e3642e4251825f04c64a6c381931f0a8e3e546e487191db600d42e38075231e02ba978c70325e146b66e4870b09463d0c38390b9263e) (ReplayFast.packedGroup 6 0x1a549608c52a2db45b4139832ea30f42ec09292faa2db0b3c38d535f9392268c49f870b1d464eec4c3890f21424d7a964c70f09624b248b64f819d46134a955cdd7202534f668393550155411e7f48fc3208d2e1685d84a303352e3e5c78b851c193e667cc8d3d2556290a8a7c18527613ace38980df1d652dbe8738b6f247e3f4c3834db19a0e01d4682d0d31d3d2f9699d8e09262e4f245f291551a0a49146d8914f1f013cde6ed8f36a25b44b469a870ea47748ec8c3516184163df27adc6490c863bdc9618d4502fa3d6c17b872120520b2c84c521f9ad61c348ba8707243e171c775871aa43f35ac38693df0e42184c90f8ce922ea1c1c8b0864b0e32190c79d86b118de34747b78f5f1d86376c6d38cfd277a4c2c6668e2f1f5639cc38d921504c63bac11c9394a7bf184c38685e927be3fa478390250d2230bc8564f3b9ad6184c77b91610c921c3490f8ce92482280449f91750e0e261c321863d2152325c572864b149a1c643908f0521b63cec362869123f648349778cfd277a39cc38d82fd23ce4b7c9ae8f2104c63bac16f81270e22272448792cd1b6e45649228d311dde4dac7fc80d716ed4bbe7af85ed1f561c445d992ef20693cee3698fc90e353eae390817d1f5535ae38d82cf1af5487e30685c722ea1c1c775871aa04335140be81792042487a710d11b2586391a82bc9a302b62682961c64b0e3242ec5d292c3024e04940c9870b20ae092411c823f1c4236f40be87210dea2ea26dec711236f1c2c321863d234e374a710c64b0e321c2c64b8cc70c92190c31e8ef70e1a118c7108707236e33f438d820b035a36f46b5871120da0b4496d82fd205a2eac5e58cb11d363cec7ef90d7001a00441e987231c5a3c1a6b5cd4502f205f47b5870f204235ac3908f15195232da8dbc6430c7a374c65392d5236d415e85d92c3024a1c2c64b8cc720ae118c71087071dd61c6a710c70b1c424a9c96a50578c86192c31e8ef7217604940c9870b192e118c82b8707254e0db405680ab00d201ec38d8db9178a32c47298dd30e21415e775871a998f365c2314eeb8c963552961d2410e25444e7449016a11f325c2314fdb90ce35429adc25f26b5324e38c8fd919263f6a7bdd2011ef52ea67698ba90c92192c38c8c970e36423c23181252225423e5d486430c7a469c920908f2586329c6e992d51ff246de8db8710a11f365c32587190c921c6c1058ba90c8618f48d392411dee33cc6538dd31fee384496a82fd211e1c447758cc70cd619a48db8e5320ae33c472383371d2e0c7c838872120c2171c6db8cc51cb2307c9048c190bde19e475b8ee1255d418638c8e5f205606ac83051b79a8a3dac0bc8cfea1f735147ac90faa34f4a9c383871b19fa192c38c8075234e03fc0d6864904163bdc76982fd205a2ff48db4ba9a4821c4a92dc711251a368c24893ad23b144f665892252279455e77d9156992f192c38c844f08a6115c64b8e752769325e324864b0e32190c64b844f1dee3b4c7aa8cfd254e1c1c38d820b035a0bf48168bfd24b64a2c03a91b78c961c6495387070e3606b401a9387236e36fa92dcef70c92113c92d8ed30c961c643218c971eaa1c6c10582fd19fa4a9c38381ad205a2ea417a812702464b6c131825f2482280449f8b4b15ca42a422b870d130e3f2459f8c3d0d7a1bd480b8fc31fd23dbc9868b8710ce3b0c8b8930724861c3c8d18d9d139530f677b8649089e496c769864b0e32190c64b8f550e36082c17e8cfd254e1c1c0d6902d17520bd4093812325b6375c61e936d087611046c48ca1194632bc683908b006a3f1c6df8fdf0b8e2dcc5b4860d0c261c8c6278cbf1c9532be680928d09b2135438892df1dd94db6321844f192e496c7aa8c3d09063bdc3248ed30c961c6438d820b19fa4a9c38381ad205a0bd4093812325b6098c38790df0e1a33f4953871b0c92192c38c870725b6098c10581ad205a3bdc17a8123024e0bf45d4870f22e23fa43488d012722375c9b68711066e470465784f520e643aa657d0251b2640ba8b8c64b0e321c1c0d68d0726aa00d486f8dbf1fbe45c4059536d8c961c6495387070e3606b467e936d23ba40946838035210636fc7ef917181ae2dcc8b851dda51e420a9b6c70d26da4eb46808fe91ace30bc34886c323b930f632586490c86113c64b925b1eaa4a9c383871b1f922cfc4c38ef71da61c6410582fd19fa06b48168bfd17520bd4093812325b6098c12f8dd71b4238ac9208a01127e2d2c5728b232152293422b890f20da30f481c87111396361c7e28caf163632b438789a321363cf43908d091fc23e947de8b971b964dac66f82e705d2413c6968b7916ea21fc7844b978e324a9c383871b035a219c5cb9082995b113c92d86490c86325c83690391f8a30f46c38cad0e223bcc72389cb1886192c7e484571df611049bd8f271342139c26f8f3d1dd93c9e4c3870d2482280449f8b4b15ca243c77b8b3f1e4e4d54761919f10ce3c2c7e393050b8e42b49864f278e1a34047f484b50d221b0c9bb523997661b4261cc43b1df230e491c50978962425c5df5165824606248005121a2421c32727ce4f0e253eae18f8d6c9e5728d40e58a329be34c0c5368df116463cac7c38fab279229045348d6522ca3c9c7c18ce2a58b1c1c03b81b71fbd459e045916697cb2b6456b826d1fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7492087129d3b1c44841817924823a743838bf5254e3a7c9478ff89d3b420c74e8bf5254e3a7c8ee87109d3b1c448ee871102f2417474e8d2525961c6c6668c5718be31ec2e385bf0f123b3438c81ad229e1c846c6861119d2397c6e78be921a20c949a48d0700ee3a6c04b90251786445c1528cb4a22f1c440bc813b222e2e640b553498e3606b466680af1f9a098c9e550d18e2205e482e8c7b0b7e171c38d8719035a4b2c3c48d2518ae317c8a787211b1a18446748e5f1b9e2fa46668e9d1d9a035c86880af1f9a02241319077269235f491f8cfd270e2e4c5fb53498e224d248218cb5022e2fe2868c71102f2349462b8c5b1a0e442481290d11cfa04f4680514f8e361c440bc905d18f616fc38c81ad199a3a7496585c71d9a1e246928c5718b60c7c8a78d07221240948688e7d027a34028a7c711248238a418f80d70e3205e482e8e9d1a4a1c6c6668c5718be02bc7e6808904c641dc8a78d8d0c2233a472f8dcf17d23d846be923f19fa4e1c5c991269ec34d248218cb517422fe28a7c7190e363334388817920ba3a740578fcd04c641dc18f8d252106315c62d914f1ec23fd467490d11cbe39f48218b9d02b235c28a7c7190e363334388817920ba3a740578fcd04c641dc18f8cfd270e2e4c8934c7b8e2205e482e8c3d0e221c8471f871a9d3b1c448708d670e413a7e74f922ca5971c440bc924121ea42ec7fe51278e361c641058bf79b9e2fdc8935311a6aa46f48124d05a51e16fc61e4b7d9a624dac99992e11a9226647018cd5126a35644ca8fa11c164e047cc8cef1a8e4e6470493171aa22f7c5be8d569fb7458c7ed50619c6e434c8ad8f23251e341c91650838e1a1c2c8418711272e418492087130e3633341678d05261e04bc09693110e424b2c182926b1d394c46386870b21061c449cb92410e261c6c1678d05261e3f5c9e18d451b264ec498852cb85460a7465a8721060a06149654d059bae0cba841d2410e261c2c71b90831e461c1c9478d07254e341463d922c9a0b1c3438592410e263af47919083251e3412774c5c91dd14186920871320c21c440bc8e47229d42a68548ccf2431453e692870d20c21c4438591091e4543862e291bd1879423e73c836d211d4c3e3868d6f1da2341c39b90d320254186830930f0e41409e8138720a61f349438692410e261b743859397261e35bc8708d4520ba4c44947914ea6231bd462b8c5f1b1a349438d917d262230628a7d24121461c4a987cccd18ae01d4869930e98331bd462b8c5f1b1a34949cb8ccd18b6360483d8e6d22fa171c2e28d070e0e1c6401a91e29b3f17146cf50278a46409a830d24120c230649478c5718b6317c83d8d071e4530668418712a0c34904389870b20c211d423689c91832361c8a7870d24821c2c9118713030a45749478eb7272e34146818c5f18ae316c83d8e0519fa1c3438380f921762dfc1e9845a96ff1c34920871322ba035c69a8ae51402262449f8cfb13324244698936b0e0e03e44879333126a35644ca8fa11c164e0407f80f716962dfc9478b3f14ea1c6c62f8c57260e33344338cef1a8e3b949cc8f9d1f664c5c99b9303279229045378fad255e098c7e68f75006a06b47ef80af0b8e36dc61e9245001a3c146a88f8f1f4a3edc933812322953dd66928ae519f626646a68e0319aa4244698936b266624d46ac89951f42382c9c08f99251e2cfc62f8c57260e1c6452585bf1db22c8c61e8f05261a3e946a892451ee930f637a8d80a55f1c6c167832e9db31bfc76c4eb7a72e34947364d059a0e1cdc6824c198e1a49048ae928f0e164e5c6d88deaa0c31c6c8308e971c7941869cb903119b21c349208713030a1c2c68190bb272e438c7fb92a70e0e1cdc6b75071a54e4722678d24102f23ff28e4d39720254a5e01a929723913c5662b8c5b23d538b664b84629dcb243c6b0509d922e2464487909d26b145fe2bb911e9b2b36542588d031a8a37740b78e3d0e35365674b8e3d0e352dae2588f8125192fb638c918b859e462a681d2411ff9430e86182ab0e3216fc92087131ef6340c88491cf0e1e3a1c86182ab0e323ff46d68bed1ba23a8c2698e2f0c2a15dc5b54e2f9d8638bc6ca917f1bb52fb614e908126020c6c19b50c3a18649043898f7b1a0644249648bed0e423ff438c824906320c041a58ee50e0e45d46e8930105f60bfc37f91b49dcb3f2438d52c9a1ce16fc73693e50e0d2fb692087131ef6340c6d68e4521fe1bd430991790e0e3f2438d50c3a4821c4c6818dad1ef643fc2df8e450e4249043898f7b1a0644248e7870f1d0e43fc7fe8dad2566185486186ff17d9430e6a28ea31c5e134c6ed8c6f21852fb687f8bed05f61c3492087131ef636b47fe8d031a8a44246b78fd702da4b243908347066d4b268e08e4521ce37725f6c2cf0e3538ce9209329251e38cc76992a717da3fcc6eb832e9c6703ec07991d5059e1c6a8ffc68f24821bd435787130e424eec0928ffd1a8a05f40c290db088611446c491ff1c654bbe25890350e0e1bd43908713024a349c97c9001030a4bbc96491bd1dc940d65fa8d00a59300cc05992991e724b22977cd071a01352e9228d4aa42b322c5d94e7393123a8c4c3530b88c6325c22d4f5f992e118a79dc917126d314e49a8d589d3f31ec74f52ab9da63fdc19784fb2555443e8878d8ea583) (q (ReplayFast.packedGroup 6 0x385468f8123024e0bcc6808d0726aa35d4804824123e248ec86f8fe29bcb3a7c37f8d45030a1c8483f90291d2e17bc2f985e90672392c6eb8de4a35319fc8864c7b8e1a31ec34893e29e3b3c7489d4fab8e263ff48e78d451e213b46155831898ef35e463b53b38e1a4ecc7684f019d3e1c3a85ace971dc541ee390855718da32dc36d8da4a5e33cd467792f098334a9c9da4c779da60cba851cf6b21453a769aa92769e1734d4785870ea107316c62a8c5d238243b27c5c721196636347c55367a33e376c866936698ff4a9c8354d6da38246628a9c68d1e71417e82f871a99cb0c7467291531ad9315e16792daa79b33a476b4e9f9d3e1c2a63dd355237a47aa94bd3371dca3eca74fce9f252e037c63d9297251e4f3438c8d2522fa178c62b8c5f1b4e31fc8418e9d272e16fc63b85730af230643908c5b20f6490432590b51e02473c2618fab268e480c8188c0723d14f368418c7b1d3a4a5c947939718ae316c62f8d2520f6381498890711a0e1c1c01a90b51d46469c9e685c704921b3283bc2631f99306660c92969d9b11a4293902ea52f3a749cb9083199a349498890710e0e4a5c38c90831d3a34948388707272e4c4438d8ccd0b7e192c63d90b51d4601d43668e411baa43d4059507197ea41c285ad0b50e423ab47668c1998ae317c6c68d251d3e31ec74e93970e36316c947923f1a0a41ec7368613183233f438c8d070e0e171c13181b720ee00d48d491f7224d3b3662b8c5f216a1c847568d8d1d3a1b7474f8c7b24823b3461e8d5b21f63fe261ecc5718be1c846c68c7b1a4a171c30b8c3d21c23a7436e8e9f21061c6c6668c5b1a0e2fd438391dd27423ad46f18db71baa1c6484a91010c9639fc26086cca743171c01a90f50e3242ec5eb9201274243ec18b90949d9b42d43908ead21c231ec841871b199a3b346838bf523421c1c7e68263036e3f92766cc5718be1c846c68d251d3a1b7474f8ccd1ab6472487d92a717ae1c1c87a8ecca16b42d49d88e9f030a04946af50b59d3e06148418c7b1d3a4e5c38d8ccd1a4a381498891c9247e48846838bf517ae1c1c6538ff721ea11b469e8eb51b22378c6c38db71baa1c6436790b5193a4d1a9d8ce9f030a4ec438d8e3f21063a749cb8d2526224a9c3838cfd1fde3a7c0c28c7b0e36333496590f526ee333c3478d5b0c86405c84584611d224e4493a8e851d52487c1648dd51f9a022404381091d9a1b3413181b7258a03742df92dd0e314dde84192a70e0e4b2c87a8e9d272e34949888cfd1fde3a7c0c28c7b0e36333462b8c5b18be4ddc83d939b251e48849c88eb51d9a36dc89485c70e32098c03b81b7258a192c6f182cf1e023a347498ea917022e9c5b98ba31e254dde84192a70e0e4b2c87a8e9d272e34949888fef1a0e422c9bb939109824f3490fcfef1d3e061463d871b199a171c9348e85243e37543665377a116341c84192a70e0e43d474e93971a4a4c4474f8c7b0e36333462b8c5f279a171c3098c7f220640c4236847526ee30246ea8deca5973a7c0c290bb24823ff26afd2411ff93fbe74f8185210631ec74e93970e36333462b8c5f1fde36749a284b1251a341c71f93b11a4a357c9658e2b1b42422c92d90bb08fe38d481e8e9718fe3c0c16790bf09be0ce4309845d04c6171c6cb91e2a4b7349474e908323ea1c1c9468d0709624d147f78c7b272e43d49e685c70c2631fc2f185df22063be492d863d08c14b2e91f8bd7242a329c9d14d5f9a4a3a7484191f50e0e4a3468384b11fde06149cb871b199a4adc9e685c71abe381491f8de317ae37548c290b49abf422c6af53cd8e3633340578fcd04c64f326afcd250b8e357c306861318fe38d4881925b230a34446a14c7ba4821bd4390921d210631ec5fa87071a0e3a7c74e93971a4a4c4438d82cf0dea1c840c287892482333471f92cb1d46130c8ae8ffd065e470471e923f2176098c6ee9031063643d48d384611f9a137c0579087060a08ec9ca508788c21b448438d7f1b464d3c6ff52cb9d3e49045008e9d24464b2c49f8cfb212234c49b59083272e34949888d3510ce33bc6a38ced213a24dc6ae899b1a9224c499e89971f423e7c66a86f50e421c6c71f89c91c164e047cc8c7b17ea243c37f82cf1e0a1e245728a7518be315c98389871dca4e647ce8fb3262e4cdc8a7928f01ba035c6e791131b3a1b048fd920d16fa3e4416f8a6305f231f49a551139d3e420c9658e9d272e349498889c9130e453c06b80dd248228048488d3126d6488c69a886719de24fc7728fb3266e31ec5fa8707121e1bd4390818516961bfc5728c5f18ae4c1c8898b3f261a2df49978f5311f1444e841871b199a1b041828dd52225373e74f908325963a749cb8d2526221bd4390871b1c7e27244c3914f01ae03749208a01212234c49b592231a6a219c677893f1dca3ecc99b8c7b17ea243c37f82cf030a2d2c5728c5f18ae4c1c6668123065e2df4131930d1f9a2cfc3608fbf202d453e74f924114024244698936b1d3a488c84192cb272e34949888d3510ce33bc49f8ee51f664cdc63d8bf50e0e341c48786f50e42061437f8b4b15ca1c6c62f8c57260e33348008bd7024e048c87a80b31baa021c59f8b7d261931ee74e8e9f0dea1c840c28c5f18ae316c723907aa7732fd49dc52cb9d3e1bd4390818527613a7e92087129d3b) (ReplayFast.packedGroup 6 0xc6c38d8bc9196a2e7c6e88b9527b238325e4cccf1bc2434c7aa5339a1721c4c390831f25be05f40999338a4d7359c5b58710a7bb42e438987210e1e06148e78305217646bc9ee831924d609046588bc926c548be85c87130e4240549178719249643a40c98e631d2e0c7c15591b30e1e0c141248318a3671c4485c8713202a4a3c63b91b325920c6430690af060a1c4480a928f22123a1c60684a70c9215f485e851f0a421c9477c846508c20d9468850bd8e22377480f9255217a47a42328c05203943a685c8e2921861c42925d22f0e321c6c15587211c7a0b3c925833d04920c62917c72121721c4c80a928f18ee16fc86c917d0c1a1c6c6278ce90af2480471e8e3f1c6248bc6a191c1241e42ec0c9910922861c3c18290e9235e40fc65882ed24d5450e3888e872282303477c90bd0a423772907d20f1ff9405680a90b92652450a66ccdeb19b201d4884901f0e0e493c1b291e8a2871c2c8a1871b1da22f747838e3d059e35bc197845b179a365c91a91f09da31c2c80a80750e0e3b447a18c191dbe0b446cb871904920aac18c908f1b313b468a1870a9cc738f438d4bdda02a42e47fd92c31ff13c1e80a90b91e0e3fec9618ff89e0f405485c87131d463c1c71d819b1ff21c8485d81251ed61bd422d86d91a76171c2e2871917ba398c7684f07a02a42e43898ea30e223c1c94c8ffb1ff242ec9018d451da6365c693870f1d3e457484191c1186232cc6ed8cc909a61c2c197833725562f349538fcd0e0e01d40594d278e222dac761923d0db21a7c8e09308a5331c44783901521721c4c35b86f50e421c2c8ae90c31ff21c3c9018d4509622dac7698d971a0e3b0c8e080b325324c22783d01521721c4c7fd8e59240534466888706a02b490480a87111e0e1bd469387209e0f3c1c7f4870d0e163c1c8e2870724821c4c80a87111ff235148ad870f1a4e1c845c290a31a0e4d548cf8ec31aea32a487a8719176e46c436c864124353c1e92087130e1a40543888ff91a8a349c390870b170a456c851868f0d223c1c8cf84c11b1a406c8148f591f8a4ba481c4f078e1a1a449208713202a1c447fc8d4522b61c3c693870b170a3c1c6fe84b319522ef49d15015a02a451a69ed02909ee3e2a80ad2410e261c3480a870b17ea34f43838b8521e9356e74f8cb2a28f4904389870d228e356c9138d1d0d6a1b14348928d1e0e1c3c25d8e9f1772480c8008d45030a43b439086db1b1a32dc8148e5b1cca326c22e93bd26452ee6386901524821c4c8a38d1d0d8e1a4478384bb251a1c3c74f8cb319961b1435a92271ab6365c72c8bb9011e403418c82ab0e320dc43838e991c3e40046a2818520f6339c3904e1f85561c6425d86911d3e32cc3638c7705de387c66e914ca01b3a7c65992410e261c2c18287211b1a05745eb9001201a363c64f8cb720da1b6c6508ee29cb348d438d5147a02a4904389870b0d821bd43908d1d0e1a47143838d3d21ea36748a38bd6a02b4904389870d062a08ec12090150d821bd46ce87210e1e06149ca8ed31c3d4056386901504921c649208713048231dc18b85c71cb21c3c2588d9d268a1ad43628f8924f6431c8c3900121fe35146108f109f131c349208713202a171c18b824104921c6472c870f1b3a1b149a28ec3233e31dc7c493df1b1a422c30b918721fd3e2638d82cf0e1a3e2480a85c7062e4d5412082490e323964387870b24821c4c9a28d9d0d8a1c8453a871b127e45647618f0b10ce33bc698936b1a8e348c4c389a118ee349c85089c91e0a2d2c11d8bf50e0e467c9838d0715ca2f4c65892451f3a38bc30986172116461c7244f9d9402488c8ac8d3126d6219c6778d4719da24d46ac89951e5e348c498933d13223ee47ce931719f626646a68fa11f3e33547cd93811f321c4c5eb900121ea049409181270166243c8b3807f1df6452c6f84bd38e4238c438d4e598e161c34920871326aa2fd43838ec3233e341c63b8e9f1cb2376c85d93471da643d464b80b32406023c7e68bd31c3e45368a68d8d0d2a158c8064bd39bae49ec19c8e1f0e362f4c85b8ed6a02b3e243868c77062e49046ad9227202a34749468f070d821ad436286910e1e12ec78e82490e313c7674f8cb31996171c38982411cb242ec9018f1d1da63f3c3838cb11c3e363485a8dd717aa0ce46bb8bd3279942d66c6914d19d21c6c17e935b26ba395485a4e1f8e422f2470f4e599d3e1c4c80090ff1cb140569208bbc9cb306143908e5917aa45327c4c64918ee1bfc2e3870d1f1240547f486d91b3a3dbc82d870f17aa3a7c30b8c6f1bb5405680a8f890e1a1c6c63b86ff062a171c92087130d6a1a3c348911f233e44dc6498c6318421c846fb81252001324e38c870b094e493c733908b1fee374c6798473192649bc22a8369188e403a88fc2cf0b8e1c349468f070e1e4e4425d8e9f1966447c5ea8617049209042f48c6d0e321c84730818526ba3f3c894511f8e1e171c88f8721030a4d7412092baa02b3e2438584a70e1a31dc37f85c7202a46a433293130d1e33cc8cf86d92116416a80ac70b0e1a116c2308c07086a10cc97b9217242a1c3c8cf8ec31c5636848638e9f202a32ca8d4c70d062a1c2c253871b0dfe0b3c22d8f1d0e0e365c2308c070b8e490438991a91f263a9c3308443193e10f464e844b0e1e4e7c6f290011d52))) (q (q (ReplayFast.packedGroup 6 0x26528afd15f17aa41aa89dcd47213943969208a009ef7490438950db9d86467c983522f985e409269dcdd704c2435472652959a0e4a5405552f18e1e3a7c6ed50278e423a7c2f086dd204e1c3a9dfcb3f0dfe1bd49df4f73a2da3dca8bfd1e721a9498667b871aa5833c049604d3784ee2b929c7c721271e342266bcd0726aa02ca899ccfb133234c49b59333126a35644ca8fa11c164e04480891712624cf44c88fa31c124c5c98193c914de44cc5348d65213e29047f08d4d1c0633547cc8ae514ea4df466b8d37164649848bf8fb7237a3e1c43392f09e8f3d1c8f54d5b9ab61c3a80acf9b27013cee99992e1133237cc7d089a3132a3bec6ac89011e7531de63b9015251e1c2c69d8707254e35ac9164c779a761c1c63b922f0dea405494790db0d9636047bd90e49f9741247e54d3b8e36436c77590db0d761b1491786f51a7644ea86dcc77245e1bd480a928f21b64a7c8b98ec317ea467c38390ad0b7e3f2438d5173a2e64a7c86d8d070e1631dc91786f51c721c4c80a928f1bd63a54383915101fe43849f28d050b7e43648be860d0e3617cc2f48ce9240215e4936936f062a0c5c11d809d25660bf47be8193235e1a5c9c28d3b1c5637a28d7d1af17364a0c658536fa53e48bc86d8c770dea405494790e126de3a5438391731c7234142df871b24da18342bc920119d243649f28d0722a237ac07f8d6f1fae37445fd908125062ff417c90bb1a3638f48e08c01182e4a748a18f67015d2ff638982ed17fa3ff46a28c171a6602ba60bc01d003640b25fdc71b06320bf45fd8e3c9a0b3a543838fc90e35438674a870722e64a7c86d8d0718ee48bc37a9015251e33348708d051b02178438c85c70c2200d41558c1719d2397c18c92c9178e06cc89e87109d2b45cc63b922f0dea38e438990db202a4a3c385929f21ca316c63f8711199a34146c085c70bc218446748e950e361c641558319059e42cc6a18f7d227e116c5e18d971b713a5663b86f5202a4a3c6c085c71a0a1c6415583190bc218443408e951c7a1c6a8b9cc77245e1bd480a928f253e436c3868ec3233e42b45fa87070b7e3f2438d529f9bae4a7c38d50dba1b6375c900832ea1b7436c3868c77245e1bd480a928f22e61c1c72c87190b7e4364306871b00ea33a49008de11ba24ecc85d8edd1c794ece72c871918ee48bc37a9015251e16fc306857924021c2c86d870d22e61c1c972917d0be63b2c9d98fd727b2409460893850e1e04ac8e08c3498231c2c7158c109cb3436c8b9870725ca1c349d98fd70e1640549479025245e1bd471c82ab04920c646bf8e590e1e384c819901b08c2301c737852f27c24f9663b86f5202a4a3c76593e49cdf30a473785651f921c6a737cc770dea40549478e450b7639ba80dc713217611347fe8d45203540ce63b922f0dea38e43899015251e480c8198fc90e35396686d870d245e1bd471c82ab04920c648b9870725ca01d49d9815302b23ff460b90bb1cb2116a608cc11206d45ce3859015251e4a9c9164f799ef245ca9ecd015251e1c2c86d870d18ee48bc37a92e905a240949168cfd254e38ac6d084850e0e4ecc7eb93d922a24b6c765917d0be64e143878f2318694a768a8870d196244f489291430e1d4b6e86d870727661c6c38687190556082c96d81ad006a3f9c1318bbb1fd94f663859015251e4422613c5bb20921a3461350eb8e2243ac6ee4fed8e0e32c49128feca1b7436c9ec871b19ee40549478c77253a48ba9eccc77245e1bd480a928f21b63604385871b1c721c4c75182cf1af64f64812922d0c2618349958707181633f46d08c4f0be617a47f38de1240a350c7c086d9272230bc6bf869719661c3c66492851f9a4aec91d8e57032640b45e891b908ba44247e480f723f9481663b922f202a4a3c37a870b0e360b3c6bd93d90e0e43647e450db8e164054947871b0b7e3dec9ec8fc90e0d3f9e38d919304be3f9a5e8c449087e1c9294ec6f527bd48be385922f0e36375c167832ea45f4054947922f0e1a4f64383929d0b7e3f2438d529da45e1c34390929d0d6e1b0438190170e262f440c290db240a37da5e8d29d245e1c3439087030e263ff476986c91b1e1b0480b901517a21c446ce93a71f7e1c3c6d9809d060a474418c4bd197a21c8294ed22f0e1a1c8480a928f253a31dc309860d189e4f643838e3919f238bc7fe90bb1ace3b0c8cf8da718661c4418f8e24986748bc3868721202a4a3c94e8c770c26183462793d90e0e38e467c8e2f1ffa42ec6b38ec3233e369c619831f20160bac19b4c338e4248bc3869015251e4a7471c8c770c2638bc7fe90bb27b21c1c3068cf9189e30cc7fa8ff7276a30dc6d784ff08da13ec60f8e11186930ce390922f0e1a4054947929d18ee184c3068c4f27b21c1c71c8cf91c5e3ff485d8d670e3630cc80b8d9d1f7e1c3c04183051baa2eb46724c338e364eb46d08e2b202a4a3c36284c11866116c23091031bba301c62191069acf1c3480a928f1a3a40949168d010d8a359c61b8e2b1b42116c2308711180e4e9c21f87249c5f1c340be81851c5e1c44946870e99f34ef467c522fa45e42e438986ff17b61c849ee9015251e44240a68d6f1da64f6419b870706364baa9eed0b90e2648bc36486ff27ba2f6c3909015251e4ce438890c3221242ec6b192031da611846cb83370886) (ReplayFast.packedGroup 6 0x1c1c74d8eef19de49144338cb12076098c9544d41a4821abc35e87111da61a443478ea31a023d5c66b906d17661c3c9d692ef2206328c7b1535b9ef61a3c7698f571d46340406f90770e2241b45d990c7275a4ba48814cd79ef63d5c751939b0d1e335c06f935b0e2241de96f8cdd20ed4d6e680906d1766431c9d6935b25be41de39086f527bd4d6e974910299af49047518d01206a1c1c87a868f22b6335c388906d1766431c9d6871b22063a5c19c935b20ed3d5e7bd8ea31a024d5443390db206a1c1c63b863d1eae3a7c6ed869b0d9e350406f916d252935068728e73127e321469a8d4126d64e249708999120232246458c771a9a2b949df86f50e422e2c38889c922b2488c7018cef126a335489d93591ab226547d093991c1638249c093171f324c0c9af91ff27453d5e9208f7b0c7a3224347870f21f236246a28d8f1ff9454663b86390d3a1b3a90acea31d4e48548459226a7374904947868f2736422c8a88f570dea1af439092fb26361c3a7abcf7b0d1e1a4466e91c118ee4e6c8458ff7194e4a3c8a88f57233e493c73390931eaa2ecc6c284610e221ac496f91dd19fe1c84387912f1d5a36347708c05189a185a8a8d24117792dbe9208ff8a1131c2c7208ff69dcf3dec92080f9024a3b9c84453678dea31dc38693671fd1448e63b9122a1a73dec5ea928f1fa6434c5b74f819b0e31dc3665287a50e4ef48e052879ef649049438ba522363fec0a788f702a221340aa8181030606146a286f518ee04ac388812d1fae3a7c6ee901f21d6439c23a846d18aa41246c38c7f1f021c1c4c4917522a2427c92e8c6718ca1b4c3498dad233218348038ce905a23a9c9c5525da4823dec872906b1392268c3889223127e33ec8ac8d3126d64e2449a8d59133637cc7059381132a3cbc704931726062404487891721424cdc9e48a6f148211d42368d87209211a487392550dea3f847f9871b14ea3684241847f1f5a4b4c4338dad01ba33bc572861326b24f042f78f2918263cd47c38fb716964e3a969cc7725a61a3492e52879ef62e9488d8141027e1c6c1678d7b250d2e967bd8d450dea04ac3888fd7217604945d28d0702824b4480f847508da361c66c4ba5974a3b4c8e04ba59ef63a7c7eb812b0e22351480f847508da361c7c089891bba495437a818521d6054485d8193174a049409381550302060c63b812d025e39e43839175213e48448cc868d1b3e435c7748718a42331dc8804e7998aa11b437a8e7921de309c63f90d72422493c8bc908499b33dec0c28d4502561c447eb8075027e1c1c7a192a71da64ba47fb90831bba43ac63f92552092309c9278da3193233648c14ba59fae16ec7e990eb0e0e4ba47a14ee998ee3ba486b80b101662e9438d8ae51a6e0b3c1308db51dae00c467a4f818dea31dc9b38f80974b3dec92090e520d6292c38c870f025627244d18711127e488c8ac8d3126d64ca44879333126a35647fc814f11ee240448b8931267a265c7978e09262e33ec6a48df519aa266c6f98e0b27023e6498d87210dea3f847fd92c31a8a342469a8fd721424cdc9e48ed32106470480f90eb08ea11b45d2868d1b4641fc5a5922916464f4a5d2d2411ef64394835904902561c447eb8ff91a8a407c2368ddd0dea3f840c18ffb024e2e9449f8c77244645644e490f71dd244448cc886716fa2d2c8eb8fa51d4e38728bac0ff1bd52f1e07b812d0299420e39086f521054d1e7bd8c97268d462e8c591b7178d462e85d8bc70c961c648c5871a99c33b4c920832f1bae1c2c763833706823fe494791091ffa42ec8db8ce10e0e2f1e63b8d7f178e37ac75186d50f121b42670cec719c231fc2d892a722ea35bc6f58b9520ae4904321864b236e37e438c90bb26fe0d2c7fe50579afe31dc36886cf1d461bd4385872124c233848848d6f1bd62e5482b4ce19ef6391c1a08ed3066d415e7bd90e518ee35fc36886cf24c21c2c37a87211d8e48c44338b8b2446456449f93bf1d4639cc6b78deb20ae33845f180fb066e243c19f834124722b5c82e870f15ca055c47b932e99c331dc6bf86d11d4637ac670870f239a1c6a5e3c07501ee03fc38d8bc7006a1c642df91cd0e1e33866bf8c770da21b3c75186f51ade1c840a98ddf06163384980833f066d2f1e6bf8c77178e1b3c8e686f50e1e38f48e58720978f35fc63b85c70b7e17143c48719015e1b545e38ea31eca32d45f3929aa39b35fc63b86d11a2a39cc75187211ade38f482b9239a4823dec8728efb1a9a35fc63b831f06360cf41a1833f06821c444e48ad722323fe482e8ffd22b237d4487928f15ca1c2c49f90bb1a6233546a791b724463b4c9b589351f36116c23089011ab24e046cb8443122e26547cc90a11e5e1c6c53a93371c1235ec98b92390e0e03fc65a91cd17e64c6436793bf1c1e0cbc9c98f90a47331dc9538e6d21ce48e27e8c9c91ef643948358c77131211d42368fd108e611a46eb893f121e4564698936b24463b7c762914108b61c1c4338c0706ee365c03a8d6f0e364ae41318ae5248646ac2df937b19de4a3c06b8ed91dca3ecc99b8b7d261a4efc68a8ecb0c26484c3874b8b9da64b7a763c7111c7e1c6a7b2d0b3250632c47b28ec7171602ba8b9c52f1b494a7e47c8bd111ed41ae63b8b3e98a73a7c8664f9ba5c226646f98e0b1f36272c797922318a6)) (q (ReplayFast.packedGroup 6 0x428499b92651e3238ac91f9000a41749047bd90e515ca1c6c1678a4b0e323c5485d8bed1ce635344e4893f0e161c449118cfb1332380c66a91591a624dac3488ea327ae4c1c2538c7718b6482c8968b711d3a2f549df86cf1e963d146378c750e1e268c3908f050c1e06146f991fb19d2400470582f901ba035c9c082dd05be290c52c8f331dde351c89d8ced126e35748508995266e4e6499f92649ddf3bbc6778d5710ce2fd49bc53bf97aa1a4462d912d0e32482c78a90bb0e362fb43889159277e1824677886726aa0de463983d89d3b1a4462d912d0e32482c6658ae50e363c5485d8bed0e22456438584a5094231dc74e8cfd254e1c1c86a86f5277e1c847778cef1c6249144338cb126220de40db8da91d5e4f4286acf7b1e9643547a292209d3b43948358a4b1ce635344e4893f0e161c449118cfb1332380c66a871924162dc43488c5b225a2b9438d8f1521762fb48ac8d3126d63a8c9eb9307094e2d2c63b8e9d10ce33bc6a38ced126a35644ca8fa12732382c7049381262e4c0c7998a75277e3d2c7a292ff26194efe8728a4b139239cc49f871122b234c49b58d470e16488c67689351ab226549cc8e09262e28fc52a8cfb13323e8470593811a9a380c66a8b710d223a8c9eb930718ee4efc8ff929724c52fb63258beca4431c84387818524414bce06f8f7a9e2b1c2c78a92f30e423bcc3478ea31ba6329c7ab869322de3a7c9d74f15a5e61c847798f150d221a3c7518cfd254e1c1c9eb8d8d204e333474f86dd19121c3c770906d0962148c34b8ca11b15409e97987210d223a8c779871b204e4f5c6c693bd254e1c1c78a868f18ee4ebc6598f570d2a41b43678ef70c963c3438c90770416335c17e84b91caa34f2813cef325e6409c3908f150d223a8c63b864927ae4ebc9b452f39de63a8c97993af1de63a7c3878b6b1a0e12c49cb92f30d8640d48c08ed31c7e1a3c2df8d250e3235cc7bd91030e36328c7908f62a5e73b4c71f8ef30d1e3d5c6d192f31d3e4e5c38791d91d2e0cda979d2f31ef61a447518ef327ae32cc76991811c7e335c258870f030a32dc9478b6e996f43947398d4d1de6488c49f8cfb133238fc4e48e0319aa3b4c8c090350d223a8c9eb8cb319ae12c44d18df31c164e047cc868f1eae12e465b8ca514c63284260871b26ba2ecc9538a751c5636846d193071e2a2d2c6b5906b1ef643945728707127e488c8ac8c77204a43549ef8c690c2645fc92a84f50c96325c6aa930d189e049438c88f9198236dc4878f6d1a95335e7798f5717663c543488c771d46340466b939b218e4eb438786132206435434f8d39192e406281acea31de64f5c8c08ed31c7e3c543488c77206a4544659925f1766485475384b9244e431c9d691031d2e0cda8a8cf7b206a3b4c71f8ef31e2a1a3c63b8e9f272e1c3c2588b6b22a24bf49cd8da317663dcc81890c7266140d676991810e364d743308e3f1de61a3c75185c70d864ebc62d8e9f272e1c3c258912116d63d8c81a8d07256e1c1c6c880af0b7e381438c92d719fa120c0d691031fbe40f474b86dd17120ce45e093b6a7af467c9eb53af8b6243346ed93d6a3033b4c779868f19e641b48c08cfd0e0e1c6c9ae8c898e3632247798f150d221a3c63b863d21ea3d5c2e385bf0b8a1c647e38c570562098c7b1870f1d3e3f349d78d3a9eaf18f47798f150d2231dc3678f57230a1a6c25d8d5a9c7f38fc38d4ef38e223bcc71f871a9de71c4478a8c770e423bcc76991011d5a41de7bd91c10e423c54348868f1d4641dc8ee939b0e1e12cc25a8697196e36346558ee29de71c449208f7b0d661b0c3908f150d221a3c75185b124c23b4c8e08ef3245e43ec7fe81251b1e443464d8ca1196e3d8c97892f6a45f180c6c6919f245e3402779d2411ef61c847798eed1dc63ff461d86031b1a17bc6c79203233e301c62493e09e2b3c54388935b8dea1c8476992de9e2b439435f868f18ee39cc6a6915924463c54698893f277e1bd4572936b19f61c844cc8ed325be27247018cd526b64e6c8de86070962219c56c870f13464eec69a8df3121e33bc7059333265e358489d9381126a32148a48fb31aba3e648369337132a4dc49b9535ba4823b4c37a872125be3c5435f86af0d7a1a443478ea326b635049dc8b6b25de431c97d53b98d7e3c5476986f50e424b7c9ad8d410bfe2b646eb8a750e363a8c9dc870713922b9463b93bf127e488c8ac86911ce61c3c9dd8cd7098241a479292a919fa315a9adcf7b0dea1c8476986bf0e3638c475193b90e0e43d453a8f1515ca4b7c4e48c77277e24fc91191590d7a1a4473980d701ba4d6c9c884c1096212ec8348f250e1e4eec9838ccb19fa3684715818508c23a6c9548c57035a082c1318fdf24923f34894800d0022495470c8bd102124c92954d0e51a9a33ec4cc8e0319aa268c6f98e0b27023e64698936b121e4ccc49a8d59132a3cbc704931726063ccc38c8a4b24163b1443392fe9e2b3b4c929871a9a833dec92090e50d7a39cc6a689c90e22488c49f8cfb1332380c66a91591a624dac75193b91da61a443478c7715ca4efc37a87211a82130425884bb20d2409478a870f13464eec9838ccb0e3613ec89681851be6243c9ae90392002382c9999381126a3e646ac89951e5e382498b9303255244ec850935f266e4d649b99148a553) (ReplayFast.packedGroup 6 0x4c467518bbf09f64c4263dc6ff26d53dee2db869526d5483e75185c517d5411e6a28d0ca6170b3c38d4b858e1a360c8b690cf170a4c2c6cb8f15208d44ce32486f322454e3e2e286f526d541ae835938ea1cb43948995241a482483a710ce211ef53eae9208faa97cb43945f24b7da1ca2df2830d24120c136566ca8f7aa21f443c7bd4b85970a3dea714d2411c5133c66788f7aa2b749048ad4f6b9ed63dea727d2411c9d45967bd924122c947768ee8f7a9ffb49047fe505da0ba3dea675d0e519d535468728d50a25744ac7bd4f219e423dea5bbd0e516ed473e92091ce9c37386c7bd53c1a1ca4f028aed24122b94c36835930ca66f439499b4d0ba1ca342a700d0e51c014a069408f7a977b49045de5329a4824ca26c9cd931ef5480e9018f7a9c77490471d521da482487291fd23f1ef549469288f7a9a8b35147bd4ff9a4823fe288cd241223136b69208dac9ff749047fd4fa5a0d63e927dbd0e51f6d3d769208f5c9eb33d647bd4e479c8e3dea70bce171ef53c3e9208dac9e7706247bd4dfb82fa3dea905c1271ef52eee0918f7aa51303747bd4c8381ae3dea867c0df1ef536360bc8f7aa043060c7bd511b83163dea6cdc1851ef534369208ffc9ef349047fc4d8f9b1e3dea5f7c1251ef540a677e8cb09fff1c3478a8d1c9e931c3478a8fc2a05735fc6134f5f9ebe116a716ce2d08b53d6e34b9120a0bf1a6c6134d83a482360c82f4c2998521c8282fd05f0e15358e34b936aa0bf417c6b1871b1ef63d6c390902b1e921a5c9b5812517d93d267bd92411e2a1c3c0bc8ebd1e92044c7ff502ba4823dec8158ffd1ed64482815c1251ef53d6e9208f7b02fa446282fd2411ef6417c390817d2231417e9208f7b20be05f488c505fa0be1e1438c803d0c021e242e38ce91eb640aa7a4c70f1e2a3af47a4870d021e04fc04b8dd8a05749047bd871919d204941588ffd19e240ac6a28f6b1eb21c3c81491230d023c548e082f70e1a0b141658bef1ef234327adcf7b24821ae47ad8d9aa0bf490482f928f1779417e6b1905f24c2183282fd2411ef61e242dd905f192e1ae4092911b1ffa35ac8108610a0bf49047bd905f0e4205f488c505fa4823dec2df87190b761e24092911b19e23ff43878f6b22463c5493092e50e1a184482f90211b1a11548674c299852320a6b1d2411ac61bd49444eb99d721c32738c719007239c40d68bba98ef31dc36a536b98ee1b3a66acc770dad2fae63b86cc984f31dc368512198ee1b4a740d0bb1d0144fe89f870c9a1f343c2314cc7807a331a60ccc190e15315e62b871a9dfb098c77e5097a12e44829c3d2a7270d397672e8c2697c32f845f54f9fa1ca3e7c66a4e03a1ca380c66a4df5a1ca37d466a4d319a624daa80ad0e520293e368728f8ca6a343949a8533fa1ca4cfa5ffcf151bd5305e8168c1717fd4ba616892e9066e05bc6ee4ef5a54e3bd278acf7b24823c5485d920b1bf61c840be8ffc9bf7490478a90bb1ffa3dec37a920b0d223a8c6a281791ed637ec6c68f59277a4702905d20b0e221c2c3478ea31e764ebc74f8f0f0e1e148c63d8ae51cea182c7024f3b9ef64394835871b059e272449f8e730e224564698936b1e2a1c2c253920b1e42243c79d8e0b27021a3c1058f7d054a455c85d919d17da1a4475193d7260e488c5a592c10e424c3416f8ddf1c4629347d18d1515ca31ec89691f49a2b3dec8b680df1a293e8e92090e51ef62724388922322b234c49b59333126a35644ca8901122e24c499e89911f46382498b8d4d19f626647018cd51f321c3c4d18eb3030a42845729001266e037406b93c924c628d451981c717bd388e8358f7b21ca482c3858f150e360b3c253820b1efa0a9485d919d0d1e1a445f692c10e42377c16f8b4b261a2724739893f0e22488c8ac8d3126d63c844879333126a35644ca91571202245c498933d13223e8c70493171a9a33ec4cc8e0319aa3cec70593811f323a8c9eb93071c46345406f80dd01ae2b9463d912d23ea1c3c4d1932f030a4284433933726aa0de404f8d0108ba38640858bde9a2b41ac7bd924124161c2c78a871b059e129c1058f7d054a42ec8ce868f0d222fb496087211bbe2d2c9868f21121e3a8c38893d7260e488c4e4893f1ce634545728c7b225a47d4758870ea3eb43948ac91f522423f6a63dd06b1ef64394905870b1e2a1c6c16784a704163df415290bb233a1c846ef8e3116964c34790890f0d223a8c38893d7260e488c8ac89c9127e39cc62d8e9f1a4a1c3c63d90710962219c38391631c863544921826321e14b063888c7725813456905870b1e2a1c6c16784a704163df415290bb233a2fb4751871127ae1a443478c7704c209e419c83451d2e1c8437a8d1521321c3c74f8f8aa4171c642df8f1521761c6c5f682cf0e221c2c25386910d1e31dc905916d04c2083c979827906720be41a2872125831bd468a92c10d9d482e7bd871b1e2a42ec5f686911d461c2c38893d7260e456425284a7094224fc3478c771ce62b949058f391966333474f8f0f1a4a1c3c4d08d450a46148463d90711df61c8478288670e0e47ec7608cef109a213c92184e104c606dc9e586cf013a4be2760d0e51ef649046a689c90e22488c67d89991c0633548ac8d3126d63b047cd93811f3224d46ac89951e5e382498b93031e66240452587191a46)))) (q (q (ReplayFast.packedGroup 6 0xa7c6dd80af196a2fdc5e28b89058e40b45e58efd1961343668691df0e161c8437a8f5b0b6216ec86e870f0d2e148c87e8da523da110421d85ef0be6180c2fd90c127c1437638d85bf0e32171487385bb0b62171c3858e9f219a434c86e8cc51b621c1c0d680351b7602bc5e28e5320513d6e390871b0dea3d6c6c68e371ff24a3c67b86129eb71c2c39086f50e1e1a5c6b185231eb6325c751913121fa3f5c27e9049261d38de39085e90e1636347fc928f18fe1c1c6c6870b0e421bd471b8ba921763ff271bc7210dea494c71b4f1784be3c5a9c7d0cf271e36b28efd1df0e3534364e58d0d27ab4f547518eb90e161c8479186970dea4dac32587190e36082c64b86491dee360c98592611b562fb485982fd227e38847be8db725862eec9058ccb198e3d7c8d38fc71cbe36e47fc905d0e0e48ec5d581c11906184c7228c511b0243bc1b590050e4617cc7f890252412303c05f905527053c8e751870b0e421c3c74f8d8d02563c8c75e8e371ff2341c383928f254e01ec05180a1012e4c2c93091611bb23a1438d913f2656332c5e1927f17c236e47558ef5185a45da9eac7210dea3d6c385870f19e242ec5d48bea9fe31c641058fc70e0e4a9c8778eab185a3fc2686c7211a1a16fc38c85b10dea4f54899870f1d3e43346ed84d3185e458638d930b23ba35ec81251338e161c8438d913322463bdc5d4930b22c14f563908d0d0b7e1c642e2870b0e3642cc2e386f527aa35bc7918fd70e1e1a5c89991231dee325c985820b1b563df46639019221602ba9eac70b0e42343438d8d830b7e1c642dd85c70dea341c03a8707254e4f5438786972266448c77b8bed192e4c2c1058f7d1d564b0c87e8d7b1b2638b482e852d0a5e4094628836506d641ba9eaca75127e33ec2dd85b127aa34c46c1890f266624d46ac899b0b8a219c2df87190e3642cc7858cef1a8e245c498933d132e3e847c6898927324cfc9818ee51f664cdc9e48a6f1f5a1c847f08d091d3e3634866905d1efe2b947c78d511f6e336c5358f971f762ba453a871b227e45149a08b4b1e623e147d24d0d8e163a8c686870f24c24182686c70b0d661b0c75187210dea343474f8d8d1e4638dc8668d070e0e360c82e8e1324c233c48ee9203204a31441b2836b219534362e285bf0e32171c686870700ea00d40578ea30e3200d438d90b3035a44fc5e28dba9a1b1c846148d450a5e360c7fc90cf251e1c2c95386b30d8616c439086f524c248fc6288de91a1a3dc485d920306d64e12614c5bb0b621c8438786970dea30a46d286030bf639b2929cea317d532f67398bea9e8f1c4439086f521da31747a34be5a6064f245378fad17ca38025e6c337179a0cba89fcdab227d3bd677a870698471c4479c91eb1966308c7fa515fa54e457a98ad333262a32f2823d0bb208d3dae9858f6b24a61c6a7b5c70b1ed646f49aa8f4926164f8c388871b1af648b48d3935b241d3dae2e291bd27c61c449858f6b211e37ec39086f519ba4b0c8f3508f9ed6192c77b93e30e22360c7fe8f79217602a4385908f0e363f1c3834f6ba7c61c449858f6b0dea4b7c3904f6b8b8a4f8c3888d8326d63dac81d87071ffa42ec847870aa0774f8c388930b1c6e1c3c34b92df0e414f8e7a493e30e32192c81d930b0e163374918870725ca3d74385930b27c61c648de8cdd24621c1c92b83791fe62f3c22d90bb2162340c23f8d451fea3ce45f891cf21053fce9f1871906f21c2c7f9845b08fe42c27aecf5d0e16479438393e30e320de42e48beb0dea1c8498591c1066e309c81d8b7b1dba01d46f54edd86361c6407f80f724063b7465a8d0320c6473c6748cd11a8a1c3c7ec8da325b21a7c2a48f38a0774f8c38c8f150c9640ec7fd92a1177d4f8e9f18ec526163ffc38380ff20e93ffe8f2870a9d8b3b14383870b23cb47949538ff2a7c71c3478a93e29d8b3b143858fff2616129c3249097255a46f42e286ff0e364eac76c90af236a184c30686850afa33cc67e919320720ac473850398e1640e42e2936b18de38b496983671966178c8f452ad8e16129c9568e7519e53b167628bcf1ffe1c3497680f7237a1c2c985871b041635ec8dc8cfd1fea381479c8ccb1c1e3bdc14f8cb507a642cc9418e17244a377c69f87209c1f0bf47be8e0f1bbe2ea47bd8720a3734c2c7ff870d0e36082c0d68ec525da03e407b870b205a46e485d83d31c593b167ff870d25da03e407b870b26163fcc38d8cfd035a082c81691b921763b147168d97237e0a7c65a8c01066d46fe8df82fca5db4c2c97691050e163ffc93b938700ea1c3284bcdd7065d3ffe78a935526161c2c7ff8bbf212e3ab49c884bb0e1e46f42e28ff30e3633f403a90b3035a082c6bd8ccd2316492498892bb09fa42c46cd8dbd0e421bd45f54d3f8e1e148c6838d3f1d0e30aa882cd7b0e354896912910519613336985871b1af646f4666932723253fce8de930b1fe635ec38d51938e36464c7f3831d19d248aa9c7d2c31ff13d762e286ff17d5418e6868d451c9e473c80f870f1d0e1cdc83150b1a17634346a28e41261617148588f5d2542470480f52a18b8a3d2438d8bed17d61bd439091cf0e1e02947434f5d9ed61c6c5f68c26a16342ec6868d451c824a3c7a4930b24c24704858870724ae407c7ae8dfb1ed64a849c787209c171c442348527203d) (q (ReplayFast.packedGroup 6 0x377487c846d1b46333c38d92a719e63a9c6e38f2d23aa38cc0f781f120460532953d2a7275a1c1c5b592e499c3477c38593bd065e375c7fd928f22120cdc18d8ce1179a3d7c23093330e1e4d3c67e92a70e0e1c6c131912b1d424a2c07f81b923fa1c629a7d1df0e1e329c9a7912b04c61c6a9a7d34f1a254cce8ef870b1ed64ef496f89c9127e3b1c9118cfb1a924564698890f266624d46ac899b1c0611841978dd723822f345a58ffb2512320c9478f3b20ba2b944338efb191a110c480933b0e3629d448b933f04c6301c4989243247e48b47fb8cf31c0a2ecc99e90e71d4e2fac4cb8c270dea3e8434f84e7261a3e3463f8ddb13423e6498189891fa23ccc8508a4d266e2f9279dd1df17763cec7fe4c078e163dac2308f5f180e417470991df277a35ec76392df1ff64a3c8e091091d0e30346d0937b254e272449f922319f635248ac8d31121e4ccc49a88671bce0cbc131924319de351c48b8d5d1336380c498933d132e3e847c68f991df64cec99f93031e664d647948f35132629d42218c8d16964a246418ae51b2e148c29084df270a26846618fb91aae3ecc7da93371f6e29048e38c7b261a1e2475393ec9b2f1c2c953870719fa1184222844323be4ef46bd8ffb251e3b1c8848e871ebe365c19782631c7a0c6c67091c11bce4b7c5a592891ada407c6ee8ccf275a2dac6b78deb1fa203dc38c8cb51bbe06b414f8fc1037e3fb263dc52309ba31ec9864ffb8e163dac8ef8ffb1c7645747bc87110e1e35149de871b177a4a9c38380751d0e43d46f391c1065e407c6ee826309064eb48d58b6b1d012ef67b58ffb23be3de45de870b1c761c448ae870f14ea1c6c7e993bd1342272449f922319f63bec4878d4f126a35644cd8df31f1a219c8ac933b267e32348b28461194e33cc22191991b123a9c5d986f51696309c986869f09b213944278efb22b2477c88d8d45241641745728f6b10ce38f49748349272e3ce456b8f371cba26247004fd3a3be38ec388870b0b6216ec7e9870718324a9c63f915f247a2f548e45199a3be457438784431ef2351471d871117d64dac8e0869f09b246648a98ddca0bb477c82e90cf22da1c6c16782611eee0d2419951dfa3be3a5c71e871a991b32346438faea3bf477c3858d0d24461c446c187210e361bd4493892908fa11c46c391dd0d2e358c2e385bf27aa498485491730bde31447ac8e46a1531c649118711094a116c230836b08861c1c854829f1f8d45ce3858d0d0e421bd434b9173124e24a423e84711b0e358c2dd847b1df24e1482390fca2e71c842f99172a3bb1c3c9eace9f0e16343491187110e364f5498585c70b6216fc8668d7b23ba1c647f8829f054a4862686cd0d21a61c8437a8e6718ba315462d86950bd243b46a2936b1ff24e3c9478d6b0c25399e68690d30e421bd47338ecd0e1e358c93091e69d9b34348698ecd1cce1c8437a8e9f196641248f38d090d1a2faa8f3c7210dea1c2c9c793bd23ce42ec5d44d099a1a434c766870b1cce34243888da3139224fc67d8d4922b234c47b588671a6a33bc6a39315227624dc6ae899b1c0624c499e89971f423e347cc8e9f1966412463f870700ea1c8437a8d63197a494c4d1939922ea3b9c850933f22d2455c487933726064d649e48a411e663ca45378f351f0e3edc66d8a6b1aca438c7fd8ff924163514810871b203e40bc99582cf24ae422467e93ad1f9648ec7528d7915ca184c9b28fd6a1c729bc38891591a623dac4338d3519de44ec39086f521a632f449f870b1ac6268c850933719b629ac6b28c7f0e0e01d4929917522d241248678c8325122b9430993651faf1c448ac8d311ed6219c69a8cef22761c8437a90d3197a24fc3858d631346428499b92531ade1c842f985ef0e221c2c6d18fd721c6382c8cc8e1b21762eec7fb871b14ea36846098b4b20d534267b5870b0e2231fc38380750e421bd48ac8d31139224fc6848cd1190a18f434989011ac632f49298cd50e1e268c8ba926117fe35bc892900325ca3a7c69a8cb51bd24a1c9de890f196633f47fc905d122e332438d919321422d2c19b90411f9a32c499b8fa51802439460b82390e31399e3858d0d1d9a434c39086f50e224a3c5ea8e67249e49449948e211b26358c3878e9f19662e9438392a721de3d0c72e8ca71ba63fdc8098c9908d2394427d83651a2d2e963858d0d0e421bd48698e2124a64a3c7fd8ff91ac61c3c5d280751add3b367668d0d0e22316462f870b22be1c1c39090d30dea364c8cd90eb08da11d492b8f809d9b343438891591a62316462f912d1bde3dac4338cef1a8e1c2c8af870700ea1c8476690d31fc21bd44e4893f19f61c6c53a8db122f639348f58f471b4238ac4c48c251a8a148c29489991f4e1c3c4d18df3178e44ec98a8f8d22ea417484f89371aba42847fc8e1b15ca184c4ca933719064a245f78bbb0bde3cbc4878b7d1c964a7c99f8cb919d64c0c9e48a41229629bc7d68b4b20d536c638d8dd7059e0cba869c70b0e22171c2e285b10b7e439c38c90d318fe36c438d8707035a00d40578ff51bae34948668efd198a082c6dd8dcd059e3b5c5e28f3e9feb1c447fa90d38e161c8494790d31fa63a7c383870f0a4630a27fac5c50b7e1c6438890e70b62171c3858c7f1b623fd438d870719fa4e1c1058fc7035a00d47ef80f701fe) (ReplayFast.packedGroup 5 0xc7c7a74f0f9e1e3c549284f0f9e1e42ec9aa90cf1a0e2e14383916d21ea02aa5c2cf151ed13cee79d8b84a75f3cec9d793bc9e2b3c549de51dfa3be4aa286dd0db27793fa679d8fe89a9b35347cf53679e764d9a5bed1df16f9443e79d910ea4eb49d49de4d53a3be354a9e0d1df27814e569ca93bca4a33cec7f452179e76485a850d1df2141432679d90c89f873cec7e14f699e763da2744ce892779376e6ed93bca7234e449de4d219a424ef2720c4b12779405e79d90169d873b0c9de519fa33e4ef29aad3552779314e8ef89909a07477c4ca4d83a3be26625f7cbef1b061c425f7cbef0e36340c6298d9d0e1e3a7c6cd91b70e413fae9de8f3b233e3faa8dbcf3b17da4d9a629cf152779347679d93bd1e2a1bfc6ce8d1d0c921c3c8cf8c5317d5367679d8d9c9a9b35348efcf3b130d4ef63868f3b9e764ef48ef91b70e21477e8ef831f26160cda9ded0bb17da1c6a79dc70b1e76477c9de90bb1c82494425084a5094e393c8e78ffd19064a24388870f134235145a5926b199201ec74392d91bde36bc92a93971e7244b434f924d1f561144930890f21ce1a7c9328e7308821c448ac8f6b10ce33bc9838d311df61c2c91189c9127e4174572936b0dea30e49868d0b149a2dda96cd1df25b231e2935c70b23be4ef485d8e4f0e223ff46a291cf0e1e4944935926122123a1c7d58f0b0dea358c9e185b10b76308a785d1df20ba49845a590bb0e1639049448c83094e49449868f0b0e364e241678e3d18e24d2c920526b8e16477c9de90bb239e1c3c72092891906129c928869f0d2e4e268ef8ffd1a8a473c3878e4f0e360b3c9c4926b1d8647049845389a3be3dac72789c9239e268449f870b0e22488c67d91591a621c3c77d9389126a35644cd8df31f1a2404433871b059e379c9218cef1a4624c499e89971e5e4cfc5a58f051f4a4c3463f8d491bea3e6479d898921424cdc790916b1ed6490c53a871b0e0e01d48ef91cf0e1e3bec727871122b226844e4905d15ca219c9be8e0117be243c0188f2d22aa2e3c0a6516b859e477c7fe8ad706920cda790d1df1c9e1c448ac8d3113923ff438c8f2122d64672785d1df1ed642ec727871122b234c43859223239e1c3c4e48e412512320c253893f1e76219c2df85bb21ce3c2c9668d9519de1c6c4c482cf1e431c6c82e8ae50e322934790890f16ed348e691909d0e1d455665891df22aa41745728f6b26062f7c525808b26394c0e9818f3320ba2b948ef91551e5632c2932cc270f1231da795cbdf1e5649929dec70b277a3fec94791df25be3b1c8e0832f066e375c18d910919c22fbc90e91190e1e35141a38e87203e))) (q (q (ReplayFast.packedGroup 4 0x3fac6ce870f1d3e32cc37a93af0d2a44827f4cf151d863fa278bc71b1e2e3f32720c7211e2a1bd432585bf17d53f0e78a8fc30e1e390480b4fc397de243c3858fc31a3a405c92890db1d3e3fac86691591a6234d44338cef1a8e348c6ce89a3244624fc6cd8f0f15ca2e1438d905f21762f5c67891b717da320c94489c92142309c99b8d7f1696348498693c116fa042447c505f9d3e3fac866870b24a2376c82f8ccb17de243c90b90db1a0e3f0c68e8d9d134645646988d3510ce33bc6a393151a4624dc6ae8d031e5e24fc9118931267a314c7dc935119f6360c6f98d4d202a3e646cd8f0f15ca2e1438390f51e9e2ebc5d88083248a4e540578d531afe49a47d88c270dea4cdc3218d8716964c349b9906ca0bf18f482f4f4f8e363a7c9288ddb199634747f590cd1b3a3d3c6e98e7b19e5374e3858fc31b3a268c8ac8d311a6a219c6778d471a4624fc850933717de38b480b921724a2436c74f8feb219a4c5449b8d5d1a063cbc9118931267a314c7dc935119f6360c6f98d4d202a3e646cd8f0f15ca2d2c73d8ff71ba638446679367184e48dc9868d7f26fa49d273dcb4b0e16456449f89c9170a1c1c38d8e9f1bb6332c86d92231e1e2b9467e908b218e39ec7188cb09cf71c6c1678a7517de098c73d8c572656477c9864f4f859e) (ReplayFast.packedGroup 3 0x2fae38584a717d54d9e9b38fe90e414d9e78a8f690e0e00d438d81ad0dea4d9c7758dbf039a4c2c76153679e2a1bd49b391231e013b0e78a870b1ed21c1c9288ec3233e1c6c77b86491b0e3bac7be8ca70b8e422c86390ac9fd33c547f4870b1f863da438380350e3606b480b939124a2341c5f78dfb063e4a047fe8e7d174242ec716930b0416370c729920b04c63c5c77592d51b6e33f45c64f179e2a4c2c80b8bef08c23c5c26c92649e2f3c547b48707202e49448cf870f1d3e3c5c866902b1d112fae78a901724a2467c5f786490dfe11845f58c77219a136478050179e2a405a7e1c7111fd33fa47e187211e2a)) (q (ReplayFast.packedGroup 2 0x332c6bf826327294d1e3858f691e2a4d1c88785bf184d3da638c870b1f863c5438d8f690e0e06b401a8beb0416405c79d9366a02f3c547e1930b202e4e447b4870724a2341c38d8bef219230fc620870f1b1a456c6789289190642ec5dd8d8f1a1e3fdc77b8dbf013a33f417e8dd91fbe40b45d58b6d24f9) (ReplayFast.packedGroup 1 0x38d8f691f864d1c7148e40a68f4d1c7b48fc31e2a1c3c6c68e9f1ca64c2c32592510b7e39046ed8c271b86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1200000200001000110002100000000120120000000000001100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1200000200001000110002100000000120120000000000001100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1200000200001000110002100000000120120000000000001100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 113, 116, 125, 128, 164, 169, 184, 188, 204, 225, 249, 252] 0x1200000200001000110002100000000120120000000000001100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 82 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
