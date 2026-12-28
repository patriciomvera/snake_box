import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x15222414809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021f43a86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc56891) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c45682d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10d1a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc4782f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x104147) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10c145) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0x108a0f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc357f2fc)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2a84d) (leaf 0x120810))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16625449883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45683d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b44682d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0xe21b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x202384688a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8d6a236)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1722a453889) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee1a433847) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x1422744c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f62f45d89b)) (.fork (leaf 0xba1542681d) (leaf 0x121892))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc31833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0xf61b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043e861) (leaf 0x11762726c))) (.fork (.fork (leaf 0x101153) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5382f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10f18d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbdd742e6)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2844f89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744d895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c436869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f80e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a839)) (.fork (leaf 0xc21742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239464869)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc56831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0x124818))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba15426845)) (.fork (leaf 0x1622b44682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x116a2b)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x12622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x109147) (leaf 0x73066)) (.fork (leaf 0x1c22844f821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a62cc49883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc29833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d452825) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d232463889)) (.fork (leaf 0x104169) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23746d89d)) (.fork (leaf 0x2022043f879) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e22c457831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e6394718a3)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbcd722e2)) (leaf 0x1722dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10815f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4581300)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16625c49883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c457891) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722644a889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee35c63897)) (.fork (leaf 0x108175) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744a815) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0x10416f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc2d7e23c)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1742a81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043c861) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x5602c)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f85d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b45288d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43584d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c428831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12222408809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc658523e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021f43a83d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1161a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220430841) (leaf 0x13783e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x107147) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a626c49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b232463889)) (.fork (leaf 0x102169) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba16c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbc5712e0)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x10115f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c234467851)) (.fork (leaf 0x10a16f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc3d802fe)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d855) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3b47586b)) (.fork (leaf 0x13625c49883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x102175) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x102145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1101f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xde19c31827) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10116f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e891) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e88c)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3182b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043e841) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1622b448831) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c45788f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x4f01e)) (.fork (leaf 0x1822844f899) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac71863)) (.fork (leaf 0x11518d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11d80a)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10c15f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d88d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x1c62cc51883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11f88e)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239454869)) (.fork (leaf 0x13625449883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023846c8a1)) (.fork (leaf 0x19626c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb8569236)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x10e1dd)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc758e3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde1a433827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10c147) (leaf 0x79072)) (.fork (leaf 0x1c22844e899) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5989b)) (.fork (leaf 0xc21742681d) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbd5732e4)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10915f) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439835) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xfa1742d84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a625c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822c457831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722844c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x107145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba56d236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ec35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18e31461883)) (.fork (leaf 0xee1bc33827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c64851)) (.fork (leaf 0x10716f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc357f23c)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfa1742681d) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10a163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e2744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x101147) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbf57723a)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c45688d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6985b)) (.fork (leaf 0x104a07) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1322240c809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96c5988256852718a4149841115b10846570892f042224ca1b4cad906aa106411282c306550d6e1a9835987120e14112435595b2106403c80d286a70c2c14a4335871e0e34112432786be0d9411443259f1a3e72144c2891b950c8e1448dc886430a246e342fd8512371217dc2891b85092e1258ce285f3092c67042f78496337a17ac24b19b90bce1258cda849f093c66a42f1849e334a177c24f19a10bb61278cce85d7093c666426184c232da174c26119690b9e1308cb285bb098465842db84c232ba168c00b194d0b2e13f8c4e859309fc62642c184fe312a15dc27f18910ae61318c2c84ef09dc60e42b784ee306a13cc279181d0a0e13c8c0c84bf2ffc141825f17e10ad61418bec85672b5c38f42af95a6175a156cad30ba90aae56a82dc85532b44164414d95a2053202dcad500b50a4e317862905250a964418ae2852b10241fb429395b2010c06942918efa1c2c3a8428f845e18844848616851b042c56d42899b7e00046e0428780f201ca140c9d713b2089a13dcadd0ea22d9c3a74267984a309c132c62b15bd098665582311959093e6648ccb02d305a4572424d99722cac65d424b99ae08d466c40f1992e32546348b2518d5038663f80e11901002e0058c9118fe3204122800b04fa09fc64880f1187e313c630800b04fe098c64880f1192631dc63c8c6918d631746268287187909166298b2318a903c66408c7f186a2c6461b400b851203c413f8c5104fa310c13d8c3304ee308c126824b049e0984132824500163e6c7cc8bb28017002c5e04245848a2f3a132c26517b109861308be6849f093c5fb424b8496301a126c267182903c613f827d04c609dc13c8c6518ce314c62a8c4f187e310461a8c37185e307460780f104be09345f78bf117d62f7c0a58bdc81e32ffc5fc8bfb01e20a02144c27f04fa098c63d8c7d18d231ac1428c61189e3104143cc2d184a2c4c613428598d631a46298b1f18a90a0e1418bdb045a2f72141c24d17bd0a0635d8ada84ff31141198c4684fb098c13d8c3084c709f413f826304be09346008c0317f62fbc5f88beb17be05245ee427f84f2304213ec277183d09ee13d827904ce304a13dc277184109e66048003181509de60b822f1831099e12582631809092e127824b17e9093e130824f17c90986132826117ad099613282671f323e5c5d8426780162efa132c2451799098e125825f17e5092e127824b17c5093e130824f17a9098613082631f2e3e545d7426380162ef2130c2451795097e125824d17c1092e127824b17a5093e127825f1f2a3e4c5d6425f80162eea127c245179109361258bd1049a093c7c88f8f1751093e0058bb6849b09145e2424b849609347c98f91175509360058bb884972f1c122cad51785002e5688bb4801300245b2800a848700245b1800a848300245b0800a847f00245af800a846f00245ac800a800f00245a1800a800b00145818006846b001458080068467001457f80068007001457e80068003000457d80028463000457c8002845f000457b8002845b000457a800284572b5c5698aee84532b545688aec844f2b4c56b8aea844b2b4456a8ae884472ab4005422194a6002a10fca5100150876527800a8437272400542199142001a10bc89f000d085644e80068427226c00342119132001a107c897000d083644a80068417224c00342099122001a103c88f000d081643b8002840721d400141fd90e6000a0fdc871000507e6437800283ef1cdc00341f58e6a001a0f9c733000d07b6398800683d71cbc00341e98e5a001a0f0c72b000d077e3948006838b1c9c00341bf8e4a001a0ddc6f9000506ae37b800283531bcc00141a38ca6001a0d0c64f000d067e3268006833b192c003419b8c8e001a0ccc645000d065e3218006832b184c001417f8c22000a0bec60d000505ee305800282f3181c00141778c0a001a0bac603000d05ce300800682e317fc003416f8bfa001a0b6c5fb000d05ae2fc800682b717dc00341578bea001a0aac5f3000d054e2e38002829f1704001414b8b7e000a0a4c5bd0005051600385bb0009050e00385b9000904f600385b7000904ee00385b5000904e600385b3000904de00385b1000904ae00185af0001049e00185ad0001049600185ab0001048600185a90001047e00185a70001040600185a5000103fe004859f001503ee0048595001503e60048593001503de2c6800881eb161c00440f38b060022074c5810011038e2b1800881bb158400440ab89f60022054c4f50011029e2238008814b10fc00440a385f60012050c2f90009027e17b8004813b0bd4002409b85e2001204cc2ef0009025e1768004812b0bac002409385d20012044c2b900010216159800081070aac004408182fa001203ec17b000901ee0bc800480ef05dc002407182ea0012036c173000901ae09e800080d304e4000406781560012032c0a70009018e051800480c30284002405f813e0012027c09d0009012604d8004807f0264002402f80e20002016c06b000900ae0308004805300bc0004027805a0002012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1be001806e835f06bc56e41b5836a2b720dbc1b715b9180611886fc8563001c15845ff93ee2b8a2fec9f915c517ee3a88adc8bf31d2c56e45f793f62b8a2fac243159517ce53c8ae68bbf002456745dd8f8e2b7a2ebc9f115c517565398ae68213042456d4107820e2b6a294c52915cd17363648ada8b9308bc30b45c78d9a2b6a2dcc6c315b5121e3658ada89031b1456d42e78d8e2b6a160c0090b2109e6240848715e109161738245193e328464b8c9501e20b041228c9f01e2325464b8ca10db232046428c6f04f2314c3348c5485832b6408d8c7f190a31bc13c8c5301763152122c5b90582320463f8245058231fc2e485b90b8e09e46388c570576160c13382b70506166415a8be916122faa2e4c2c118fe16e456c8c6b18de171c13c424598d231bc12282788b8f314c05a8c5489233a042488e82893320f424c41b183622b722e2c315063608922e1c0bf017a08922e0cad9106e18a41d145bf95b60a7c02881068b7b345c3c28d18821b043456d45998b322ff2160c2c1191114062808f608b7714047af45b98582322a133c2671851160e2c18c388b6f0c2c1878a49144516d656f86270b672b7c3fe87ca86cf38bc1b38e308b6335a44008d6a8b5f3a044b28e8281370cac04d832c8b5b1e4c0f7822b0b57001411445a99b4a21846d145a79aee35e46b48d6b1aba2d046aa45a587ea2c741ff45a395b2034c58d80d08b432174410459f8ce220822cec16708f5166e1998b07065d11de51a8564873b0fec5a483f485a32924164c4e714450ae64b0895d15e50a1647f890304ff0e74573427d89be061425d42638c7e1b0a130c3cd12ca2b82127c47715c9093611685c884972b7c3e78b850f950386572847b08e6026444682aa81bf2b7c54280c18e121f1a005c24d0b36092c1278277198e098416482b90016098c13e827f194e32546548c53050a037c62a8c53192e32546128c27018219e456c40df985a31040708c5518a6325c64a8c35186e037c35b8ada81c3313c61e8c4d18c631dc0708c8c85730ae462e82d101e231ca164c2d101e20b2463b8c8f001632a22cdcce519dd09366818d010b3633c41268cf28b3709dc66182f105f20ba66728cec84ef0ba42cd82c1191e09dc1648c788b3732941608c8918fe32046518c97164e3252160c27718ea31cc142827984be316213bc25f0572317a12fc2c10b36167413b82790b32097a2cec2671855166e2c18c3a8b332fe42f88bfa8b2f36c40038db28b2b37ac0028dec8b2737e41878dfa885b164c56d8ebb085a3af22c9cebb13823af22c7c58f15c63ccc51e8f348b1f2b7479984cd1e6914065718f5d0a023d6a2c6cf7d04863dfa165cf8500123e1a164c2b918c60b2c2c1827d187d0ae6164858d04ce0ae22c6c5831879099e6128adf184e099c0438ad88b1737744468dde8b132b7c54285878e221f1a2c1cc35012230da2c0cc95192e1bb4374822a8ae338a471e8e3f1c5e38c47118b511c3515ae1158233045115a62e88752840f2b8c106820713e104a609482288acf23ac2ad456594562e6451245638c461f422b0c7cd15bd156e478822a8aaf28d45144553882215022a4cae3042e083c4fa45458cb2173c2e4454395c622044fd820d042e237a2a0c8a9115e0fda29fcf11090a3c4a29ec773038a05dc115453b95c627dc5c989f88a6f24b457045338f8a2b7a0e2c76f038a1dca296c37f06ea08a228bc8650e3a1dba28acd691ad6203c56f42b38ede1dcc0b481c50565144e2808ae28a1f14b4573450b90ba1b0a283c9cf13a2089a282c74d15b9140e0df81e90ee1140654c8ade89ff2b6c363819909fb1b4c11544fb86de00f406a44f9906e20d441d8ad915ba010406a44f780822b7227ac16504a1139e45388ad044d136e0598ada897f12fc2618af089a72b844998b931269066656d86c703321b0a268c3270659131e4978ae0897327cc57144b392e225d411544af88fa2cbc23b44a382be09bc12944a1935226d457942759ad209d46b5449b8c3e1ab224cc7bb104512561f9882888e320f42384493907a208a248c96d12d208aa238c65b10ba0fba237cd1d1a65043e0878ada88db24dc570446992b22ddc4ab44678e0e1bf211fcf45047e3d1a231c707044d044656d829f0221117e0888ada82172b6c58b810a88bb0fe45a983f4812302443208ada8893394c73444479d9208dc7654445949228b221fcf67087d110e225852688832d5429742e389e20b8a205c40b1ee110fe2058f6e887b195c30b44299112255a20bca29174e289a20ac77f0f062bca207c8e716da2392205cf6b04823db21f6c3ed15b50f9e56d85ef07cd0fce3de87bb044d0f9648c83e487e32adc56743ef904a2e4441543ed8d862de436243e795b6217432d86c2832b065411343e5922e089a1f0c1a103d608aa1eec74b15b90f6e54e8aa115e50f6644588dc84d735a41358d6a87972af4414438987122b821e3c85d10490f16120856a877f14ac5734305860a0bfc1124087810e18bc570437386220dca1d5c16708e50e8e3588ad8873f112c1cec5590a4d0e164af83848737265c4c98af2873310441fb839787220e4c1124389842224cc1c2c96304550dee35a8ad886e70c2411243718ab2023c128402f95ce149c017825086df044c08a822886db2a6c544852e86d723f4480822684b7) (ReplayFast.packedGroup 6 0x1cb656e809b03aa06ca395c8810bad1ca609a813315e118ce31986d10d9d1c9e0c382248e4b21f4442862a8e3f237447082090a791c6e39e87430971115e4ed8ae708ae2b9238cc1810c111c565248a22842717f410984b88e271c3c318445188a2112c5718701950a1752132c26515b11bf651a8a2c8df70c2c05c86e48df30a6c1508af08def0b0c15e46f5806a02e40c1860486ab20ec41b8ad9016e0d52379c20103fe0892378c861104105860b086088ddf115422982248dd706bc59981b083ab07540ec8228895f12bc57246e795ce2a0c4e685d48dcb00dc0c686048dc719ac2e446cd93a6275411346cb93a61b26445862a8d8f20d4414467b8cea208206dcad901b62c4406a45839e2a160a32bceed1e010bf676e8eb105f919567438e9a8ca7397473b46519cba39c2327ce351c9519367058e1e8b2f382c71245938b2e164a325cd6f1b05176e6b78d888b5b13ec6ac45a99a8a35622cacd451abd0cd619a8d3285b70b6c687458f99ee343a2c5c2db1a110bee67b8d0885db0adc2d48e36856f0adc2ca8e20856f162c15b82ed05f637522c5c58b1c190ade2c782b70cae366a2c7c58d0caa36122c6c57f0ca635c22bfc4fb0ca2356a27dc4fb0c9e351a27dc3350c9a34d219ac2f30c96347a179c2db05e6342a143c22f00260cd414342db85d60b6c67c4305803a006c56c80b309f500c6007800d045a014c1828030886326f4218456b86fe23bc47c83750ad515f63c581e70b59152e42e866d104110f648c861d045e1ebc31d843c89e327142ed443995922aaa153cac7134d0176153805c886f10e421b42e588720b92277c4f109dd0b3e27882ce89db15fc27643838afe0e0a170c57f05c114062be854a82a315f40a8425f84be19ea141c25f190a0a0c2c78c9c85d7097c175858d190d08fe11f85008cbb19742804665847e1992362c65d0cc91b0e7878f228d773c3479146b79e1e3c8235acf0d1e411ace7728efa8d633b9477c46af9d4e0c8a356ce7f1d291aae73e8e948d5339fc74946a59cfa3a4a351ce531cd51a8672a8e688d3f38ac720469b9c5a390234cce2d1c851a5e17b8e168513363c14446959b220a22348cd671af51a3e6b38d7c8d1734ec6a8400b801634aa342c00b1a5119ee64282ea84bf19ec12f8c5a8cf7315c63842cb9eea0b2a17ccf7305950bc67ba8f7885d33dcc7bc4245848a344a15ac2451a21002e122800b1a2909de15a8cfa848b19ec17482f905e2091413b8cc48cf70ad467f466f856a33f2165cf770595102e7b4840a8a033d6428046659eae14022ddcf550b75197e7a985ba847f3cc411f465d9e5e08fa2cccf2d0b31196679585988b073ca42c144479e4e160a191ceb906450c8675b8320885b3ad4223842d1d85111e2238ed08b5338742cac58b1c110bde6ed82f685eb376417a42ef9bae0bba2c9cdd305d9162e17d85930b2a37442c58de08b2b16546f745938b2637f2144cda105110b766cf82dc8577367415d45979b320ada17dc65705f6165c6cb85a91b4d165e2cb8db48caf360432acd6d0ca7355c328cd430c9f34c4326cd1b0c97341c179c2db19e90bae64d828285b7163c32582f305d632f464c82da8c973394673458f9906163662b8c6c84cf2fac133432597d2099a165c325059616347c142cb85963e2a192c3250b1e16347c0458f85963e2211fc23f1e86163c79d423f847e3d322ccc5991e82163c79c4599847e3d2a2c1c5831e7e163c79b4583847e3d22191c323085a3b1a191c4471da90c86190842d1d890c862238ed285fb0bf42168ec085fb111c76742f785ee0bf42c58de885fb16546fb42f78b26381217ac2f505ee162c6f342f78b2a37d217ac5931c050bbe17782f50b16379217ac5951be50bbe2c98e0085db0bb4177858b1bc50bbe2ca8df085db164c6ff428985120bb42d48dae85db165c6de42dd86460b742d48dac85bb165c6dd42bb86420aec2d48daa8577165c6dc42b785fa0adc2d48da8856f165c6db42b5856a0bdc1228cc105dd0ad66728cea85070a0c17a82ed05ba32fa141cce519d1099e15d858304ce0adc14182b50b31192638a8ade8ba7174c0218ad888a31144572464793aa1c243d686008c8b3ab42098eaa8a8b139c11385eb0a8904fe118818b02c204fa321c85d0b3d15a656e87810ad101ce11780af011e01ca26dc22d0a89119e118846687e326c44de89bb09b60ff202ac05100aa29243b7400980120fc224dcad90cc2126a2c8c22f08790a461488adc873f0e7c573452f8f16079c64b8c950dbe1b642d6812d15b10a3e33987a7051d137626e8009084a15dc2c8437b95b21abc5b8837a8a572b7c3e78b730f99043e573852f16ae14aa085c10b021d02b611980ac8c8314bc57345278a4e2b9a298c53115cd11ce2398ae48c731f2c56f46318f922b7a317c00710d918b63a98adc877b0ef4570462b800221e230dc9f515c518661208aae8b0b001445142438486161206bc0d715b1185e3568ad88c2b1aac56c461384661952308c93515c1183e4988ae0857b000415e460d92662b82305c23713951826118813e87830f0457043c387862b82303c22f00e503460688ad881b7036c56c40d381a62b6206ac0d515b1036606c8ad88c0b08b4018460388ea2b9223ec47d15c911ee23d8ae488f311e457241b983722b720d9c1b315b9))) (q (q (ReplayFast.packedGroup 6 0x13424c9c077049d19de0ef87748967199c33b84b31325267612c8b1704a9266e20c8736932b0b1c43f83bc93272b6401e841901b1263e3d488351045262e4fe85848b13162456f467b90ae19ea259c6670ce212cc56c498990ae1b1a0a3cadf028e262241dcad9106a20ec56e803b01a926262ee8a8515c5261e41a883b036516263d48588930b05640c38608851b0b0c1124049851a012408349838c922b8a4c0c57906a506560a981fd032925fe70d8e3b1c0e1932418c559106217ca4bec04109920caa030c0d300c203520f7cd171a32079c0f7822889fb1b4427e406d836201b40d9497b8bde0b9a4bcc11702322bc24bbcadd15c61c4451e85f892eb2b743888a350bf125ce42e872e8e0f1c1c571497181e20bac45c8c7e92df0d643ec48d586522d2c19843c78ce20f1a469c2350455225e2bd882890e702cc56c8669105502d64158669016a2b623e2c7c504551f3e57088970c1d1abe3338abf10450c961928f0b0d8624b43e7458b8cb620aa19ac8d31a0a2b644398c6b0b1611bc46183348cdf0c943e7465d864a1972322c6450d5d0bf646a864505f9160e1928582888f0c94223442d8c8a10b22c9c8d30cdd16363f4859285df1fa4177426791a6099c2c68d8885eb1fa417a46978fd21a5a15ac8d3056909de469827685b7099c46982da848b234c12242b791a61fa413382b68b5b234c13385ac8aff234c133857e85db099c46987e905da392a4b6c26711a6162a4b4c26711a616346c1496591a6099c19a42f391a6099c17942eb91a6099c17540f191a6099c07844fb91a6099c27d8d5e8d17002c34546c5864a1b1211fc325047d199619286648b330c942cc4659864a1962359c8d50d651ac646a86b08643191419043238c8a3aa4191495b91aa3b824acc8d51dc515de3308663044d0a8e2ae84d508560a8c2bb82c092a319843318280929f0594304490d906e24324a5c16704b125062d38d3f1a9124fe5178a3315e524de56d813b0bc613fa2b4cadd0ad217443c0893690132034404822a927b2b7c3ce87fd0495243642e882c81af036458280d69217242c486822692772b7431689379706141249ace2f0ad638c2499c365007a0cc2043c08715bd24c6183830d0449202e56f8627101614ca497cabd0e291b6664b86d9192924b678f8efd1e09249656e85cf108a17e2491cf1111763c4a484c26711a60bcc2de846e920b0d841b18af0915722ac47bc9b1132123d6205865f087e2332478c57b104123a61ff87b906261ce246dc57b157a2b9a46cc48f15c9232e41a8ade8d0b21fc25c400b91a61a1446c8d0511ae232c00548d9856a002a46bc1dd19e1235676b84571db1234e65c8ae30c9232ea192ca491e79099e46982670ba60c92469cadd064a011413348cd9ef60b2a465c2770489231e26b84ba918716f467948bf89ae11ca45ec209042a255a45dca07140a08aa45ccc970236325245ac1790296089a16cc5ed05b122be02988a085b30af444182d91147292446e48a1806a181244fc15b02e6120244ec7050bf1226e0a581490b7122665718adf0e1e18c40fb861a854b2b841528629098d225e5b8846c912b221c5b7871291272b6c11585e509fd224652485ef0e3d223e26c84ba8e272b7c3fd8712910f2b7c3fd870f0ac1152657185e50bd608ac11387090a91221652485ef11b907ae2ee81eb0c71220e16b82bc8837106c4d18ae090fb00e4302487982ea05c430a477195b618fc1f646dd83be1dc236dc6dd0db62bca43bc6210bb901d604580748337066c0d0848080132a8400448758efa08aa0cec09104a1065e0ce819709010a0e56f87fd0c4e097e56f8631170218e2078c25f01e20a0a439c3250086099a438ce0f1c451e6668b87991a3121be7888a071e25077668b81dd1a3121b6572824f168e11ea435c9630c6a2552434cef11e09219e68b87931a3121566a08d48909b298c52f8a228967045456d41a39d0212cc741419f8346067c3064009948a0022421c31906260892056c08d015921064708b9511c520fe38282269067345c3c58d189063157c57248279ad220246b5481b86de035237fc6ff0c011fde3fc87f68e4717bc56d44f189e21c8a40bc621044d204e043862901a504b664b8c95025a04c411448118c02089a3fbc7ff15e51fce73287f19cf23a3a03ac0750c0d14f609d813702d614f23f5c42715b51fa66e682c71b9d1f9e02b86f48fc71f7c1c289548fc3222447347df96ee18dc3b247d9881a0fda3ebc5f902de17ea3eacef50fa73c2478e426184c208a23e7c6c50cb2102c32f82e9087e0be23e6c16b02ea12023e5c7fd04551f260b484728f8b1ff430947b987f62d341fb47b79a9235723cbc78d172a179c52488e28f1b179c52488e08eef18842e441bf837e14aa3a9cadb13761d4a3b2c385045622244ac475395b618fc2f785b88c3b18742e441ed897207b42fb47518b8e2dd4173474f842e17da3a6cadb0da218d42e6474b8da60f823a4c22b042e083c2eb47478bba067c2b0474191ee23cc579473f95c6131456e8711147a17f239dc83510551ce605b80b904490b1e15282c715c1156e2ad8809101a1ce22adc805101a203c404855b15e51ce647a822a80cb019403180d88e6f1314020832a8e6b095459682568e6702dc05c86ee8e63093411345df948a177a397c8351059) (ReplayFast.packedGroup 6 0x2aaa15dc7e905750a263f4868f1ac60a246bb86971b161a7c16e84490d961a9471386451c7a1ad47288abb0cdd16363f4858c964b1fa416e46958fd21a52591c7e905110ade3f482b685db1fa4176481b95b201b440d4499957a12623bdc3870812150238bc0bf00a218120f4c7170c0207a43bd4b1f8a6a14e40eb4b1b936e1c7a121c53904852c6656c803b01b5191e38e8646962f084c0fb822a8fab059c23f46a19c1e38a42b886991ca21a8473286a51cf2191474786b5152a1f543374b158bde1dba589c9d114e521566bb85a70b622152588c9d108ed2c3e4e488d904512c364048ade8f37345c3cd8d18961322244af8468960f209c56f4b058bde21740e24b039c5e23e47184b019aea34fc2d44aff9dce3bc24d4c8d9135124b63eb892d0bf51d4e3a9886515b52bf63ce885713122dfc39d486b8bce23e446f476590d61d9257dc5e70f021dca312c62515c1081e5718385045622ec44082070b092be655f87a912e526a64e489a895ef18ec2dc46258c4a0e22500cae112be280245fc8bf15c9264e572815f13251ebe417885110511eb63d687af044d2bd629e879695db2bb45724aef949a125c5154aed89ca0eaa575c4cd15c628d456e4ae9957a28523f4cd950532364a122c7e9048a2b5c6864245848a349256bcd171a322cdc6824ad5870e1f62370c6df0dc208aa569cabd14292b464e68ae2812f222c2f582268127024c04b83c28147028c04e83c28f570b4c15e44438f521eac5738559070e15e42214acf95ba20d44ba4acd911a0b5c46e43ab95ca15641d54acb83122252564cad9083201042d14287815e0a1a30fc7ab15bd076e335866d044d075e0ed81d715e1172630f85c8958f2bcc3ff8a8f0c712b16009800f15ca1bbc2ac8165049d2aee7328f1d156f39e47848e8f152a2762558ccf30b1e2b746908d2303ba2abe68282fa955b104c306495b8602256a555c1eb0455056e56e85d102b51df656e877d0e1a17ea51ec0450499280644087ce82b7056c49d49f389ce27ca4adc40907fd242e4858a50923b247425c477195b626ec3b8469190b2208230cca8d0c311a3e348868f1ad235ac6b08b411aa925664598a24913b2b7c542874687df0fbc412857b15cd212e54b8ade8e7b19ac33682808e5702ec41146b395c61e0c3bf873d0efa0e6c1158a010e551ac64508add045a1814113804311390c8e19186b285df0c8c35842bb85760bba15ac2b51a491fa61228d268d672564359442d92b23bda17bc42d1d0e3a8217ac2f50fd20bdc70c484985ea3852365c2f51c2510b6216895a86433a9419042998d962b7c425829915b11b2e56e884915bd07e60fc86ca82ef2b7c5718add0e2228f43a385fb0ac205dc0f987489503141c5404a79802a29e2528c12714a127e609289f8815b008405649ad95b2045405780d8921b196c486498591fe26b241dc837107525de2628976926f05044c2458b90ba162a457c139126d225605888ae90a7225456f46d58cb6214c36a82e69533245c36546e38f4e188437146e586221b922cecae50ab21672143c00d050d151e2898546862b0c5454c4a6980a229a21c6c4530719234e477852d11f2234a4f6cf111e2614fc4f640099372002223acae5012a028423a4a578af6144c52b850e85530b1c154458f8b26163a552cadb011a043254fc8b31162089a54dc7a90ba910ee15e822480bb017421d4a99889a220a54acea306412a462f7876e9517015c3024a878996090a540c2270e3a1e7c5394a7b95b200dc06c4a798dde220a53bc5d3065529d656e85cf12e929ce38486008b23187c2c846ff8e2e1bfa4d6ca890f471e8c4d649f795be27dc2ee49fb93f62b8a538c5cb049919a62138400817702ec3348ad88c8b19143584a6f8c0a174c1ee4a6b9c0e383a534c0b103062282533c37906fa2bc2532c2f312ca11bc0ee8d0487a70f4c2d78ae094c726645704a619d16297e4ad8e9f0859297652d882093ff27fc78948758f0221d252dc7b30f62089a496c1f504550f4e74083d31d050476010801f192e3254096811d15b21b6456d48cd9dce3bc478586c30d8a102c466843f0cbe24b432c4a5990b22b6a52aca910be9294e4128b8d10450df6717837d1c612946283887f0c550de671883791c5d19567178b511c610bf632a82fc949f215c4144a4b8bde2382523c9b10fc129164cc899094872b740dc8b0b036d28564108b7b10511ba608d86e915b1282e3d0863d0c39035e06b8ad893f71c4451a84b893f30dac3bb49f7971214ca4facd5d1ae525c656c8c6b12e11f564ac87d4809301240ea426b84ea09ac57840ad86de02b2489c473013211ea487c90f1226089a1c6c38d05ff0b0c17f888284f300dc19540cb822e046413c836e818f031c065809b06dd27ce2f689f18b9e09324f6c48b15e127ae6b488091ad5279e1978b45065902be05780b10449276e7478f1d1d463c2419089d992b23bd24ebc16510d91896312822a93ab2b9426c847293a7021c0a349cb95ca136423d49c9891a2b924e3c6750ce6089a084c107163604224e2c675134d270e41a85dc8c932b8c32485d69383021c06c49bf82d218224dac7b5135b2a8c53e49a193422b8a4d5c83715bd099641b86290c2d021e0438264935322ec0018228934f20d441149a38f522a2453e49a18c362e0c2fb44d18606)) (q (ReplayFast.packedGroup 6 0x18a454b883714020bb45db8b7702ae05d44208a2110450b6631e85c881872b7c5718629018a2a5c41b85dd0e1226fc0618ae7095612a410081ff17722d8451083f507ee26f420d8ae5094a12ac5a3836b045a0b641124b47892e2f1c2ee8adf09562d1a5b0c837179526fe254839f15c926ae0618ae3092e12ac2548adf0c522a5c41b8b61178e177419f89ab168e106c1fc49ab906e2b8c54b86290956125c4cc8b46818b031457248f792da23da457c5ed15011ec632d8667178103160628ae715c61ec41ca8adf02ff05fc33187a50a0e2cec27381728f63187c254839e818b031457241ab8bda0932062c4ab15c62b7c57380c50c521ec41c3839505da2a5c24b8a4d106e2f6c195841b155a2f34263838510fe1c3c59d85330bda06aa3d8c61f09520e7a3a5c7b10f66139c52d850702e51b2620d899907f10dee43f89cf0d9105ce43f86c8818b125c25284ab095a12a44478ae4818702ec45780c3157a26ac41140c381862b6c05f80b3018a22bc05d8ae3094a125c25584ad149a2b9c1c38395072e1d2c56f8629152e20dc1bd8a010bba2ddc4c1817302ae1dd40ff89be8e97129424b84ab095a12a44478ae4818722bc05d8bdd018a22bc5718497095612b45738387072a2b7c54b8a01106e2b7c54b862901762f1c2ee874b13061c44061837a818b22bc05d8adf043203125f0c2730451086655e8b2a818b22bc5718adf152e18a405d84a5095612a459588371582283c50e858b178e177456d80b31642106c5e183e10766220429b82190bed030e06280c297bb2af42d048f788de230c532489391f623da0d8c13b1125030e06181b08f17280431246778f161e4c11541ab83e619da0becadb02fa06ac58a48af915e1ea456f4b7590fe2a623a6cadb10ba1d32457c4a9094a2b9c457839515ca187c13f48af97ba18a456f45e389fa22bc2f18b750b8d29c62f08a71044d05f656d89bb0bde16e40be8bb589ce2ed25efcd691ae52f7605d8ae3092e12ac1768adf17ba106c1958bdb8f4a1e9c2738a3d17b62cea5eec4ab092e02ec41b861f0952185c022832b07ae0e7c5724bdb911629425c4c15702e61dca36ec2330455140e281853303e61b721bdc37b008a2e225dac5ef137606644484b89976a0e8a023c33f07f100ce01980468c2b055c30a41b7930606da5c3c5ef0a2d234e44682bc8703234c1c047fb91de08aa3fbc7fd0ff61fdc476822a947b17b451e4b7389ce224232fc65f087d2d6654b8ae2968f0bb430b8bbb008a10241954aff96e62d62350cb8717121a82192cb89085a2bfc1924a6596e62d1c5324289970e2e2414448cd971223325eccb8906490cd65a38b73066924265b98b47121119be5c4866e8c9f2e1c3274267968e2dcc13346a3970e1a8a224cb8708910b6e5a382da8b5b2d1c5b985ac8aff2d1c5b9857e92db2d1c4b64969968e2dcc4b44965968e2dcc4b242f3968e0bca078cb4701e111be5b9846e89f72dcc5a384fa8d172dcc345400b96e6002c69d8d5288172e24205443f971210fa5ebcb871c9d2f565b98d3897a72dcc69b4bd1970e39425e7cabd0f761ef42738a2c96c30ccc20d82ed16c20cba47bc8a911ed2f363148837176e05b430b4bb7906e17045db837a97972b043338822979326ec2f588dc978f092c571487990f20e14115820f0c212f161c28468808f011c3024bc395ce14c459e852897832b6c21383f4977f07ac1c44bbd8a261772108c21116ed2c861fb8b2107fd2eee10883e09773187c41147cb8ff61f2a5dbc045176b106c1954bb3807202fc0184bb180721c5a5d7c809175b260c2994bab937622125d4c5c307e923de4cc8ac10cce23da416cac10cce20b23a6cadb0cb626ec3a6889285db104439b42b796e62e1c5a382b70c9e2e3417648f59712199447a4ba7961e08cc45d4007800e2bc230dc9830c362e8c3244ba58bde066438f4b9f95d60ca25c9c5ef14921dca2edc5db05752e460b4876e971f2b9c5428a9a963701f403b81b882b3066458d414182b205043044b8d8caa386a5c4cae51ec6157c7b24b879c8a2e1c72289031c8d2e1e570838b1c8d2e0e6b185a6970305a42af886c8fd702ec32d87eb08b90f863e085c10c2e05b41f04b798af6208a41fc5cf107d2dde2ee83e10c71183657088fb133218325b9cd2d0c3e34ba4a0cd551ac225025b8c11f0bda2d2a5a0cae10b4a0ffc56c841316812dbe7828e8b0b652db62088b4c881f0e741fb87b9137a0c3c2074b6b8b862b6a5b4c9d91e112d9e1cd846c84f3106413c472783121c9a5b2c64d16c7192c2c640458ba6011456e4b61808a185a5afc65105f92d665a385bd15ba07bc08e8a6496a735a41378d6a96a309cc69f8d6b1a9227d25a7c42701660fe25a6c42701660ff2487cb4715b6320445c82f28c57089c487862a9697139c4204b49872a0fd24b8cb4715b631fc36c82f285d72d1c1758970968f314c05d8c54968b352c6ae8b0096871b2c7134b418c5214da59fc40d01660fea59dc7a50f4e089a175c2eb01e21b646404b3994562e6c5144b378c4614ca599c18b031a0e5a210c421080e0fe20c3c189030e0e5a596c02d16312cae41b882296531ea44114b279c5e14b47184abb9c7a15c47178e311606383c47789eb15570aec6b98d868fd338bc4698e308b67297c778434b86960d1419742dd8b66) (ReplayFast.packedGroup 6 0x30ae1c38c2a985b30b45a24c4d9d16312e7368e748b0f2b6c42e8586984705240e245e395b604ec2f14295870e0a5243dc99f15e5184643d861085772a5c500426784ce0aea132c26515b12f8e3ce8c228fcb39e45f147bb8fca1f7412545918c76164228acd691ad614543dd44ab8d6a12aa624c46f0b29311e2d48c4596f611ba621c9691a7d31061c3895a987f17a43b747f39c7a27645e887f3152930f6560864295632ac45e94c3b912e2df45bc4c398b2e2fba5ebce3b17ad30de27c882898670dbc6194c358cb61c1a619c08701ad30c669f8adf0c9e0adc7178e31160623bc4f54c2f8ce62a7a604ce0f181130b66108d72985710241fe4b1590ca2c525f6c0a906512d465758a288b7711bc0028b5103dd048e64b8123192914be237852f1a31079e68b8d191066079c49a4447992e32545f6812c887f08fc223840b0b760bc421f82ca8b6716cc5ec4c298f3a1a42613c8370aee2de2348c1db0d21076608a81d900dd30962c689eb10ce25a2611c837105511765738abd08b92b1e5638ade984316c46aa452f99e614bc56e4be1800a1b82137cd691ad609bc5f04c1f98d22b646798add15b631fc36c8a64983b0a7c0834c1b990229924bfcd551ae62c044bf89ea983335546798add1ae62c04413858114c9192e2c6864b182f35a46b589eb04e609bc2d54c159ad235ac139826f064d2fae5158beb1745304e5608c1191522e8a2cfc8590b3d303e2168f08981b139c5d14bf596f615fa57fcc6919e62fd4237800515fd302e41989348ff738bc7188b030ff525fe433846e818b031430b465597ae19544bf4c099c462fba09acc97026a3252603cc0501662962602c0bb10412c5638e8b148a5f11bc532852f1a2d300e7478e61152a39d41918c0194c20c925ffcd8b16492c3e7888b0f1e25296e42b8a5b14292ff6020846697f7141c5154bf99a422f4a19bc33706552e8e5138ba314452fde2838a2a95a32bac5688a2a97eb31a456c8cf315ba11bc53288330b012fce2be8d1897e30c3c2334bef9c722f5a5f6c2350dc10cde19b832897d70c3c575846697d30bec2374ae98d960aec35047b58f6a2ba25f3c5db0d412f963568be39d1e191454a87d293b738f43528bd10c8a399435a8e7913b52f6e2378d4a979f2d543504a9190ba2a425e6c46f0b512f2e2238bc78b7610fa5b2cb650c9d2e4632687e90c9d09565c882549783297c7078e8b1c462ef673a8bb79c722f5c7304bb5906e2ca25bdcd171a3207bc119867693b7276c3374b6190ae28525aacd8705752c2e2378d4b1ab90cce1998b0b06611f4e35a89d909571f4c337449781822b64255849705da2b7257bcf11174e3c4a24bc0c115b22b7c24b8ae28f1b23e43c647378b6a08aa24bc4970956104439b832b0ba62b3a523c8ef148d1b9602880b10dc92a6e0ed82270bd609320dbc6390c620a640db4a8f94d20e5a53bc037006129be43088209423129432849f3906a2b7a479c1db0e0d20fe11386e38c761b8a383c85d0b422e2c41247058462161e56d8bb50bde26ec57b4437886e13ca252c64d0c9d119e208832a8213042456d445d95ce2a2454d417f87f2117455640c181822b7441e817f0c3e2b7c3148ae3065f2b7c54b858682ff12a4197846715ce198c56f862901822b7441e84a502fe0e5447e836b0a522cec3828bbc82ff0cbc0608add107a05fc57144959ad209cc6b5417f95be18a454b871102fe1772233cae3065e29340608add157a2544330883d0cc628d437e88a7107e139c24a84670e0e1d5c13d47bd8f6a293a24ccabd0f52208a197c0c115ba0cbc41e8abd10461ef424c8a4d09ce23dc14086fd15c520fe5268a1f14222f3a3c0ce2f0e8238c23b2c227045a15122e8cadd146a1df21d0c9bb0ec90cbe0608add107a125c56f80c115ba12ac197841b14ee25d4571432f81822b7424b84a515be18a43c0861f178e224c57384ab095a12a45268b3d03fe2ee42c5873b14422ad45078ab915b60a441f98385065e0e841ca838707220e5c5df85c300a61f0c53743a195be18a42988b210a260e84556883f0bb90cbe56f8add05220fcc1c28629178e2b9c2e88395070e2efc54787c307ba09ec2e9875b082a0cbc47988408ba32b7c31485311642144c1d08aad0bba1c142e8490b91de237a47bc10113e520fe48088fd0c5220fc30b85a5067e166a3c0c78115c91eee4028af28f03030456f84ab092e12a41cf8ae7094a15641b683950c822d543c08ae28f672cec595478195ba18a451a877d0ad225d41c28aad14ed174648089f306d50b663d982d88a0b2b7c54b871113ed0fce56e87810ba214121d0c3a107662f0a1d1c61f104507e668288f6818b05b41d140c3884610141fc40c181822b8c4e68b61018a198c5bd88ff03f226ac06140c581822af45db80c483f31eec1f981f9121513fe442820909fd2ede06087a915bd2d860608ae3139a293450888a7179e2d845bd857701852d860608a4d15c627345088bcf157a031656f88371045030e56f862901bd030657180c3018a198c3308b7b0a0e2d844d5884b15be18a40604b6181862dec33080c515c6139c56f8b478c5226fe54b80c08fbf131c43f85768f8b2c243ef83850f8926ae331857706d605ca2e4c41b13320fda0abc71d1625030e0628ae715c6125c2558a4d01860e1c1ca8adf1356)))) (q (q (ReplayFast.packedGroup 6 0x2fbc58d8e2f1c6216a41ba8c448c4b221c601863909ce1fe41bd82270d2a0b741c28889110224e44cf8ac70fee262a1bfce6d1c4e1a6422486a50c8a3d4470785711c462dc473c8e8f152a27644418e6117de38bc718837f15ee3bf4350453d90ae0b640ab8be309ce0dec2bb40318bce14f43b7871d1695009656e80f500620994572802515b21894012877115b118962ac884b1402072a1ebcc091cc109961808c41081229c2018cac1051d00966798277048a002c63482eb0b1e2b942728d0505f621e46a7868f06022b64703828f0b5e3c9407a8add084e193c74b8c411cae2af47a8826508a6118422a8efd1dce3c442e1839d177639b41cb8d7f007200c420583d7149a215c16c87c500490f5e474846f15be20cc43388ce84cb2af41808a4d04fe09941eb83450665099656c84271882212c500830109ca2eec56f8629106e131c601887f0aee09942e0816d0c4a2efc40e8c231675233e54b878a86973bf45e74025949a08b4012850716a20d2a3e2c4e7119e3132327cac1051d079e7038cf315ba193c0f38c308e97389c71e86a30d4a29ba19fc0b3151e0fda147ca9f149a2b74020828f139a2faa147ccf318da31ac175858f15ba2a7c0208e070b5e293407a8277048a002c6398e1b06860cfc56e8c6d18d633cc5268a9f008231cc1a180f515ca16bc080874b0c7a2b7c3718c8115b622e453282eb0b1e243c43c8d4b04ee09146a7828f082239b474b8777017618842d88a971c363d447038f2500162e8c1878bf10ef60fe406184cb1cae3bf407b8ee70e2631d44de8e6d0b6233cc13b82450016044c08d81150f8a2c3c5818d7f051131d606a84f9051616d46bf89ed0ff60a2219fcd5515be34fc3718d4d15b63204487868f117221e45328d4b12822d142d48d5d0d2e2c943658e270d32389c0598f51082201047038a4d1e4a2e8c609830f17e21dec74b83f912fa0ccc06184cb1cae39b407b8efd04d63b9c22486a51afe176c3228b631576383c19f4c73953e104456e8301068a0cca394cc970e523252636cadd153e2b7c0208a4d068619843d38b2b15bd300e56f87a5137d072e56d89bb149a0f9c3a68091160a073c0e5825096372fbc5eb8b030c9a27ac5b14aa786420c8a3b8cadb0bde21943b84a9f95b2293456f8629106e2e8c45388ad16761ecc4df857694df388c5b88bef1cf2300a254ca5f064903d625480f4931b3b9c32b404d809a01ba1d9cad907660eec29a897901ad254673d8e8e887f3c6421f49378f52254410c45df8d221af428b419d90c20672257cbb1044a10161008b0087e32b6c05d8706866f1e745b04203954e177a07acadf15ba31b456c8041149a15ec49b8ae318da2b6445c80b315ba2b9456f82031c3635fc2088b570ade33cc63582eb0b1e010470385af149a3c9407a857b04ee09140058ba318262fac18788a7115a3a5c2028457139a25f419983f10a0e2cec7368efd1ea23b9c37186211902243c53288791a96353c6b185a70d1e1a5c5ff86cb1c4e1a6469f859515761a8c3528645131a34fc77e8e6d152e386c6bf857b0b621c4c6b98b551c1e388c19b864d16c62b7456c88b919e631ac2ac804101ea15ec42b8897186e0a6408d87c510ce21ac2bf888d1a0a12bc0e48b1b019526366168d5516aa09ac2d48e0f16c60cfa49bcadb0dc62b8c1a1cba317d622b4283433f9c46193419bcee717ae2f4c73c8e8f152a276478488cd0d86297c3628e8b05e239d41658e630cbe193c32c8e3116063c741bf8af6840710440208a4d0af60c0419f833706662bac49b8343144e2b8c10189d111e62b6c0598c57131a22cc54f8b3b051e02445374c7192c6255a637c5c302ca2672636cadf149a31b45714b01853e0dc22ddcd5512fe16ec5804c6d8c5220dc2bd8ba3115a229c59d8c67937e309a632c667116622c43d94405880a0ff4052833287ab04f409b862485b3198416c433f86020cfc1ea833297e72fcc68b4c6396de3c62626c71d0edd310e78889a91e2519de68b86771a312f5621688cc97a3109c1cb839c9777104c53886c8808f011c1994a71867e0cca441cf5117b2313477847bf8722220a3a1cae10f7e2eea359c74302de1aca34ac663020229c2143c013002a0a1a17ac69505e92c8e59182f48d2f1a5434b440b96461a5a178c40b05e10ba620582e88d472f443514bd397a2399a5b8cbd11cc90ad615a8bd4848b09145ea4b259b1a2c9243ccd2317a51ec643c8ae087c31efc1f0425f81761ec20dbc25f036d2be630f882282e723f40b948f7823e23da3f5c6670fd52bbe0808b7094f319c457c4a51824229424fcc10113f11e7e0088a78815b007c05641578f3e055a53bc0b114ed186e30d8ae2926f2bac577444f889e24da36ac6d515b5016e2f8805a829b260c0a642ab911a0aaa2d9ce61152a39d44ec8e8b0b651636621858c963b0e1c59f4a6f94de041a574cbc9107d23a66aa8941168a362c6c38b2515d10d3605b80b9163a1ce44218397057a0d344744be1992e32545f0812c98c30e1c20687b894b302cc52c882a837f077c0df4c5f8532208a5d8c30d176126fe4df8ade98bb07fc100893098b718f43bb4c4d989a297a62cc183030208924b4c9690b19315e180841116da2d5c5a74bb183062ec262ac2b9133e24e2629c251009e0962628c8570f3a2082627cd730bb5) (q (ReplayFast.packedGroup 6 0x143c07b809485cb2fbc32788ef1c6106de70d8e23064a1d2c52f8e2f1c623a2c4778e750c9e3982018ccf3033a31ac175858f01ea0a3c5608025082239b462b8e1b01662b740208287157a3d4474b8e070b5e29345728f2504ee09140058adf1a7e2a5c3ce85b11a9a00c40ee84e317622fe46a482e508ae2d6c23084550dde3bf47738f11067e0e5c18783fb0a1e28a44de8095099a2c2472b8d7f05122c0c3e58073010e07240e181b685cb00941478ac118ae2b7407a804108220a1c0ce8ae50062138c5978559053e2af40878bb104fe0e5c0c08609034e0c3c1bd8e0719e609dc1228d3f1a9a31ac175858f03ba2fe46a48d630b4e35fc5ff86cb0462002c347869715be16c43ce8e1b01663a5c2d78f2510ae25fc5aa8d730b2a11bc48789bb0c7e17bc0ed86cf10560aee08d84f8834f02cc208804117fa0fe426581a701aa03944bc80e304b9025629c83b280632b7c3ce8a97004a0a3c5608c5701ea10440598a4d15ca2b7442b803108aa13ac187830d12620dec57a8397045e01cc1fd8a81010e26f42f6871308761f8a018ce0719e609dc122800b1a7e3534347819d18d60bac2c78d0505f621e46a48d630b4e1a5c56f885701ea0a3c560802518ae386c45c8abd1d2e16bc5268ae51e4a2b742ac827f021e0e1c72b8d7f17fe1b2c018830f15ea02542378335106632042f7843b074102562ca8c2d16aa3b9c1bf403187220e1c2ac8adf0f3a2b0462b8411016601041438a4d06660fe42a689bd01ee037458484e909e60b9415d803102ca093c04a82aa89d72b7c3ce8ac1082202cc1fb83f9006226f458482ba88771fd43b742bb90ae2b7c3ce8a970c4218f43bb881905ba1eec2f3876e850f13245f6419d804a0a3c5608c57156a2af455c8a4d15ca03d456e8adf152e20dc314843b0ab206745978bb11602267460186ef04fe0e1c1cb82bb0f8906765728add01ea0a3c0128adf087615643148837152e2b0462b80b3156a2af455c819d046211540b2827f021e26741c380e305761534187837b0ae2092c299870f0aee1e9c59d86950bda14f20ceccf304ee34146868ae515ba03d4526828f004a2b7c21d85591aaa18a441b8a9715822ad455e8ab9048a002c69f8c031a9a1a3c6b084eb08ae11ac1438393072e24c41168bfd15d628a445384e70aee2cec3bb819d10550a1e62b80b3082201042a983f707f60dec51489ab126226f4266822f06e2023c194822710c20a1c3c685ed038a14f2275cd3f0ab235542088e6d18ae02cc7a88e971c0e16bc5268f2504fe043c1c383931cae24c45fe897d01860fe46bf84cb01ee102c77384e904d613ac6bb850117fe151c36580ff048227b477e86a116aa35cc6ae8d4917f2345c68c883310ce1e543c7887b071115c6404855b0f2d15362088a4d17fa25f41fc84cb01ee151c27484ef0a9914f639886a7071110ee55a8ab90f3a1892132c0f105f500c662b8857006210440598393072e24c41168bfd07f2141c57589bd1452139c38e86010ede1c0c4628bc483cf38f45b84025851e293457280f515ba2b64012861f158214f40ff820118ba2b7c54b8629106e300c31c85dd03ce1394597826515b218a45d888cf095e0e5c000898b1641099656d859109ce0dec5748227111a08b4377843a83cf2b640128adf0c52187c54b88370bba18e46018c5d03fe0a3c5608ae501ea2b742c58adb119e079c213826508a614845d4426595b218a454b82650f7e0aec2e18bbb0fbe0f820f3ce07004a14f46bf8cf318d20bac2c78d0505f621e46aa8ad915be20dc30f828f0b16320457f8b4516aa383c70d8e2304ee091469f8d4d12822ffc365857100161a3c2058e290d321a8c2d48629152e07ac55e8f5115823a5c2d78f2501ea395c15d8b710b02079c58d86a91cc639ec3298e8f1d162a5452f8323085a2f64779893905f910ee1cb843a931715dc2098742927339b4328453d95b214f456f462585b22b7c54b8629106e1892467c38703971024590402595b229345728025119e2b6c49c855915be18a441b86e31806139c1bd8ae91112072a4bfce0f1dfa3d4471386990ab2149c7368387072e395c0c081411dce1a843a5886f126924e6467877115b123a61cb827e919f33cc63482eb0b1e381c14785af15ca3c9407a8277048a002c56e88cf16b6114c235846108aa3bf47738f110b8623a422b8ad9149a2b7c54b862915722ad416c88370f3a300c27389f7049628a43fc87ff145e27bc62a893e91d335544ce84af1a0a2b0455e82fb1d2e3d4443c8e6d1a9e2504347869715be34fc6a48d5d0b762c943658d7f16aa1a8472b8387052a143c49883bb1105233e0128ad9051e2b9479280f5119e2b641478ab9156a0b6456f8a970c5220dc3ce8624919f212c5608ab9157a2ad474b8f5104fe0e1c1c88e57140239b46bf8add15b22b7c41b86291806212c2ac88cf1a0a2cbc0e4899d095e05844c185dd0a661e9c2ad8b0d09ce1e5a467ce0719e609dc122800b1a7e3534347840b15be355470d8c6905d6163c2d78add05f621e44a08d4917fe3574365897f1c4e2d5434c8abb1c1e11245b88e230d4a39e47478a950646193c7308e751d16297c1924883811e181a3e2c18102c2260c2ee85330f4e156c58684e716960dec2f08b3a83cf34fc56f8e1b1c0e33cc0f3864d184a2d8a327ce1b1c0e) (ReplayFast.packedGroup 6 0x1a8a0dace750369193e5b185b115bd189647587f68bc7104459045bb8aee2f8a203c40708460fea2d9c5ef0a2e1a422d3c1370345168e4f289ef14510d664458baa83970d640e54591870a1e4415c453d90ae14f2189c3130f7d15c62bb8b2a8a5f2acc41c882885e32b6c63f852e85970bc4165454d92aa2e544a9453d906e20b2296c8370cce09d2279c6a50fc913be30f87a90a4d07ae0f58ade89d7144c5448bc289c7009457144cd95b617bc3a9851703b512a6118873880bb176c610826680b7016c02e8430892f02ec059875288d704e42f143219d160c820accadb10ba26dc0ac4465816619a2230c85d187d10ee4248e26886f080403941eb8c5220dc0f54243852e090a012c497004910ce2ca8c2c87d3221c3898299010e168a1d9c29904e90dfe2f388f910810d360ff839e869708041cf434580da08a2176c30b05d90be63ce87cb0fa10ba617482f8851f170c5d98bd0850f1ea441b86ae84eb1e7442b882a836b3a3c7458a950951069e2dd8bde82e72e2411540f78516036a07acc970dc23252045c7870f122bca023c6270c6e184a018cb5b0a51009614785af149a2b9479280f519e609dc122800b15ba381c012804108222b0455e8e971ea20a1c0188adb18fe03c42c7808b0c3e05cc6aa81ff18ba35fc56f8d3f17fa0ccc6a684cb0d1e3584773840b008e02ec05c87330e720e5c1a685a517860af470d8e6d01ee0294232843104d63c4477e84351aee13bc5ff84e90d9607747138bf90d3235246ae8d7315762d543518e0f0d421a947118e570c8a14d435a87290cde3c7478489d9152a3a3c73c8bd317ae19345b185a914ca21740d38c6a808f2b74208833300820a1c526804707320fe407b80a5086210d427784e903a21bd20d3c837105505ce0188adb15be1b8c0b9408b99e600c463f80f10b1e2b6c56e802508220a3c5608e97157a381c2d78a4d15ca3c9407a8277048a002c13a8d55011602ec05c87331afe09fc1f48397066608c40d384e503ba386c5fc8adf1a7e353c4a086e31a921a3c34b8bff09ce3574365837b044e2a6c57485eb11120d2a0d3c3450b0d022e57282750ab23554679803118fe03c42c78adb15ba00940208411050e0a3c55e8f511582381c2d78a4d1e4a03d413b82450016011c0d381dd09c62cbc5fc8d7f1a9e25045ff868f0d2e1b2c69f8d491aba0ecc22b846108aa3bf47738f1106fe0c3c4988a29099a0ca40e781c9038617bc1288259036a210404580710a590dfe74b84111c0e2ff41998ad507f2132c0528e571cda09ac1bf43b384ea3554679803118fe03c42c78add034e07745fc8d3f1a92357456d8adf0dc6381c13b82451a9e25040128d7f17fe1b2c005868f0d2e03d4208828f1582011c70d8e97157a16bc5268ae51e4a09fc1c983b3061e0c34498837b04622a6c5748889012e0d2a1d9cadd0822011c13f83870ab2043c59784e317fa0ccc1fc84cb014a10c421985010a8e038c0e7825886ff2aac350434b92fe21045aa817113d635ca0d3c03115b62b7407a802508220a3c5608047137609d46aa8cf318fe03c42c78041050e2af47a88e070b5e2b947928277048a002c682885d0bde0bec43c8d4f12821a3c34b8adf1a7e2a5c37181a704621e943848efd06fe11847738f1105ca31ac2978b450b522c9436583b3061e0d2c44843b3808210441438e971c0e2ff41998ad507f2132c0528e571cda03dc1358be686ff011c526827f072624c419983f9014a03dc218843709d10d2e313819b0c610b9656f87a5106e2d1a13ac03115b62b7c3718172814f029c578417395b61d4c0ab866d03b6139c2838172836f1bd41cc41a795b6161c273837b03b502564e78172808f0c04023403195ba00940208411050e0a3c55e8f5115823a5c70385af1e4a03d46798277048a002c0598c571c3639b4018861f012a00c41478ac1004a104452680f515ba07fc62e833f09d502566aa81ff18ba35fc56f8d3f17fa0ccc56a80c307f20cfc6a684cb1cae03dc682868f1ac23b9c1358d0d081635dc5ff86cb1c4e1a6422486a50c8a025417d819d81e20bac6408c6b01ff20dc2c540959c36389c70388791a9235746b98abb16aa2dc47078e791c463a3c17285b2806303d41478ac1004a104462b8add00820a1c74b8ab5157a2ae45728f25033a31ac0188559012a138c5978bb1053e2c044ce8adf1a7e35fc377827f021e0e5c0c0894f034e0c3c7038cf304ee0914175858f15ba07745fc8d4f12822ffc3658d551a923574005868f0d2e03fc5aa8d730b7635ac487857111122eaa07fcadd1c36381c2d7897e812b2b7407a8025051e2b0455e804108220a1c0ce8ae50062156404a8e571aaa33cc63582eb0b1e39b47a88e971c0e16bc7928277048a002c68280ff05f611ac23088791dfa26747738f111a9e25046bf868f0d2e2b7c69f8bff1a921b2c6ae86a10b762d5207fce0719e609dc122800b033a31ac175858f1a0a0bec43c8d4f0d1e00c44a0869715ca15646aa80f5051e2b040128e6d18ae386c55e8f511d2e2b742d78f2504fe043c1c383931cae35fc5ff86cb1c4e1a6422486a515be34fc6a48d5d15762dc473c8e8f152a0c8c07f893102ca26742dd8b551c1e06da07fce5701663a5c2088e071e4a2ff406183f90a9a132c07b80ff04ea3b9c4f68d73069502560598387167e))) (q (q (ReplayFast.packedGroup 6 0x2b6c2f4866d0a1501b656c8add008201b252ac2c307790c561618314944b13144f342d585aa2b92136c36f04da25e2410c825171620824ffc0bb0cce0ff24fec40d1699279651a804115b927762dc811b0d9d15a656e883d0ad1227656f87a915be1c4441a889c886f01e421b4589810e162210ac711150a17f2105c20b042a237a4ebcae50dde0b5616a8aec93ab39ec35686450d6a1b14165865f0cb2272e78e8f0913b22a544dbcc4b1d21126e24d8ade9357144c5428bc2932f196c595498d97f216f4558498b9a0a2b7467885bd17d125fe4b3896b15e525de572855913ad1eae2d78e58857f0afc3d549698f521b1a2c1c6570b05255627d8b5492a726c4234494b9d1a297a499c0871196177204cc099139509760b3829f04b901b656c806d06de036a48ec07f01ad171e0af82508b8b17142e348f5950a1b3453e40f780f2035a01acad9016200d4578897901ed09c6056826904e22bc2408c7a9044e1b343848810910f214442f82b890ab0ae45b3418b83162b9a40bc299106a20dc5648adc84e709cc056473f9a9225046b188548e5b139c54d471b95ba2b6402080610e5913ee17585931a1a2fe46a584fb185a2b7a37ccf1d0677196419d46b1881a11922e9ca35144913060488954897b1c2440b405d8afe0172233cd5512d1116656d808f18390e9e56d8c81117225b219dc66511ea197c3a582e88627112c4ea41ef83de16f456e42a1914a271a0f2c99714a9078e4c68f1a831b1c9c26284ba805f0c5c017418b8ab20efa02bcae715061b342ea404f88362c82017cae3146a2b8c56f802f15ce1ea441a8589152e1c4418989cd123a1752017c02f08962b92017cae3146a2b7c01787a905420632017c02f08962b92017cae3146a15e456f805703c60a843ce8adb053e187c02c8ae30e2220d43ca85fb09be2b942ce83ab0f7e15640b387d501020b5416b802f009e062c11481e503a50a865718adf106a0c4c19786210542271428342a195be20d4571832f0c522b6402b8c5715b5078e5718a35031b2b8c56f8a970e22084c29d805715b620d42bc879508b21f5c49687470c4e0a7c30f8533161a1efc572405795be015c189877680af2b9c02b818d15be20d457180570c520cbc30f8ae70af20e541cf8ae4831b06342258ae4831b2b9426f8ae315ce15e451a8adf106a18a4197861f152e1c441cf8b3309761e543588977110e09ec50f80dd90fe1c6a02bcad912962b7c37183a7082224cc17684bd15ce15e45718adf152e1c4441a831309be2b942258a350bf21f5c2fd85d308ce235426083610ab2059c1d582a10b3a0cec5d385d70e7e21fc0c680570c822ccc06e89050df2078c0e9494b95ce15e456f8313072a23ec20887b901761c1a1bdcf1313ba0dea2cdc4490d4912f625e83630b351e3e0c2871783aa074a2e3cacb0449141639c83f6893718841974463906a1c442fd445b8c4e1f4217cc62705f111665718adf0a0a1c4454b86270a76084c496437b9e262bdc4f187d686270c4c55e8ae686272b0455e85c715b6109c18b874b0626116422d8ae30b861e3c5a48b33072e28d411687170ba6252c56c883d0d92126c1478a2106f6118c2fc43138626254c2e38c5715b5254e5718ad9062e1d2c51083950f2a0dec443494b98ae2b6a189cae50b8e2b6c3a58317074e0c4c1a6878e8b8f171c2258ae48b8f2b8c2e38ad9062e1d2c3ca8a1d15be221c54b89248d631ac4443492590fe27ea358c6b114a1171e56f883518ae0c5c3a5879515c628d43888a1d0bf22b7c5718a970a7612e4109887f125a18d43a38627103a207c59d8533029206842e348f985aa08a2385cadf0e1617ec0f9852a910f2b7c3148835065e29d459d4057862e1e7c1a6834b0e7208940c5805690f718a4197483f924a089a416c92d0bf912062438b7d09011b9e41e855d8aee208a1d3c3a715ce23fc571855d15be1ea437347f795c61f9651a89cd097115761d38abd15cd1216245848515e1137652f8bbd1d150a862ae82a109b90e9e18b8adf058e0e9c22b8ae3152e27ea1d3c579074d1ac64468aec80af015c358478986d620fa1d3cadf106a0b1c26f8ae3146a2a5c38885d709721e543c487d7070a20b447d87e50c3e29b41d3860f0fee1672416c2c715c628d456f8711152e2b9441a87950f121f5c1c2882d05ca18a4492832f06d6110c307482d858e2b8c26f8a3515be1c4454b85d7097220d43ca87890fae0e144168ad918ae2b6c56f88350c3e2874389482d95ca2a5c16389cd074e1674142854f11751fde31388ba8fcb1f5c56f8a970e8e22ec2ce454f8c4e183a0c6caf90cda141a0c5c18d031511fe14f87d482bb153c0ae848908fd1f8e4ff8f108fbf2a5c1524529884a0fe21d3c3b7074e14a23eac55902ce09423e2c5590fa91efe2ac894a8f7720d459d88228f2f35244fa8b548f2b131413e47918b1e16f45fc426390b2098a3c7c42717511e26571813d028a1c3449685d68317062c11245f5947617d237dc0570df51e1e4e689b48eef1ea441a8712886734fc6a4843315bd1d2e2bd8abd15cd1cc654b87090c5220dc3e3472995b6044c552471390462df44144205906e199c41141fd840a07f451447039ae62c922b1c7fd0ac51bd609c870f05f11abe4fe8ac68d43196c5f140d58082104406a469195b231ac48746699c7a) (ReplayFast.packedGroup 6 0x44edc85702ae16ea487c0711631242e13587968f8b187c56f835d053e03fc05981ff04021f140e883aa8f8b117c067842b0f8a032c2b78931067d0d76560820481430164213810880df2ac414f816703fe08042ac843315ba07742378a4900d633cc56c8c6b121e01bc56c8adf15ba0284335866d06ba07fc100893086bb29a4379800115022b8a050cad90c3e30f442e88f1014208040ff8930814302cc0ff8a69073101be3cb84950076000c27280591086109c0e987c506ba02840ea400397622b7c24a861f187a07fc10086f3072e01bc444824f0006027449882bc80df2b64059885d17560c3c2a984110af60ff4025c0ef186d00ee56f849516a622345d886f305ae0b4c001836f03aa08a44dd85ef0076012c485806e88e7156412384728a331b2c34f8e270892276a035ca450a421464035861f16fa2ac407882eb190231a4008800d187a2daa5becae508962914290851900d6115c2198b8b08662e245be4b8b95b632045658aaf81e200440068cf315ba2dac5d88aaf15fd2df65228011001a148428c806b0c3e2dac63482eb16fa2b7a5c4c61f18791e5e6aa8d3f1afe1e5a0d3c1a716a92916379845315c916fe47d8a44837b32042df80f1155d01260de804893eb34345fc423b9aaa08ec4fa4b8598d624225becadd183e2b646798bb11a0a0bec57f80ff19012dae4988abb88221412124cd7f17fd08f6124823d1aaa27d66b489f48c5731ac60d45ff8bfe2b8a258c45707ee12c45248a28886710cc6bf8b5484f30c4413c446d88da104c55d42a18ce619d4150862a96cf01e43034b5b86820cb239acc5102ae29243358c0c86d32b7438d818103060da212ac73504a92c66430885704a504be145812f16310f664dd83d90f11201e42e882a90072b8c38781f7100e200c49f85fc96a329246084b359ac235da36ec79b0db906c609b81390361295651a8a2a85cf2b6c17384870122295210acae315be2a1456e8a35158e20d410a497f95b604ec2f2817511bd17de16383308793186c4d085f715d61baa003ce811d060f24003897e82d705ac4734787957a1e1a598cae70ab21102474c8e915cd0d7e1af8b3486572bac4f2832a959722a456545ff8bee2e142ff49798e221d5202ec05d1a7d1d463a88ada886f10dc573479192fe3a0a2edcb530b5627aa0acc5ef02b1099e4848d3f0b520bac3c8843315be176c133849513d600140f7449b88962cc2244cadf106a126a241ce6d0b5e39d47478e8b152a297c1918bd48197032c241848912f105ce58281728afb346468b8d691ad61254406857c82eb06641738175045513de56c8299106a13dc0694b47967e2d8a5a2ce2315532fbc5548e30967f125400146f99e121adc37c4b35858a0cc210ec8dd043a2392131cadb1376098a52ec83716762de24f9c85714b904a60c4831110f9000e4f5800316a608a2023c7cb070a011c11540a7805a028409480a68f33187c4f987128dbb1e6436e81ee8b3f2b042cf4529860214a2055c4e71451029e05580a68c57089c445862a95f7187c3d4827e886f273421b455d94922bea079c49100060982071cabd0ab9020e04180e301e62bc2597cb2f15cd2cce1f289b4966313145984aa38abe2a8c2204b318606231a02bcae711fe015a597c6cd086f2a1421b4b2b881a247258dc30b03192c0e4008b02911f13141b9888e9607021c1254b01872e014443e4af995be188c49e4ae9898a010404d4ad1903a207c2dc4acb95821c52564c3870af226aa563cae30e2228d41094abb8c1e1f3c04380d2888b22a42224ab38bc2093210ac89d0e2224b410a441d805e107456e49cb94e224d2337ce611cf61ab432286b5139619ba554cbef163623bc7174aa594be24e649c8e8c812b229c04a403195ce00c428749998022003c2f885ef16d621f22e0c3870d6108465708ad90cce266441b86290422170252cc29f00b2074a48ecad906de2474114488f830a223a0fcc2eb03f124264848a6515b9157e2af8ae4934b2ab4163832a92cb050c09e88b901ea2b6a15ac2b51a2e091413b8cf319e22cd468c485595ca157c554485395b210444d242af95b2010c15742ad95b2010c15647318f4a1cc23e1c85515c11d0e3e1874280bb017456f43e990a60fa2133c4fb04cd096e12d8ae489f7259427d408195ca057c4ce808110d925564b289548e171c2c56e46f5828a1bd2465cb9b18c91e5605d8a588d2b048434a447d8f5211f22c4c8cb0b11085610a8ae286270c4c57240d581aa2b62131c26315b5107618187948487107412147e79202316a1a5c34b15cd0d361a68ae68a7b1e7429e43d582860f522f9c4c515a113a652684e88bab11540ff894e88832b9c2208526886f2b9c2f98ba10ba90e3e1c784368903120456d431986321f9a54fc74b0e550c6e18d8aca85b3240416c46e392021b8a130c2611d011e463c88ab0953715e418588ce951f007400c81ee94e3008c00f81ee94df1ea441b871294db06640cd8819103e18e252ac86110b209424fec9cd171d084606282108dd71bac56e498b94aa2b82386c235092109ee386827a83f307e44c5447d957a243210cc7a9043111e63d4857080cf2b9423e8b3108f1002642f800880c70c5c4fe403f80c600fc129405f80ce017c12943bd858e0ef2130ce8307a6098227ecadb09fa08ac31a84868a17)) (q (ReplayFast.packedGroup 6 0x2ac42198cf3008e15e4014800318fe03c4558843315b6217460f8cf3004e000c63f80f1156200ec56e802908662b6c42e8c1f00d633cc0298055167a091c04c831280ab047456d8229088e015464b8c95026604d406480cf09be0c6413e86f3072e169421284bf15ca0b5c0ae40558bde29244dd84970141014e48486a118d5009e3cb8b0716a612545f08027121231ac32d846a808f341417d82f118d62b6c30f80fe8077000c56d861f187900a60018adb18fe03c45588433183e33cc00d801d025a2424635865b10ba20dc30f882a8007000c57240278bb61e5a001c0271afe2d5469f8adf1aaa03a402a804700d633cc56e861f033a2ac421987971a9235a45a9857d092a08f46ae823b047211bc17d8d050306071c379802914922b7c2ac861f01fe000c01d8ad8805332043488053106e00a454f8c690222041c3e282d306dd014e56f861f033a33cc17d8d050d2234fc56f861f033a2ac46a48add030601a41cb8c811492071c6aa8d5d047a080441b835d00a61dac0148c69021202cc2a987c5137a2b32029cadd030601a41cb8c8119e6187c05a893101120afc634822902462422014ccf31212306409185aa804f011c6798add004e2b6463482eb156210cc42b8029004e187c56c80ff15bd00a66408aff05f634140c18adf0de62f8c000806f15c5009e0238add004e06240294027917201540238cf315ba187c0138c6b05d62ac42198a651492215c6408c3d01662b7c029822d030600a405840cd85d60bea029c02718d60bac558843310ae011c56e861f117233cc5328c81187a02cc074806900d61bcc1cb80f9187623c414c86bf00a60c3c20880cd07f903e61cb80b30aa626ec029c5ef14922b34239402795be011c56e806919e6187c07c8183004e00a4682805301fe06940ce82fb106e320456a8ab104ea2b8421986870cfe11bc419886701f503e6379800113b62b8a074c04701d200a407c40e9808e03a464080f1156210cc0e48cf31a0a0bec57f88b9066a11bc4338adf106e2b742be879704ea19fc343852d0c3e215c05a81a5106601a456a8ae101f203ee557839516b20e2207cc0e9190203c4558843319e6011c0e48d0505f611bc56e8adf0afa1e5c57f88b9066a04ac37940e9949a01540238cf315ba187c25680e9008e07240238055002200042568add149a01a40358cf30c3e34140c785ef187a21740c981910ee613b4280839715be03fc0ce8ad915620bec219846f1a2e15f40f8879709d216cc08680f901f610ac2aa8abd163a14c42a340e98de608b40c180270052341461e885d15be03fc0ce8ad915620bec219846f0afa1e5c058c0b1021a229c0de40b195aa03a457040558c3e2b7c02a819d15610156219805511722b7c058861f19e62b7461e835d0c5502c662b80559a7e2b7c6bf8b5519e62b7430f8ad918d220dc1758ab10866352411e80ff1902299457f8c97192a047409182fb0dda176c682879700b20a7c42b80b5084e041a029c61f15822d82023c04715bd01464dd86ce808f011c30f82eb18d603c407f8c80808f33cc56e8ab10866014468282fb08de2b7c2be879700a6320457f88b9066a06cc0068047019e24c2023c1a510ce20cc29e80b1114208b442b8ad515c218a41c28be300aa19f4343871d008e15dc1b5861083672ac4379843319e6014468282fb08de2b7c0298c8115fe22e419a8add0afa04ac3cb41a58c3e15ec5b0412b8002276c5714053956210cc67980511a0a0bec2378add149201ac0298ab1086633cc0288d0505f611bc56e8adf0afa1e5c30f859e80a7014c18683070de5014e0298adf0afa1e5c42b80cf0c3e069437981b30af623c4086890d0d7a19ac35f812b15b2225416888a7037106ce11681b3070e2b8414780e88367170c0d983f4837b187c2bd88f1021a288c35f81fb110906e60fd88dc81d31b8c2f78b1501d106ce081887c834b215c30f8001002204340d280ff15b106960598398821b187c2bd85df11e1014e56f857d0f2e033c06480530af20e440088857021a215c05986a115b104361fa810d137a109c08f81010cda17a41cc8ad90c662dca086c391002215e41fa89bd0bde072c15f8ae10a2e04345bd4053819215e456f857d0f2e345c06786f30b8608b40d988c700a6069430241b38bde233c570851701d504361b58b0881d71b8c074c4e707b1033e00780170de5033607780d481930c7418f86f281132ec404440a19112082c46e8469072a154a044c61f1262225c1cc406f8cc619845404051956210cc56e8cf30c3e2b7c03780ff1902291430f8ab115be10cc037835d01fe20dc6bf8b551a7e352411e829f02ce07fc2ac8add03ba11bc524806b0166043402881d10386117c06780cd019202840dc80e901120b4c19f836f121e225a074cbb10de5028606480cd085602cc0b38add09b2070c0d980a107be2c02050caeb0166156412780cb0ade03a42a984171785014614f8d7f16aa34fc6a4823d0c3e2b7c07f80a1016607fc4de842b08461f144468051053e059c08980eb03a607541698bb10de5014608885f100a223743798397061e154c20880850af615bc4be8b611215043630f8adf06ba03fc0ff8cf3021a06f406786f3072e29a404483fc94d3187c56f80ff020e07441d54a4598d2242456f811d0246325c64a86ed0bb61e5c5d886f315c6) (ReplayFast.packedGroup 6 0x1e6186839708220c1c39c830b0c662b041fd89bd15ca156462e8abd0a4e115c52b862b15ba01044988301061e2b841c780790146059c0ce82c501260f0c526809f173e28a20cec62b19e624c4570838f061e0c04185822f0c662b942ac830d072e317452b8411060e1ce456083fb137a35fc7368b67012201d469f8277048a31fc078873f17fe2b6c72c8ae315823a5c55e8f5115be0efc7928e1b149221742f78bab14960f9c28584971c0e082444587cd18d62a043f48501088e067210ecee71e4a04c436f826f161e01543f48e07051102862408adb15be196c1f686d501421b4c346826310c218e45bb87bf101e222410e8af281472b6c42e85ef092e2242049c0a30126180a319c30b061e29245d18ae28c570c2c315841f15c518ae62e830b15ca15641868397061e2924312c52715c6115c2ab46158a262a14287461195be025459d82270e1214aa302c809100a203c4758af28bf31e744c445e98aee23da2efc74b0af229522edca5f01e63a2a2e5cbf911ae03c2226cbcd11ae137a16bc44d05ae22fa033cae509ae019a2e0c63518e116ce5708a970c1d1646379847e8a6325840458590821b07fc08644638a622b7c289871113850a762318adc84d313a44a0420b853a09a40468256833b112421982451dce39646aa80f109b6137c4a08d5d09ea2ffc21d8e0f03ce388c73c8bef0d5a398432289b71cea2a544ec819d14be082c74584a509222c1c5b145ab810e14ca2d4c6250f951696187841111522c822cfc7a90af21d2c59745959152228a0accadb0ce20562078c0f117f221e456b82648b2710cc6868879019e33cc132458f89b62f6c2de8cf28b0710cc25f855599020cd463540c98d16032222cc4e309d21a3c4a0845885b710cc16d45479c7e2dc22a2ce3f17a514f671f86a28a4738f45e9403b909200ea28bc8491c511406365803a89f71b2c71444f79aea2c9227acd7516a90ad615a8d4c89db0ad46a7400b856a002a122c2451a9913a61228d4e89c7091400544e19212165226fc9090b51136e4848d4a85d70bac2c744bf85d6164a078c0f10b1d12b61808b5b07f9017627d805c892f065c53641c18f821d0a07bc01501ed02260448ae6809307040244487827225fa239c30d133108461088ade88e321ec56f40a181422b6a0dcc301037111be41b84f688d3047c34a40ad815a2b9a0fdc63703f5026604c8ae6884b1e843f34133827204ca1efc3f707f6317407e847e82e706640b9415982b22b6a1accd7f05d6164c1228adb19020d1445c898d06b20f7c591879d17fe1094484898919e50efe70383be87bf0d641ef44679a1a0f645fc40ad957a27f202fc05f0159117e48c8a0a81931a3c06443df96460f7c5ff445997fe2c8a064c0c916450f7e6a78940877f0f7c6798277048a0efc6bf840a87bf116412282b504ee164c6828cf101e20bac6408c7f18d60f7c56f865b107a21744dd8bb110561e9c3d2854509ce222c4424459801634fc6a6868f1afe102a1fac8ad07e910ce0788592885f141c23b44259a9e352c5c1441f957a273423b43f58bd6136a1efc24504ee164c67980f105d6320463f8c6b08e2217432d883d15ce20945608c5687b31254547879b0bb50efe005868f1a7e35321acc00b1a9e1a3a1a2cadb190222e416d433590b21a8218fc2990e250bc62bf82f085832b6c21382c082ab1ec446f81550c290c7642b87b486270c0461542fb88220c2c1fc42f18c9e119a169c51b0a460fda160cadb00b2116215fc583178d0a3e55e877684fb0b1c176426195ba0b142628344848f19c4403423d808601042fc423b95b202bc1b7807f14f508e64148b7f1055082e72c8653127103de56c873901ed05ae0b588dc83f7189c3fe89630c2507e668b8d19151e1e4c57b41f58caa2fba0f8c02b005a042a0f0c8a9122a0e1c531899083a7273c56f8507038f2cec24441bd97de2f5c5c6864c8373104423241b3883e0a5c5434127885e1384160412595ca0b5c5764101824e040409289c713e5069677e8e790d5a3a443228a95064a276452f84ab1d1621bc248419d9dce3bc4466874b17b1064e1858579097506463a089e6831f172c559415d8c3e03fc56f4135992e325408e86e90fd104ce0a28b0c8257293426c8ba28223276437c410d8ab213d2083cae1020e138a084c72d09ce0d62028c5ef00a1041e16384c681f710441808b4e81f327342b240e980821314208830b0135033e68285bd13e9032639f8bfe816b2c5c29d40b183ea07843ba40a18dae26bc24340998a1e2d741df40898de609fa037c4cf09aa2bc2035c1f90b5101a659d872e80ab1c3413040538f223a02023c40d0a0900ee34c869b171a389a014c8430b81009e4bd8ada80072b7c0018c7f01e22ac42198c1f15b633cc30f8053000631fc0788ab10866307c6798add005231ac17882fb1a0a009c18c8027019e1bcc00a8843000631fc0788ab10de633cc219806b005231ac17882fb1a0a009c023803b010a2bb2029c797160e2d4c07f8be11709011e1c886f280771e7c57240278006009c56d803b0af61cd4571403b800631fc0788ab108662b6c6798add00d6033c60f802918d60bc417d8d0514ca325c01d80bb0ce21ae452485ef167a091c62e83990142060c43e844703a2244a01dc0030ea500a656d885d0d41009e0018c7f01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc78446b9989201c2351c1bd1cc11a6e68685ca8d332af421b43c39aaa0f0a28cc26908b22ffc28c46958f4a225a346c61f10551a2e40685328cfb0cbc00145ab901216aa337c6550b621c0a2fdc7610bf519565ed84f68c9f2b9c225857911d10a2656d85c3058208920e5c9230511005e0b384af1762005600b80151262072a2ffcbef0a890ef62ff85130779193605d88228627109c1894637860e1bda319c74b1746229c613462b984e0b921f3c93507cd164662e862489ef35546ae859109ed184e257808713150f4674083d11d050f6655583d900e115266aa85488c07383c07b45e58bd61e222edc00507310f0e5ed83c2879b0f340f7447195c211c22cbc5970379173604a87888a2f284417e40f78a2e03da2a4cd3f0f6e15222c9cd551aba1c0c27b83d90b2334fc5e6454980e20f6455545479cb219ba287ca3f1462289a27dc3730975116e0918c16833f2b840cf845a83c326c40f0449d88ae127457585648957137c5b18e07094a272c15b449790ba009a24ac99710ba31ac3638cf3012511d647f8a7c880f39b42d78e751d1e3a2c55343fb894a2d4c24a8b2687cf2cfc5b243df8bb63bc21e1cd5d00e10dd673c86a91d1e191454a81108653398c32942eb8ce21c1a169ce0f09f50aee0668bcd16c6386c2528135056d04fe00786f3027d0a9e708859684b70c2c20885790a09047626f8bcd023a2fca12bc70115cd05ce56d85ef02e6009a12ac30b0bc508767888a031e250826262819283db19a405a853c816f02dc4b741bf8e660b4a067c093019e33ca0cecd050b2504c636e8bcc81ef079c2a380b5971a388a051c1ed0709027e3888ae2812f0a04497409385d62fe443c8ad7019901e67738e790d5a19145718efd00f101ee187830b000a236c38a40799cea26dc4ea8a951e223c4c4378bd511b2176a03ace5715c2398473d86ad090501ce187830b000a236c5248ba315c501c669f809f15bd009656d885d0bde125a002c02500f20c341cb8ae50ab231743198abd0a4e2b8c20883070e722b041fd8a57156a2b7c498822f06020c3c04a800500e6023c04380a3000a39b462e830d072e24c4039808708220c1c39c830b0c662b041fd842b080e023c03c85af06022b942ac8abd15c602540128e57137a3b9c293850f1ea2295c55a8ab915be0efc69f862b15ba010403a822f1c360c3c03883fb137a0c0418786c10c7e18d41ef889080e332040498cf301e2352413b82450e7e3a5c57285591e4a04dc0a1863713d635542c88d5d1a0a1c0c25882651c0e2bac2808b430892025c1be8b2702be2674041807b00e206ba049c09310c2207440a87ef04ae300c31c8227149217b457788dd0412156a051c0f712c602842c88a49096202d4076811b0146095a05ac4f91806089c2f68aef016a203412586130a66207440f821b13de0acc12685370e421a9c153885281ef31741868397126200140398087011e2b942ac863315c61044183873915820fec56f80f704ba11fc3ce88010496205427c809301de320207bc0251cae24c462e83070e720c341cb807506021fa473680790b5e0c2c3198ac11d2e2af47738f2515c6310c77e8f511c360efc34f84490d4a191425589d9152a3a3c73c81e70c5633cc13b8d3f048a2b746828bf31a1a381c5fc8b430e7e35fc5ff40b584b6218412a40a3901a184a050cadf0f3a16d415d81fa812f1a943228efd03ce39e40d28e8f1cea2a5473089d917de12ac71181f91c1e2f3462740939a7e18ac67980f11a9200147368c5d061a0e5c498808f00f216bc185830115ca18cc55e8ae3012a009472b8411060e1ce456083fb137a3b9c74b8f5104ee091456f83bf09c63bf403a822f1e4a386c18787e918861a7c22486a50c8a12ac4ec8a951d1e39e40f3809308fe35fc2d88e070511024e67980f11a9209dc122873f15ba386c6828a4917e6099438f8e07189217b45a18a81012613da002c07906160c04186839715ca156462e8633157a009472b8411060e1ce456083fb137a149c22b8a570c5633cc77e893100ea08bc1878d7f1cda34fc13b824518fe03c439f8bff1a922b6c2d78ee715c62b0474b8abd1ea20efc2718f251c36028456d85af15c602547738ac11d2e2af47a88adf1e4a386c2f285eb044e1c247038097000a18d411585491112084c50488e6800b2b6c2f28ac11d2e2af47a88adf1c36028c40c881509f2173437080050439028e5718adf012a17ac1138709167617943088747016a08ac2a48a090fc102860508277048a03c439f8bff1e4a18d43f4869f08921a943228c430956276454a8e8f1cf2079c7038b4281432b4424080a315be04dc0a184970c4e0282051c5af15c63b9c70d87e918861a7c22486a50c8a12ac4ec8a951d1e39e40f38e071685028640a8b76812f04f443788270fd20a22012c079061a0e5c20883070e7218cc56083fb137a2b942ac8c5d157a149c22b8ae30a1e295c56f862b15ba01044988075045e0c041878b67071e0d541db809115b60254051816701422b8c56083fb137a12c45758a0906520dd423a88e711c2009404b891f1805028605085e50bd6089c59d8709180618043a3891f124e06fc0ce40a181462b6c5718ab515722b4424080a101ee04c411482350dc2220444488dd11ca28243a7419d885208aa04fcaab09ea16c4049cd551799) (q (ReplayFast.packedGroup 6 0x396477e8e610a8e26dc73a8c43152a0f4c60042f982860be2088cee70221016602c829f15ca181c202c1670809181e4eb8ae50c0e059c2ac84e5030207fc367406995822b7451a829d0ec61d7c59c8ba3139e27444598c2f00d1181e57286ef024a08922fecac115b619c43dd8adc851b0e3c14645fb95ca112c26c83ab0b2b26c44468add0e2220d451a85fb0b29120e5708e571cc2120a1dec3bd0bf9090653382410f0117ae736803a8bcf19844fc42bb858613f416088ef066504b670d8c8115b604b415d45bb906e18a404a82e504961f6c2dd42c194922102024cae509ca2b6c21382d5024a059c160804918b229622f2ca8903d5178646f8b9711c50ad6005868f1a7e0ad2098c13116c5130e7888f1310de123c5f042438986090a2e5c22f17dd04d60fa8bef026a16322b1caab12da048c291c375182d11c601d86b50f2e0cec0998f1d0ff61af2096c4a502662d4c49a412195820baa00ec01d0259047e179844c816b148c05a85448043047c0908c288033008400f801915b202cc5954375992e1bb464a421d8fc60874579403b8076079422483748883141c492442588aa0502203cb3b15d60c7c1b443e594922e8a1e7c1630b1902365878c43011a0c121e0c9650fd10dde6ae84db08e22f6a0face111c4607d20b1c1450046111a0a3cad902c618240a08c33028d04ce6b581331ad1008e0118021164d0dc609b81390ff505160a181450ff508be00c801b164d020e04181d483cb381c30141d98106075657387a90d31020e0418add106a1c4451a85fa80ff2b840eb8b1f03aa01fc1e783c081f32af407c41b59e223c4c3f18923025f280c36d4097988604dc09740838bde020c04b8ad90be22b6c05981ff18ba06da07bce6d01ee398473c8407036904ae54a8f510fa5025e5608ae50106025c22b820103fe223c5a8409786e22b92047cac1107228cc0f2408d853216d2002c411072e0012041c5ef0bce2b9456d8097045e2ec4095847f011e1bbc14f87bf011a15640ad8f251dfa2b646bf804107ca10442d78e6d18ae386c63584bf068a32042e580b31d2e381c2f88425157a3d4422088e90c82395c0c081411dce2c9c28c853f15ee0c140ec81f106ee10ac041442587ca2b6404b8adb15ca08bc0958bb108fe023c3778285053e1db43df808d012215640ad8f251dfa35fc2d78c571cda386c63584bf068a32042e580b31d2e2a5c70385f1084a1e9c310856315ca056c4e687a90eda010454b8621174617cc46488c517e2255c16388990709158e7a8844111d2395c0c08141129e3b9c59389830a3218c44068922884b2e8c18784e7046206da117cadd106a1c4451a85fa82570f9404a812b115d072e2fc8cf282570f9412e85e715ca2b6c5d8822f0dde18f41f28901084a18843ce8a970256206437a83850a9a2a8c2d9888105b904ae6358ad9097e0d1464085cb15b622e41f2809702561e74244412b99e6136c5728bb1045e1bbc0ad85b109d239b462b8e1b1d2e2a5c703812b15ca056c7928ad91afe3d4477e85af0166104463584bf09c62cc472b80a11dce072a095ce31118222dc5d140978bce025c56e88350e2228d42fd40978bde2b6c2f88ae50ac611fc14f855902ce02343b68ae5158222a4609812b012d17361f487368ac72b940ad85ef15b62b64208879d00820f9454b88fb182623444a9838507d1150626d898919e5149e3848600862f28d418b447194e22f821f2c3e515b217bc56d8ae115ca10642388ae115ca156414a837088e32a6c4678387061e15641b68295125e11021f2cadd106a28d438885fa86e3056c565436d88a61154002415b89b2112c0ad435b8f3a1e521a9c82f109e1fe43174317906a25e2080c10115010a5622b89cd0881097655e89cd1309082656e88350e221d1c3654185862e1ac20adc185041104be56c8af7025e27b200bcae30ed620dc0ad8ae315ca005c3ce883706a602ec32d8adb04ba196c56d8ae30cc2198c28386670176005c55e8a850f4626141b6891b07ca2b843b68bb1046210241ad85411745097614a8bb104ba2b8404a857705c909762ac838716621bbc047825d1606181a1b6c79d106e2b7436587110ac50d4e00b876b17c50a5657180170f3a2b9441b8add08e2156441b83871662185422b8af90d95056e62e868d0176199c14a8ae1012a0b942bb40978f1e112c4894017802e025c5708ae3012a0b942bb409795ca005c05d86670cb62b6c0b3829f0cc2198c1c38353119e1dec1868c5d06e21bbc04b8b30802f1b043d28ae502ce005c1b6845308aa2b8c54b815b095e2b6c2f585cc86db1b4c00b86290d821e943d488370ed61a3457281670ab20db4293839307220e54571809514022cec2f2822d0bc229d456d839718b226745d785d48da71b043d280170f5220dc3b5868d15ca059c2ac8387088200c4571845308aa144c0ad84af15b617ac2e646cf98a61c5a0adc7a70f4a20dc56e8a350e2225d453a829d107e037628380dc802f2b8400b8ae50d822b8422185590f5220dc3b5868d0882115c5654017802e0a7c2f78ada802f2b9441b876b0d1a1b043d483870062144c2ac844108aa115c0b3825902b6005c3914005800a1412365cae315ba28d43888ac71059056e571883715ba28d43888ac702b617f45868b3712591b0641b876b10551afe18087ea8d7b) (ReplayFast.packedGroup 6 0x7747928c6b068a2fe439f8d4917fe17e46798e6d0d221ae401d4015870e1f6400a813e824b01a44e6845703aa2b841c38ae511b61f6462e827e80f32b94229812480d300bc0ea8029028e2b6c034807915c20e1c20680410e0e159405d8aeb0959051e03481d515c202cc189407983aa2b8446d818480d32b842068029005e0754034857b08ee010403c8adb07ca16dc61a87070aca22b445380bb080d01fe2468a0511b20f9a03cc029008200bc0ea80690aea15bc2bd8ae1070e103457280b3071e2ec43778a4907ca16dc2b288ad114e30ac1958aeb1676108c14682c500fe08c40c081ff0282261c319836f01ae051c03bc3b5031500ee72c85010892386c7078e231cb207947738efd00f239845f7822f06e200ea034c02f03aa2b845728f2500ee33cc13b83bf1afe34fc122814f15b631fc078873f17fe01a455e815101761c1a0a8c02f03aa2b8457283871a7e01dc679814f18fe03c479283bf1afe09dc122873f17fe01a42a9892e80d32b841c3840d15ca0db47038e971ea209fc7738e6d000601a20a7c02f03aa0e1c2068b210b4a0c1c497813e81ef33cc078809310ae03dc64040699cb214042248e1b1c1e388c72c81e5034a01a41b88bee827f0e1c206830d06da0222097c2650aaa033207bc6a118d5020e05980bb06b6098c41b808280ef00bc0ea8ae1070e10345728029106a107c2ac836d09de09fc0ff8c5d067e1f6456d80bb100d01a672c81e51dfa06945f7822f0077015457b803a805300bc03481d5005215ec07b8077139e274462b88f315b501de01781d5005215ec0a88a9701ee2b745678a350e2220d42e9814f18ae2b6c03b8c3a805300bc034802f03aa054407b8add159e28d414e8029025e273c4e88c5715b61e240a78763174504be0148151152e00bc56e8acf146a1c442e9814f00ee075456e88350e2203dc0a8802918ae104418080e1152e1cac09f83f880ef2cec43f84b880533a5c572802f03aa03840148e5702a216bc54b80f709ca3bf456e8a35106a1c443eb8cf104ee3c9455a8abd15723d440d08e6d025e115c4e789d10b3a0b5470383bf18ae2b6c63f86e303b603c441f84e9128231ac773814d0dba111c26d82f30b26140422480771afe20741e187510c0606d4279412f82a22ae455a8ae503aa038454b80f709ca2b7451a829d106a1c4462b8adb03e6207c40e875104021ccc2ce853b0d9608840974201903a207c180841115ba20d41fc89bd03321b2a0f9c15103e504fe56e8835137a04fc36541a182a22a5c07b8add146a20d438887d705f21b2c56e88350f3a1e5456781d5139e27442088c5706022b6c1fc863f10b21e244de889a82a300bc0348ae103aa00a42bd8151016602ec3838ada82a32b8401781d5005215ec07b8add106a05443d281a1070e10341808b4c83432b6c23b89cf11e5054661d831315b500a601781d5070e103457280f715ba28d42ac818502a2068410081ff0f3200a456d41a1852a0c042e9895908ca22c42fe415183aa0e1c07b8add106a318405d849902a106161c38abd158231840a8cae501721ccc092808881ef00bc56e80f708ae11dc56088db106a1c440ea8ae508a611540a88a97012a1b2c3138005045a2cec3e34151805e0754570838715ca2b7407b845708ee236c5608733146a10343bd84b081ef2b74017815101ee2c440c287a709ce0f920c2cadd005e2c4404a8acf106a0cbc45a89a681ef00bc0ea8add106a1c4451a8e1b083e3d440a888db01c22b0474b8ae5030a395c0d082091afe1e943d384e71cda025459d8e0719e220fc6358093041e284c2d783bf04ee13a44a08bff0a0211243528d551dfa1f5c7928d3f1a92357410b8bc9111227ac5558ee71c1e03dc01d8e230b960dea10bcd3f19e209dc635809309d225045ff8d5515ba2b6c64086911172047c2a48e0f168a03da107cadd146a2924514420982a2075446d80e103e6284c50d884115ba28d454b88350e2201dc44082170bad07ce54b820883432ae455a8a9715ba28d441a87110fae1e7417c86cb0e22284c50d88410b5214aa0a8c02f03aa2b9456e841f159e2b841c3818508ee2c444e7815103421e9c27383e48343075456e8a35053a20d43af889682a320d457d8150830b07541c38add146a0a7441a87110fae236c07089ab15f608243a385611426286c0f98749108105462ac8b3108c622d41d1402f805e15e40ea402f805e2b9422581d4805f00bc2fd8ae4805f00bc0ea413f95b6189c31a87d103421202017cadd106a00bc56d813f083a26ec3718a9715ca13641d5888d02a2187c3d282850b82139c3658a1701c223720a8c13f152e2b743888a3515ca13642ce883500ee05364408a050bad04fe09f85fb15c904fe0ea80e115c22b241c38add0e2220d4208802f15b62b9426c855915f60eac2ce8a35126615843eb829d0e8e223445d81f3077a175c115820f143e04fc17f86fb0de60a5209fc9bb11c9038600b81d8805f00bc2fd8ae4805f00bc0ea40778fae1d1c385822a805f1b940c28add005e2b9426c8167089615642ce859507220e5c070813f05be01dc0a8814c8b2b2b9422584d907562b740c2802f0b2a09520c2cae5030a17ee0ad81d4830b07545708387030a17ec54d454799e603c40498c8101fe31aa0d2ce591cc2151c73a81370349151e73c86ad0c8a))) (q (q (ReplayFast.packedGroup 6 0x8c40c085d51206223419e81db0e5a1704173816d1176186c1638332802b00ec00a8025004235540138c7f005e025437181d5005235fc57281670ab231ac25f8a971e4a10441df80411c0e017c18788a9173222b42738e9717f60d0c59d850704622c443848aeb146628bc163831f0e26125419686eb105e13a44a08bff07921404046856f0aea01d405d87330e723014378808510c6093c4c98a0309162bcc053823701a212140eb8087007e0ac44d4880d0c6101d60208411065a026c6798e071c3631ac54b80d506d200b472b8d3f04de11246a48d5d1556383c0f28e2300f601d47a888ff08ea2a84041408d807600bc04a805f115a2cec01286e309ce00a400a831f03aa2e645888bfb15d60c3c20882311152023405d8706811b0e640c1871a81070ae4236407b97de2aa40a28447023d017e017801507c9008601780950dc62a5c3ce8021180e30a418f85070e1218042b287dd13ca10444098630804f00ec0178095002a07540148025004e02cc208805f16ae0f9418788a9115a0ff459d80ef063e035202fc02f00ca0f92012cc6b097e00a40ee834517f213a456d829f016622e400a802f03aa0d646408d7f15ca059c2ac803b012a386c2d78f25082201040128d5512822ffc02f8d3f00f615bc5ab85751c0e2d0c2808083061e22a445683fd1d2e2cec7368423011a33cc348811f0f5e0f0c70781ed168a1a9405a8e791d1e2a5419180971ea223fc004851f01f211fc5198a2f0656039415c82c701ae021c1dc85b2812f22a474b8efd15ca120c77389d91e121b0c19d80971e3902360e984768107005401783e480f700bc56d8025002a0f94032c411053e02cc01d8095152e2b9401481d5061e22a4456833f07f22cec11881810baa043407284e7130613e443b405f807e019402f402595b600a4020841118d612fc0ee834517f213a405988b9002a00bc1ac8c811afe386c01d85af152e3bf4792879d04ba15047a88b831a7e02841f48bff0ff61a7c7038b430cd2020c4548e971cda1a9403d8e0f1c462fbc05a8e791d1e120c54a801906460092041c02f002a0f9203dc4bf068a2fe456d88b919021e742a085b11afe2aac0e584e0804f00bc39a4025811a044200ac015137600ec37181d50106236c0ec8ab9156a025454b8ae501c2292442e8025017202ec3998199004e0c3c50688ad1436139c59d82310e1207a439c83970a8612e411582c711a6121a013c85d137616e4048802714922b940b381d50ab22eac420888d111225344a3817504360eac1278a07039e07240e187d5021a094c30f8c5d0de61a341cb855b0e760af414c882f0c32290c163893f0c91009600a885d1492038463f803b0dc600a40418d7f1aaa236c0ec809518d6077469f807b115a286c2738b3b03d2051c7368bff007616bc01781d515ca236c55e8ac1027e395c1df86e31492381c28084490d4a386c5a1885d1376059c2ac8e971ea2025454b8efd00523c94012807b061e28344568a1b09ce2cec11887090c0207a40db87590ff607340f38e791d1e2a54191832514be3a2c73a8e6117de388c70781510e1229240148041082200ec0ea81410006223441a875511be26fc1498171035a08ac477832c82a3314c6218ee717c9051e25f8245166a1cfc5a98bf917c20b6a03dc85d149226ec01d86e31582236c572802903aa2eac420888d111205040a381cf039a0eac22b845500f606da0a3c16703aa156455c8ab50faa0964048855b0b72142c40c8610828310440ff8c5d07ee06dc29081d1075504fe56a80e7860e04fa070c411002a26ec01d86e315ca020c0b381d50ab2236c0ec8ac1012a2a5c01480b3080a0a7c5d886ef0bb608c40c081ff0baa043439684e7133a0a144c1809101ce0b0445e84f901ae05c42d54015805e075401480831afe31ac25f81dd068a2fe456d829f15ca101405981670ab22b0474b8abd1ea2236c70d803b0b5e2a5c77e8f2508222ec473686ef002a395c2ed818103fe17540a0899d18a63b9c4c18b271c0e14645878c43022a20ec313868a8107236c0ec803b012a00a404180e110b218fc4dd815703b60ecc4ee80d4824b114c22a800481e7112435440e1882200bc5608adb11b639b40148d7f10ae055c52480e11cae31ac25f81dd068a2fe427488b91902020c3ce85b11d2e2af47a881d915722ad401d80951c3616bc54b8f25077e010469f80a107d21cfc6a487fb17fe1a7c703844916861a940f38e791d1e2a54191832514be3a2c73a8e6117de388c7078aab09c233cc41a87110e760cbc2448561116a2d2c3ff83170ace1052070cadb11b6020c5608abd15ca00a40ea8bb10029012622a804880d31a4c173403b807600bc5608b50807700ec0598adb01761c1c01d80b300d2115c4e68ae115ca2b6c4dd80b903aa0e1c46d8a13143603840448acd0c6d00ee034845703aa2b841c3840d00762bb41a8834707f900ee034803b024a27444e781db0e0d00ee034802f139a051c014812513a2273c74b81dd077e39b4703803b0aee0f9445687b280773b9c5708d3f190210cc1228adb1afe355470d8f511cb23bf47928c6b00320d145fc89411a922ffc6ae8501168600ec2248aab1ad235ac0998b53101a03cc62186a50c8a11c20a3c125005e1cd40928337005e00a42c18069139a34fc1228d7f077e381c0928f511d2e) (ReplayFast.packedGroup 6 0x31a456c80cd0286048c5b18523056d04ce6aa8d5d02650d3e1a485790af62b8456c8adf106e18a41f28095115a1ecc59d8577137d0d2656f81d515c50d1e35f8ad8868b29242f789bb0a862224506888483c3386c2c683fb03c10cfe570862905220fcc1c4433d8f5a1bfa19dce070c050ce67888f1310de281427e4325812a1d9216ac9a50c1d04ce09985bd05a90c6656e884514e90c5e4528b7485ff15ac5a5407f9e223c4c437807e802f005c067418f831e08aa17cca711815048e11781231871073e70d81ce85ef2b9c4e688ff04ad05c64dc817083d72a5c0f542f396a62aaa131c3d314c1082664082091a0a33cc56e8c6915b2098c1ba82b685cf383c7118bef02822b8a131ccf3190231a468282090246192a0a6cc0f0d76098c0a642df98d22b6456d8c7f0db2137a0a6c0a70cb205343a5814e84c7068478f42438c06090c730826284cf35546ae87030afa13da02ec26710ce0172099cd5518d233cc0498d491aba2b7455581a702660bcc09d845a85b708bc1b88af68247320456d8a8f02450b5e0f38603004605145bd83c2840712fc04984e900522e0c5ff860303ce080c4aa42d598d22b642b186b885070a0c3fd42939aaa31a40498ad918fe25c40148292857b00a46ae42bb908a1c443e3425994c21eac12c42138e12084a15bcb630afa16320e4c6b90b7a15f467981c885630dc4248429b8f52198448c843d08be187456d809108fd0a4e6ae81a6851b14d42a8809884c71fc473a8a950646098a144c6ef166109be41b8b3b0f6620a42b8866113a229cc3b38bf684c7298460786bb014e0b2c04b86591dce060212cc6531549094e62580e0848739b4068423b817a02fc3774221958202120ebc423044104ce0788d4918d22b646ae8aab09ea04cc0eb4237848a02d2110c403080108266828c6915ba33cc06682088437008c62341a594c2060477881ad1e0a069408f822f0a2d085e4e584a4841f0f944568a5a84132f3446181428407008c0a28b7a8403386c5ff8b4303ca079c5558133126907ce500822a83db07d4730412382460bc20f4c1a50359014632d885d00a1050e6348ad902862f32028c6350da201420a1c83309be04740a1858083c3381c15b41dd974a2b6a0eccefd0d75075e2c084de80cb17b403241d394c2252c1e98b910ca1033e25f80ce83a313b44a041cf8876060a098cb3f026107361638ae30e222a143f2411196d23c7432c86a914c2191477881111e0a10fa0e5c22f09b9072601d8aaa82a3054404941c39e4a19620dbcd5504d2119c59a41b595c6273c34241ad8b3205320d2caf700aa318a0d0cee710d10536050814c828339b40f287f1152a0c8c7308140833329c4593418592be10a20c1ca6b03d905067738e6d1dfa39d40708a9516d21aec0a081819dfa2b9478e8f1f1e223c4c4378f05091e0f7a002c00515c505d630288ed101105c642d820282a3235c4fa414f812e0b2a0a0c0a70281053604b82e8828f39d41b88bb6802f03c446b801682571a943f88645025505061748659012d04fe7038500824b3a2c17b411f8cae3c6a088c42d0d6d039e4ec86b681c339ec74840d19cf21aaa05bce791d2102d6271868e8017002c34740a79ea21b12050cf510cc9025e7a8865e804f0d240134011802208ea046c61f0cf9021633381e0810725742984013802602da03dc7a70bcd01e60a68ae280eb152456f4069892e2b6a032c66313e1017e2b68242807f0b5c572403b80521382017c8ad08d100a604984da804b33cc0498c3518d5008649b892e802f0b6c5fc4015906a1c4a002c1d5000a00ec00a8095002e22b459d862a802f00bc0ea80050af60f92002c03b002e1b8c0028015012a22b403d4017800a005401d8adb012a22b459d85bb00c9001600a803b0052075401280210cb6001456089b30b7d00160ea8029004a0c6400a8021066a016432d803b00f21bcc00b8629106e2a5c5728005024a06042ea8aed050a260c44685dd14a22cec126805f0d2601d440e8750804b0efc208802f03aa005400b80291afe2b940b38559007616bc54b8efd1e4a02544498e97007e00ec00a8893012a2b940b381d50ab218a441b8a97005202cc0128bb10bb604940c081ff0baa0a144c18a010bba27dc2998b3b133a11a4404403f95b631fc37183350cb626ec219803f1ea201ec11683f508d20934034812519e61a4c1c8830704fe34fc07884811dce000c041861f0de607ac15d4083848a250431a8e5717fe248c2f5407b844e0b92034cadb0cb608b412686f300d101261b683f718ba09fa01fcabd14dd009601d8015112607541c3840d16422b9407389cd029d008603c831915ca2b6c01f8288802b005401481d500820c04012804900ea0484010407581761c1a010c021005e075400a805f16ae0c0420883fd005201040128049004e273c4e888f280bf00ec0ea802900820c0418c80790de62b940b385590822139454b842107f20e640928529030225dc2ea8aed05aa260c1a783390d9e0a6c196833315d6132c16384850bad008600a81d5007600a4020830100920094010404980f22b9456d803f15b6170c1448183151500fe0598048804f15941a08aeb0659009600a88db157a2b040ec803b01f62b6c371830103aa10440148319152e2b9404a89bb0ab2059c03c8125000a02243798aed10da)) (q (ReplayFast.packedGroup 6 0x355441b8efd1746304c45388ad1d2e381c13787b30aee2cec2808a33145e02ec34a8b130f5e0c4c736885f0ed21d5c0298e1b1a0a34645a180cd0786060c7078e2305ca396409a8242813b3c740f440919dfa3bcc7828f1f03c606b2046c449009d01ee1f288a7041d019647f89cd15062af44da403995c22b7c01c8a9715c500e656f8ad900722b8403288fd008a20dc3ce8b9d0c5218e457187f9137e0dac2bb802f14a60b7455a8881111216a429b8585133e1aba032c03915b22b8c57082d915be20dc3ce8629180607ac04a8a97127a28042bb84e7031e089a027ce6d0c061aa477e82e705b604aa022cab902e100e656f8c69097e0d240328d3f046e09146bf81ff0c3e2b645708629106e00e45728405008a386c2d78e5711262b8c04a80c5011a300c7038add19e615dc205815b1762024c7928941049204fc0e781e50d52013c2bd8bb8809f0d241cb8ad91c0e383c711883715c218a46018577152e17741258931009e2c845f78413028a0f82032cad915c218a441b8ae3152e02540608ad906922b9401c829f0f7e2b843ea809100f62b8c0328ae1012a20dc3d4873101c5019604a8a970c5220dc202815b17621bbc60184e7044e00bc032857b0139030656e83190e222cec3e3409d94922e8a032c16715c20a144748a010e322c345d6403995c22b6456f88370c5200e40838349008a2b7c04e803915b22b844498c5d00ca16bc72b8c69019e34140e882b504920bd409f84491afe05746408d3f1a9204cc0f286a90c3e3a5c31488371aaa3bf45718a97012a0314601824b03d617742bb85711c0e33cc104868d15722ad409188511cc2254454a83230182194c5308c0f0d763b9c77881811e0a06b478c8f111e260874502899f07c1041e56e80c515c5030670d8d5518d2085c09640658c3e292456c8ae1112618a441b88ff157a2a2429289370bca19341ce8b210b92268c4de8aad07aa2efc4a2815480732b645708adf00722b7406087a50f4e139c0328b3b012a2b8a060c03915ba2b645708adf0c5220dc5718a970e221f1a01ccae315b22b8456f8629106e2a5c04a803919e61c440a187c680732b8404a8adf15b2341463480cd018202fc56c8ae1112602747368d0518d2033406080391e4a033c0e882b515be381c34b8e97106e16bc72b8d3f1a92099c09f84490d4a074463480cd1a92099c6aa8d5d15b235fc2c581a702460502060c0391e4a31a40678d0503a20ad40228adf15b2381c34b8ae1012a2a5c04e88931d2e292431488371c3616bc1a48ae50ab2395c77e87a90f4a1e9c59d84e7005e2bbc2f683e515722ad440e8d7f0ede07145ff8169070a04fc5a1899d08920b5c0ba80c108ae28a47738e6d02563c4c4f4853281832b8454b82850b66168c299403995c2025456f8ad90c5220dc01c8143065d00e604e8ae515c20d242258285098a2b64022830b15be025454b8a490c5220dc01c8ae108960a1404a8a97149218a42ac87a90f4a1e9c2778b3b0aee139c0c3822d005e17b451e84bb0c9e0b5408385d512420e14058861a807300e45708095017d00e61cf81870976030408382c7083616cc60181eb0bba15dc1c28983005e175411388e90c3a00e44a1894710d60cb20a1c7a50bd22cea05fcabd0ae21cc204ec34915b22b8456f809d15c502ae3148837012a319a04ec5790af602541f288ad1676309c398404f95b22b8431488370b5e395c6018577009e23fc47d8e970281013e56c883715c218a431c85dd0422013c0e0405995ba2b8451a8a97067d0116571805915b215a404e8add084e0c0441e8ae106922b942ac8adf0c522a5c05580c50ba22b044ba8385029205fc022860f155a280405e80bf058e08ac37783310466050a055cad90ad22b74180883d15c20d2451a85d112ea0c641c280ab072a23f412f87b28287020419340c58c3e0cba055cadd0b9e2b8454b8629067e183c340887f0f65027657183490af215ec56c805915ba20f45708a350efa15a41c28adf0c520c6413788fd10fe16ca02cc34900b2027457140599762016204ecc69019e34140e88d7f17fe12fc22c834902860d6456084271d2e2af457085af1cae3bf456c8adf106e18a454b8e070a0211240c48f25013a187c0ae808d065e34fc3018cf30d52048c7308951152a0c8c0a68a611cda39d204ec14306922b941ac8abd1582109c6bf8adf15c22a5c0c48f251cae31a406784bf08b234140e88bff15b2381c28084490c5220dc1808e97156a2ae42d785591aaa3bf40a48a01012a34fc60180c51a9215dc20d899f0d92357459080bd017e0e441cb86ef1cda31bc4bb8ee7013a2924789821d10a2201441585330f4e27a44f180aa813b04ac3018aab182a2cfc04e833282930a1411d8b48818b2b6441b8ae10c52300c54b84d3098e25844ae887f0aee185c062878b177e1c3c045881d167614cc0a481df0ef1062656c8ae10c5220dc180834915ca126c1a781870312187c379825f07fe177431c879f082607041638b9d16810d665718ae115be2a5c56c8629106e109c1808ae50692050c2ac835906b62b8454b86290cce023c30688cb1042221c5208ba286b702541f288ad167609bc50a864d146628bc5a4888702fd0d6656c883706020d24572844b0936061c12f84ef10450d3e24d8187073d050e1a78ae28247383c2cb8c811aaa) (ReplayFast.packedGroup 6 0x86c5b141c38f52265a0dec1e505e60802005c4ed001505460a884ec829b0534276413b9cae056c73a80e1027605aa0d0c7f104a616bc0d0416b952a05aa09dce57027506c640f87a5059105ae191816a83131fc473a8183952a0606530818882ff0ba456182ca82c3037c071887106f20df41358aaa81a317fc06881ad0c8a396435a85af02c10576083859b0c063a0474183d3079a0f0a0aac2a70d4504ee0aa813d0275056e70d81ec82ab395c5708a610b4e04ee70d81d282732adc099411f83c20be42524021804605145a3401780422b9400b8adf08860552010c349002e15e45718ae50692005c225802115b62b844258ad90cb62174524815d050a28044dd805108d606040ad8172816b047c03f8b5e80d3166c10186450fe22a545b486bb014e0ba404b8133029207e4434858d14c200c615386a31ce9007e54a8b690d76029c17480970266052457b81cb10d1005e5718adf15b2008456d8349039e008456d8ad90bde26ec0bf81c303922b7c00f885d07da18ec63484bf0db231fc00b84e9128202d4703869715c216bc72b8efd1afe048407f865b17fe3a5c3d281b1067214041928cf30526180c0798ee70c8a1ad405382e9012e04cc5b48a951cda1fc200fcadf00420d245728ad90306008456c801f027204ec3a6401f95be008456d834915b2073c57281c902fe0d241c38ad900422b6c0ae8ee706020d9c20481c3149226ec2f78adf0ab231a425f86d918fe005c27489411aaa02d477e82950062185469f8e070f6e1a5c42e83ed0c6a18ec4918d7f024230d407f865b00d22ffc0de8e9712b62ad455c87a50dae1404169834109ce0ccc5148557076e28bc6798e590a2a0b7c0f3801e83072b6c0e7838715b605744dd8559052a185461a80ff10ba196c41b806915721e943d381830dae042438788030d1214ca0e7c57b1869007e5b182a7003d07260108adb15be11f456c41c380422b7c56c8add108a28d43be831914922b6c07f874d0f4a1e9c59d84e70a0e07f439241bd82fe2b640108adb0db20a4c0de8aaa83132da44348f19031107065a181c0803f2edc0888253003d070643881ac83032b7451a818083131aec0a48188837b33cc56389ea835b17fc5db811104a6039a0d0ce59176d063e3298b6e831304ac09182ca8307139c5248adb0bde13fc525418195ba21d413d822a82ff2b64010877082eb3c640a141119cda044200fc6450d6a007a0b8c871176e0042073c645152a039a009c253002505ae60786bb014e0b2c04b81a10291059e35a81618fe2029c009ca9500260b2a073cb6901ce053e0a08133029d05560108adb01fe2b6200fc0a7152a0ba4009cb690266025a008ce7501c22a545b481d9014e0ba404b81330292310c1318868801f007c0078010801b00340094151897e0544067414d833a10cc34d40a19e3e02820a4cf1f0385050e78f859882833c7405041359e3a08fa099cf1d038504b67798f0482573c945e540a79e4a029a091cf250cb9034633480d0822314f4068410788920342071c6690d49037e29e86a4819314f4354402980522e0a062cbdb170502fe0de8544817b06f473140ab97de398a01dc03b0391001e1e8800681270a24573408d889a01aa01dc0170b1d00e65ff80c9027d008601c834900422b6401d8a9b050e2b7a010cae3004200ec01c8349139a02344e68aca811b233c187892e811729fc54e8a7c804300ec56f8349004214742bd803915b21024213830113fe2ed2010cae3069200ec28e8ad90af200e42048adf0432008418789ff050e39b43d48ad310c215ec3d7847d1902198427388a71c0e198c74b831d1aaa24dc5248a2b001220dc6bf8e1b1e4a147c2888efd18d212fc54285df011628cc5178811017e1c2467985471a0a014c0b487571cb20334134845918a6094468c86550f8e03941e1813f0676188c64a81cf0fe21fa4621858d152a3b9c0fa84a506520442045cad906922b7c572803b0a3e0a6c0b388370f5200e4204851b0a3a14242bd80c501162a144e687a90f0e245c3da8c270fda149a045c40501161ea4055408b8116147428482310c26037a045c4e701c6000454c84af18b226544e98160807700ec57140859262233a01dcadf012600e41a48ae515b229242ac804f1536233c1c3830f060231740428e1b06922b9401d85591aaa292456f8d7f012600e463484bf070e3b9c69f823701162b0474b8a9b119e3c94187830d18ba00c41448625017a10146798e0711063414067840b07760ebc06681d11a92396474082671aba04fc0d3808c811700e41a48ae515b2022c1ae844316a1022e54d88cf061e0f92042c62515b9013e560808506ba2d442258afa8077292456c8adf106e35fc0498039069231a425f83370b620cd429689db0f3a215c13a8045156a320474b8a9b012a222c45389cf10e60d1c1c384091e4a34fc72c840f0aae28a41ce8e1b048a08dc703821f19e603dc4de840b0e7e05ac5ff85a9027e092c2248679192e3b9c01d8aab009e3a04741849100a6259c4b5808b06a5031601c834915ca2b6456e8319018a1e9c221842e818b124c1028661153610ba060c7270935024e1a4857b15b2024c56f857915c628d423b83e5139e22b4137409395c60d242bc8f25007215ec56c8a491afe2b7c19b8c69097e33cc04984e912822ffc22c8c351902)))) (q (q (ReplayFast.packedGroup 6 0x25a456e804101b6266a01bcae70ada15cc572844b0ab20c54181849f096e28d453b823d0de6279c0d68081120a082c193400f95ca2b9c225855915c2001c18a830308320d2c5e1834d09de022406085130a722b8c01b8add0e2228d41af883508c624cc14e83dd0472091c3c2869d10c22b6c01e800f024e02bc03380cb14f500963d48abf122200942bc8ae3139a095a012c7a915ca2afc4888451000e135c57083150606190c56d802515c2001c55f83030f5207344c789c5133619cc1408214804b2b740c68ae3071e10da003cae1000a2b94003874b157a2b045738ae300962b6c4dd8013009e0094039404f95b626ec002885d15c6292420c8ad500da02ec39982c30b0e05cc4d5832b0425012e5738419071e2c84042802598ba1154598401395b6292450d89d1139e076c0fa400b95ce16942c88b20800f381c03e80a100ea2b740208cf3000a2b8c1f288a7115a2cec1878b511d2e3b9c5248efd1c362b8420c8e591a0a35fc0058e0700fa028403a8cf315ba001457183e5114e22b459d8ae10832341445c85a5016639b469f8013121a32040ce800680272b8c5a88ae707ca0c3c5708c2b114e22b459d8d0518d6033c0038c8110ba012a005cadb18fe1334383890d160a009418f82651aaa02ec3358c6b01e201845fb81a715d621c400589e7165a2c3a003c265029a2b9c5718b510ade15d41f288a7115a2cec3d78e971dce292470d8e5915c2381c6bf873f17fe00e45a1804f00f6297450a8d5505ae198442f87b717ee069c5198a2f10e2001c02983710025013e1328ee715c63bf470d8e5915c2381c63580190076080c43881070c8a02d409e8137034212440b58a9514c22da473a81d9176e066402740b598861fa40684075800a2b8c1f288a7115a2cec3d78b511d2e3b9c5248efd1c3639646828d7f0b7a295441a85f90e222c4436380150f76141c6aa86e710be2b6c640817918d622e4219819d029a34fc2ee83a703c606dc5498a8d13be01d433780390f023c4c0e040a180fa2b9c57080a115ca01f4570803515c502864c08a9b07e1013e7738ae31dfa2b9470d8e0705e215fc0ad8e7514c221a405082cb012e05d405a8142806b2b9c0908adb071e22a4524844b0ab215e4221830b01660a8c5e181d7009e14d429c80e115ba0bb41618089031a133c01a40e1906a1bf423189c5104605e428340db898a279c56e804110ba10643898c05063e0d540308b2d0e4e098203ecae3150a1ea45728ae1083227340ea80090f5e16dc418804716a21c5407c88a7115a2bac1958a33145e279416282c300a601b40c8807d016602ec2d08ada80fb15bc2ba8ae113ce1ea4571841f0a8e33cc56e841915ca2d440df8e971cda3b9c61580a500fa001468284ed0f5e3bf45728e1b1cb22b841df8e071afe0a64145831f105234fc4f682411902215c39f869f04ca35545ff815d03921edc3228e75037a03840c1407d80fa147c0ac80db01ca0dbc07685c680fb2b6c21881c3086a018459682e304520aac03e4191950a191c5994159950a1ea452e8479106e19fc38487c680db10640028ad50bc608042824047800a2b8c4e685b703aa15e410a82ed01d20b1c16181cd008e13140208005139a16dc3d487af001207545248287122222a4222808b02b228cc059838f03221c9c160806d08e6317c11282310541011e56a8255008e080605d82310b0d07f67038e1b1a0a033c0e88bff168635540de81e7078207820facadb10ba07720f6c3851292227a0f5ca4906ae0d443e48a90838f2b8c38887f6835f26f44d882fa82cf17bc0b383a080b31a9c02c419b95ce1ea455e89730e7a11720cbc19b032e1f420d6c28d15cd06863f882b10341063e63f8adb1aaa2edc1e786a282db211c2fa407d95ca057c4c9824f00fa06ba033cae510da019c0af88f882cf21943fa876e82c708342f0414f838e089a03bc3a500ed051e6aa8d0515ba33c40e9826507b100f608a803c80ff2b845718ee70aae2a5c5b486bb014e0ba404b81331e2621bc49189e1070a153a026ce1b10e23bf4572815512a22a545b486bb014e0ba404b8133029201fc0c7403d807a0d94026411182da182a073cadb190222e42d6409d95ee027206fce570c0602dc08380e6816f395c30188711cae2b843f880b7028e068a009cee70b3619145a18871029d002e6828265033a05340f58bff05a6002c2058501035a058c1698d050c0606b40888023028a19145bd86b50b5a029c0aa801280ab03440118d0501a20dc40a2805516f6037c2d686450042059a0f0c0cf1a0a25b40f0414f9dfa3b9c57186030fe2001c54a822f16d22bdc0ec814e800f041c77e8ae5034203445db816b0a7e39d40038a60823b341408e82b683bf077c0d341eb818a00a4538883317c107a633986750501078e640819d1a0a0e9c0f0c2bd11862c2a08ecd0504ca01ac4b2811c83bf03c44198b0a8063180c3f88a9516d21aec05382e9012e04cc0a481f910d229845e68030803f21c419d87f1003d02fe19e8226804317fc01080be82ab2edc010815483a706746828add19e216f41328b0a839f16bc4a840f198fe03c41bb8ada8263386c1ec88710261072e24881a480632d8c018413182b62edc01181450261072669f8d550f6e386c56f81a710e207220decbff037907265db837906fa0514135815b176e) (q (ReplayFast.packedGroup 6 0x7bc11a850112aa037a001c001000e003462b8095000a341467982650b5e15d42b7874b1c36067477e8e97077e381c6bf81d117fe14045a1806d1c0e35fc002819d1a0a07445ff8b43077e14046aa8cf30aea1d2c572855905860edc1dc810f03fe000c438805505ca309a036ce570b360b5c3f8816b14c239d40e4406781e625443228a95006f1ad45b480a7026600da02bc2651a7e386c6bf81c900ae003a02fc2651afe017a031c30f00022af41f28ae280bf080c16b8057866e31aa02ac04111723bf457284111c0e00146bf8c6b006a26b402a4053800e003420880bb07ee1d2c0008ae307ca2c4404a8153029d013e3a58adb18ae292474b85f317fa013c1638a89038d013e6798ae3000a341464082650e9629242f984110082026c3d487af001223fc2d785751c36067456d88b915ca3bf41df8e071afe0f9407c8095139a09740458153146635540e881590f022ffc63580350d3e2d0c0f180e3034e21c42ff87f1152a0c8c35a803f1cea29846078133024600cc0958f191dce21a201fcc6b015634fc023403d85aa1f3c4e0400b801a2b6c56e800700022b9405d800b0e962b8c56e83e5162202540a9814e801720d4524855908220fdc1ce800b0b4a01cc4de87a9157a23fc20b83cb0f7a21342878a3710c2221c260810c800300f4027803d000a2b94006830b0822001c2bc844b0ab20ffc1fb84ef04aa26f405c8adb10ba2f7438380891432288400081dd15c600fc0b4846116261e22027cae70f522f7456d80b3009d00f6006830b082202ec01e83f6809f0034208830b07ee00f6003857915ce1ea43a582f715c500de04b803385d21d2c1654025800a34146798c7f04ca067456e8d7f009d003e132803b10e200da006c00d15822d44571400d801a048456d8025001e2b9a012c12115821ea456d800d15c610dc007c579037100360068ac116a22b8a006c00715c602547738e07077e35fc002812115b622e4640889318d634140a6802519e600a45ff8501001a395c572800f006600f40f285af1c3621c45a180c9158222a40598a49098a0104573844b1dfa104418582a30af203a4200832d1cda2bec2118a470fe234fc01a8b7b05de0bc435a815b1cea0c845b4814102fe025c0ba8869024a19440238d550cf60402025c9b111f622a4524832d0f1a291c1c2822b0c4e0b52012c00715ca003c41a802515c500de5db8155004600da023ce1b1c0e00146828d7f023a047a01eccf3000a341463580cd117235fc01d8d3e806f05145fa403581663c44789848f06de035414b828b13d900ce0038add15ca003c41a8ae3004b22a45248ac115ce025437e89d1138e15e45dc839e801f2b8c0078007001a2afc4e68a49115228b451787a90f5e023c4838a890012022c13e87c2801f2b8c0038add157e00344c7867312d21ea43d789c5120e1ea455f88f515ba1c44366885f106a2a2418b89b1011602fc4088757053a18b451c8a3b0f860f6c443839b1102067c1158567022100360068ac116a22b8a006c00d0606001c572800f15ce112c012899b007a0edc3a5818b05d6187c0198ada804b2b940078ae708962b7441a802515822b9456e8835006a003c0068add15fa027c41a8047006e2b8a023c00d15ca003c5738add013e20d42258559062a001c2758bc315f602245718747126615841d883b704f228d4259827302ee0a443eb820700cd00d62218822804b2b6c42e8671048e0fbc57d400f801a2b9426b83150606001c3d48abf120e11440078ae30c862b6c01286730cea167c02b838f0319003e56e800f042900360258ae5001a001c01a803d0e96011c1758ada80972b045a88ae2807b0d2c01e404795ca00d4573800d000e0e3c2bc803c8067001c5728ae7071e00f42258559083200cc184831106e6129c25a86f302ca10940c5891306de0eec40b8047104500ce573800715ca0e3c01e85730896156402f80410832266c5748a2505860edc1d683b90e4e026440b81ff0de6208c05780330cce034c06b891d05160464065815f08f602a4037826d0789011e05d866701ad00f6573844b17860d341db8373133500d655f8046804b2afc5948007102e0ee4185899a801b0034571400f958207a44c7400d801e2b04572800d0069003e5608b50801b2b743888007152e20d420c87a9157e0a1c53c898f0b12241c3d789c504722b6c05d867311ea1b3442f832f0a56227449489271256088c0b68add0972268451c81f709422bcc2b3860b02360364021893b0eb61d740b18874800f001c012830115c2106401e804115c62db456d800f15ca012c006874b0e0e02ec335866d07fa141c013404f9aaa077a025c301083201045718b6d15b621743d48abd139a301401383fc807b0094003830116da2b6c56e828f15c22b94006874b15c62b740078acf00860094003830116da2b6c1478ae715c2106400a87070f4a02ec0ed8c2b139e009a006cae7071a0c0420c87b9001a2aec05c81ff01250096571800f15822d42007c00715ca2b8418a8303007a001c5728ae1062a0c0c20c802515ce1564225800f0e9615cc2b6804b15c2001c0128ae3001e1d2c41a8afd013e0f1c01b8ada80972b7402084c513362894175836106c62b6c1c7831b0b8a1bcc227809900ee13441d48270807b018c56d803d15ce096c2bc834c807b21742218abd0386) (ReplayFast.packedGroup 6 0x133c00d8ae1012a2a5c524804b138e02c42f687ba8037030c00d8963070a22ec0588ac508e60e5a00dcae10c1e00f4313811502260e02005c00115c60e2c1c380ac8007001400083bf1afe2b740018121051e3a5c5738b57072a0e1c0058ee7000a000c0908e9700022b741478ae7070e2b842d78e571cda381c1df8d7f1a0a33c413b85bd13ea13b41ca8ae314922a5c01180c517fe14042cd864500a231ac42e855d160a3bf45ab8e1b02ce35541e18871016e2a545b481d9003600145248003160a2b74000828f15ce04841ca885d0aba0e1c57081670742157c5ab8a9102d202cc17d804f01fa04143cc8250803731fc0c78e75039602742c6801b0039002e56e8ae1149221742ae8b051dfa16bc72b8e6d1a0a33c413b85bd13ea381c0b381d117fe14042cd8d0519e209dc56e85bd13ea07445ff8ae10b5e395c5248e1b15c63b9c54b864500460f0c00f4003807e000c57387a9157a0bdc5714003807e00041ca8add15c63b9c5678a350e222a5c14e81b500923a5c5ab83871cda002c55e804f00a200fc63580031aaa381c6bf80051a0a33c413b8add0b7a27d42768c8104ca03145ff88350ba22b6c45c89551cae180c01f8711146a1f5c0d183bf0a02166c32280e70099002e7738add15b600fc0028ae3159e28d414e80491d2e20d42e887110fae068c00083871cae381c1df8d7f1a0a33c413b85bd13ea13b46408265018a2ffc2808e6d0b3619141c28b57152e06d41ca88b91c3617e46aa814703a602dc54a800b15c6273410a400b80a6355456e8711106a28d43eb8cf104ca16f470d8e0716760c646358efd0b1a002c5b48e7503b20692029c6c71046217c3ab868302962c4c1578227116a17640bd87d108721534111885480a32b3c56e883500b1013e55c8ab515ba20d45718711146a104414e877f152e06d456780431492287425c86cb058e189c46a8c03029e202c3a08aee80932b8c3888a35152e06d40008395106a2b0422289d1138e1eec412885f0efe1e0c5718a970e2220d445586b30736202a01fc00115c20e2c01f80ad15c500fe57083870001009e34382a4804733c46828265019a32046358b050ad201440f940219c3604fc34f8bff00462dec062400d864239b473a400b9aaa381c0988d3e800f3c4478989c90069000e0ab88570f3a2b74567873b0296053a000c00115ce2af43d4800705ee2b8a000cae5000a003420880070ab2000c000874b157a00841fb8b2107fe1ccc56d89bd09d607ac022400180063bf4000800b004e33cc01f404595b6217452485ef03ea05cc5068a1b0a8500fe0028d0500021c1c64082650082003456d8c571c36381c6bf8c51033a07445ff8b43077e140405988b91aaa208442f885108223a5c0038ae31dce0f942d288a7115a15bc2ba8a5d167639b46358b7918be16bc0f1883909f2018418281a702c2045c58788710c8a090401f85ff0311009e000883510461e943d384e707ca2b8a005cadd106a208c3d287a709ce0f94571400395ca003420880bb0016000c3a5804880433174039845504fd000e001804500420104005866d0cd602ec77e8001001a104474b800715c63b9c28385b707ee0ff4013866d0cd6141c6798041000a196c63580cf10ba02ec1df8e071a0a35fc70d8a4905a20d0c2b281b102ae1a545758c37063e0744237809b065a03bc0308bff077207bc01680250a02395c587860310e2063c2d78066808b000c336866b000e005459d8ae3152e1102010c0030cda19ac0038add002a2cec56e8ae3152e2b3c51a80dd0539006652485ef01d5002e00180bb000200342088007157a1cf42db83fd137a02ec42e8abd0f5220a427c80ef051e2b740208299102611bc47f873d0cd62b8c1478add00822a2455e87a9000a21745248b0517260d0c1dc8ae1157a17cc23a81ed05a9000e572800100060c3c039830d060e115403180890e960f94571400395c6003456d8c571902002c2088e6d000e000405d83f707fa108c027805319e61d2c0208a4915ca3a5c54b83e5012a054c59d87af0006115c2298455093a28ac5fe809b1dce28bc519801910ae055c0228a811052065415c862108de0ee416a4019812a001468282650b5e15d42b7874b1c36067477e83bf1c0e35fc0e88bff0a022d0c00c85750e960ee40108731184d00867038d7f000a067468281d117fe2d0c1df85011aaa22e4635805500ba21c200cce570b360b5c3f8816b14c239d40e440039dce0014006841101760fdc3a58001000e2b6c62b809507ca054c59d87af190234140a6800b1cda0ff4211804f00a633cc2d789bd0aea15bc5248e1b11723bf474b83bf1c0e35fc0018aeb09922fdc135890102f619840c28c6b00522ffc2808b430032215c0228829186e20e40898115022e046c587824103f619dc4aa887101a1006670d8e071afe2b6c45c8c81000a34140a68c6b00522ffc5a183bf0a0209940ce8efd1aaa078c0b081a710e201b47038d7f11720014682814d18d600a45ff8b43077e14041328efd003202d469f813d0956023408e8021017a1fc473a825902d501b672b82d70276163441981f901bd000e679800d082239b41fe842307ee15d43a5804118ae386c0028d05029a22e477e8ae500023a5c00383bf1c0e35fc5fe809b00060cdc42b8c6b006a20a461b802908de044c1b78bff0772))) (q (q (ReplayFast.packedGroup 6 0xc7c602873d0106204c2db82d4800f00040038ae7123602b4571400780020e1c570800d000e0064571400795c60014006879d0002001c560838715c216bc72b8e6d072a104474b8abd0e963bf457280030082055c54b809507d2003c42b8a4915222e4c371872d0fea05bc1d0400f9dce001463580cf0f3a104445c800b000601047038d051afe32041d3800f000a341463583a719022a5c0a880cf0f3a02cc20888b90016000c70d83bf1c0e35fc7888f1303f221bc247848d140a031449a836f00422ffc27c859b168616d469f864503ce004401d83d6801f2a5c0a88e1b1a7e0fa401d873f007221c45ff860300ce003c5db828319e5006604a89da801b2b8c0068001000e2b041c383951d2e2af477e8ae50016000c0028e1b077e381c00e8ee7070e2b846aa85af1cae39b46828d7f01fe32040ce81d117fe14045a1859b0c8a0064679826505ae1fc454a8b690d76029c0198097026605247888f1303f221bc434848f161601c449a8bc0803b2b8404a8a97000a29243d287a7103a207c59d84e7005e17b412681c50d4e1e2a00cc38715c22a5c31482ba801b0004003838715c216bc736839518d600347038d7f000a341406781d11aaa00041c38e57037a1edc69f400d8fe22b8c7368e5715c216bc70383bf1afe00146828c6b019e07445ff85010b362b0474b8a9506462b8404a8d7f000a341463580cf03a22ffc6aa85af1cae2b0474b8abd0e963bf4572800b14923b9c5b486bb014e00cc04b8133001a1e943d3881d103e2cec27385ed049a2bd403f82b309e20ab2006ce07077e14042cd8645000a31ac06780b30822002c0018d051afe3c44789848f091a281459f836f09f2035c69f80870f6e0cbc5558cf3019a00c2003c007000200741c38ae10b5e395c73680b308223a5c77e88b90016000c0028a491c360efc7038d051afe1e7442b85f9066e30dc67980f718d6046c089812f09da07ec3f48bf30d3e03142cd8bff1686079c3f8800d070e2b840328ae2801b05ac5308e75176e21c44aa8c81170e152c00c400780020e1c1ca800700462b8a003cae3003e000400e838715c22d5c05984111d2e3bf4572800b000602541f2830f115a030c1fc8b3b0856001c77380011cda0e1c72b8ae10b5e381c1df8d7f000a341463580cf03a22ffc280859b0166104445c800b00060104322800d0d6a035403080a701de00cc640809703fa04e2011cae10016000c0208a49004e02541f28343115a19843d9401f95ca1564000801d070e0e545ab8ae30f521ebc0048003149217cc5708a89016610440058041139a02541f280f90b6e22b45f88a2f14660fe416382b90b6611b401e84bd0532031c07680e509461582006ce07077e35fc0028d05019e07445ff85010b36191470d8b431aaa002c001831f1a7e32041d3803b00d60b5c43881550fe239d40068180803b002c5a88ae280372b6c1c38ae10ea619b400c400b80162b9c000891b015a2b8a005c01b000613140208005000200742088b570722061c07482ed06160cb401f8001003a0c2c00184c500821044196818707222d5c572801b15c2001452480b305f6002c6408b050bde1b8c081812907321bcc118842505fd002e01180b300060bb40748001030e104400d83950016131402087a9157a007c40d8029063e3202014c0051a0a05340ce8001003a2d5c001850d03662af43d480b30616030c45c801b15c216bc572844b098a061c0c984d51cda010420880e91d2e3bf472b800b19e6386c1df8e071afe31ac40d803500520a645ff88291a7e015c2808b4300be215c0e7800d1cea166c6aa832314c2011c35a8c0f0ca20bf409681751e3204d40198ee7057d008e000801d16ae02cc0d7830b01862b942258003098a061c0c984d505da0b1c0208411065a03a474b801b15c20e5472b800b1492008c5078a1d14420dfc02586290055012e0028d05029a02cc45c80010b5e39b45ab84111dfa2b941ca8cf30006010470d83bf1c0e35fc635881b006a00a414c8bff1a7e14045a1800f0b36080c0e7800d1cea0c8c53086b5181e02440a082fd0066194404b804702ea3554434879d16123ba454b85cc80472b8400083951cae008c0138ae280470014682814d033a02cc45c80010b5e39b45ab84111dfa2b9467980030082386c1df8e071afe31ac40d803500520a6414b8bff1a7e015c2808b4300be073c0068e750b360c8c53086b5181e024417e8651008e008c6aa403f95b6217401f8ae5089613140c984d5014a10c421a82cf055100fe17d80bb0e0a1ce2015cae115c62a5c05185b2804f2b8454b80950fbe009c35387b3115a06aa011c79d149d007e5708a89004e086200ec01d07d6000200ec41115c6000c2628041065a2ba4002812115b6000400d8ae1016608840058a49152e012c0c383e3046a206c0f8836f053208a406b810b0e52021c2f888610a05006e1c380008017002c5708003098a010400280011206006c42e812117261b8c0cd874508222d5c1c98391030e0c2c0848ae5065a08c422583970e7213ec09482fb09aa00ac08180a500b5006e000800b15c2240c00d80ad15c5006e56d800b15c22b8c54b8711146a00044818003098a01040028a4908222d5c1c98391030e03a4176827d061602cc15489fb0bae0cb41668ae508ae28744e88a1f06fe0b841c18b1b0556) (ReplayFast.packedGroup 4 0x36572855900022d5c001800b000e2b6c002870708220c04020812101760fe40f58341093a0cb2005cae300020e1c570800715b600145248b05072a2b7442e855d074226ec5488ae50ab204845ab8003060210445678a97146a1c44021800907f202ec399817300f22e02004c003000a07ac1a084570bee12e2003c00116ae000c07d8ac1000e2b940008b5700060e441c980c115ba00045ab800301f60e1c5708ae3159e28d4024829c800f2d445714003801e0014003800100062b6c5248b870035000e0068c6b1dfa00445718001000e2b6c736800502420e1c72b8ae10b5e381c1df8d7f18fe067468281d117fe14042cd800916ae3bf474b800b00062b6c4dd8013012a2a5c70d8c7f033a34140e88bff168635542f78a49160a2a4442e8ee7008a0d14322881f1032076c07a81a912da07840cb82d7034e1fec0b840119c0e0efc6bf8005000e31fc0ce8d0503a22ffc2808c6b0012000456d8121070e2b8473684111d2e17bc5248b051522217400580030082386c38380bb0cda03ac11887a5037601cc00a831f186e1594012806115d60cb40168ee7161e037a007c00115ce246c0568ae2801b2b6c42e8a4901fe196c0be4009800200140038adb070e2b841ca841110ba2e4c001804114921ea455e85f317ba14bc0048a890f5e)) (q (ReplayFast.packedGroup 2 0x2b941c88393000631ac00580c10ab200140038adb02423a5c63f819d0dc616bc72b8e6d077e381c6828d7f149202542668d5503a22ffc280800f000a21745c980410242000c1808411146a1c443a280090e5a12a41fc400f99e6009430182d30fe22a54773859b1dfa2b940028d051afe191403484c3006d) (ReplayFast.packedGroup 1 0x2b7c00b800100062b9c48d80ad15c5000e0038001070e0e540018ae315b630d400e80fe80072b8c000838715c22a5c0068abd16ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000809000080084000000000000000010084020000490000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000809000080084000000000000000010084020000490000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000809000080084000000000000000010084020000490000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 58, 77, 86, 91, 100, 170, 175, 187, 204, 207, 215, 230, 235] 0x84000809000080084000000000000000010084020000490000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
