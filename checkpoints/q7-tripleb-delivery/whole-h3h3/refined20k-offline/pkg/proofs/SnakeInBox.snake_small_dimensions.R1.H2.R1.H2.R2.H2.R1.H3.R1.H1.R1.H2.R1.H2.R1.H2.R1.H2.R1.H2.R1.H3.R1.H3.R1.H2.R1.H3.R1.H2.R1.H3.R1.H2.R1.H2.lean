import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b9)) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c29843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21642b819) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe1642b847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467891)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x79072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e324638c3)) (.fork (leaf 0xce19431843) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4780f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde1ac3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b45588d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1d42c855) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0xd219431845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x1aa15429845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc21742a81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1941a825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5589b)) (.fork (leaf 0xbe15c29847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ce38c63867)) (.fork (leaf 0x106a0b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12620c09803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10616f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea39452865)) (.fork (leaf 0xf21dc33857) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f821) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1942a845)) (.fork (leaf 0x15e2b45588b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21642b855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61bc35863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x63e)) (leaf 0x1622bc48831)) (.fork (leaf 0xea1742a853) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644a889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21642a819) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba13425845) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1642b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3a473867)) (.fork (leaf 0xee19c2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1d21c434867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619431823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(finish h)⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x10f1b3)) (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1b62744d81b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15626c45883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d85d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61b435863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e334658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc39853) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1742c855) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21d432855) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1a433827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ae15c29817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c434831) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2d44a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc39857) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c66891)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c821) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21642b819) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3783f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0xf61bc3582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c4578ad) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bd)) (leaf 0x1822c457831)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439855) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b21642b819) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239464869)) (.fork (leaf 0x2022043c861) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa213425845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc33837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x13a2544681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0x1aa1742a845) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xea1942a835) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678af)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda14426845) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ae15c29847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619c31823) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224446889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021c437851) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5388f) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d452895)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc2b837) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5702e)) (.fork (leaf 0x17627c4d81b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e27c4888f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde19c27847)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1d436865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10f195) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0xea15429845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1d439835) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642a849) (leaf 0xce595242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1d1)) (.fork (leaf 0xf21a433829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2844f81f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619431843) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21dc39857) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x114a27)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba15426845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21642b855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61b43584b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e821) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0x12789e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc31853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xb215422815) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394718c5)) (.fork (leaf 0xf21d42a835) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19631461883)) (.fork (leaf 0xfa1742681d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x131832))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xda1ac1682b)) (.fork (leaf 0x10d1a7) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469853)) (.fork (leaf 0x1d21e434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2c45782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea2d452835)) (.fork (leaf 0xb215c29847) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1cc33857) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca33462845)) (.fork (leaf 0xd619c32863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642b849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f87d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x115197) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bb)) (leaf 0x1822c457891)) (.fork (leaf 0xe615c29813) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x202384688a1)) (.fork (leaf 0xf21d439865) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da374688cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21e42c857) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f841) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61ac2582b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45a899)) (.fork (leaf 0xee17c2c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234467851)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0x11a804))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1b435863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xd219431825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc31853) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2fc578a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0xea15429815) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161bf)) (.fork (leaf 0xc21742681d) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3946686d)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c437869) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21dc33837) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1021842e859) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744680d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c2a819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3184b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1541a815)) (.fork (leaf 0x16629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1a432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1742a853) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346284d)) (.fork (leaf 0xd219c31847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xee1642b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c63867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21a433849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4d897) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1c61ac32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d459835)) (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ce19c23827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d83d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb212422809) (leaf 0x420740c815)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xea1642a845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf21d432835) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x10f1ed)) (.fork (leaf 0x15226444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee39c63867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea2f45a835)) (.fork (leaf 0xbe1642b853) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x72064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e27c4788b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21842c857) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a473869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac2582b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x114197) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622bc56891) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bf)) (leaf 0x1e22c457891)) (.fork (leaf 0xb215429845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722644a889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21642a849) (leaf 0x121892))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x20220438841) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d454839)) (.fork (leaf 0xb215c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619431843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e634c59873)) (.fork (leaf 0x11518f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0x1aa1742a815) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5)) (.fork (leaf 0x1762744d81b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe15c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b899)) (.fork (leaf 0x1da1b43584d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19431825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xba1642a815) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c6584f)) (.fork (leaf 0xd219c23827) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b43582d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac33863) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c45788f) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842c851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642b849) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3785f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61bc3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1662ac51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1b432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0xaa14c22815) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1a433863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1161f7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742a84d) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b235c63857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11620c05803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619431823) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61cc35863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39462865)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d88b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462895)) (.fork (leaf 0xf61b43582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0xd219422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61dc39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da394568a5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1642a845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432855) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b62744d893) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1131a7) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61d439853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1642b853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7506a)) (.fork (leaf 0x1422744d895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca35462845)) (.fork (leaf 0xe619c32863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5582b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043f879) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x1622bc56831) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc459c42cf967613fc283806b0a7e05da12fc37f04bd0b060c7881f0f021dea15fcb41103e0aee5748aca85672cbc16a808301f90abe16a82c685572cd43cb87ea855311cc2378176854f1eb412c42a590f221f45a6429f95a22d0214dcb2f011e0b5407e4297942628540af42959682207c5fd815f14262b4a144c4bf0c0109be4cd826e84f327444e58b4c823f047c4c1826f933e05fa130cb350fde095c59e84d10b86163a12fc37d02b509663cb8a150ef5095e59a87f517e61fba12ac641014a09f2128c6410bed093e45c8a73146d09362fb8249880610040ad4247850e2e5c141411f967225fc08f8982848b1e5c31f8b3c84870ffc1fe815a84630f5c1ee8176845b3fe480441c9839238e2112c1c91c6d088e0e48e3484430724719421f839238c20cfc19f1a9d08760cf8d4c8437067c6a54219833e352210bc19f1a8d06360c68d40842b063469f4213831a34f2108c18d1a75083e0c68d38835f06bc691420d835e3482105c1af1a3d08260d78d1c840f06bc68d42018016344a0ffc1c1197907f60e08cba83f7070465c41f9838232da0fbc0bd193506de0db8c8a83e706dc64441bd837a31f20e1c1bd18f5069663681c3034a317a0f4c1c318b50796596879a83c72cb437c41e1868e22fc59d41db967a2c1c46a8a6083b30de42c741d7966a1fd45f087f283ab1e543f941cd8eba1d7c5a641cb9c9a235c72741c99c5a000471741bf875e00bc1db41bb96661f345ec87ca8363324c64a80958dde025459c41af9a2e063c68c418d9a6a34dc0c5c18b0f32063459e418b83162cd20d4cd25171e349a0d1cd511aa606860dd81c916661ecc59a419f9a86064c6a241079a06340466a8b8719ad030667581068017002c67e8ceb033a002c0d681c119fa03046568cbd199a002c0e080bd19fa030467f8ce319ca335466b8cc91976072c655419d970a3302060cceb19462de4652400b839a03040e08cbf035a32c40df8ca1036e32440d0819f034606a40d7819d0016401c8028c208017002c617419d833a30f20d7c1af188d06a60d48c548347068c632419f833e31d20d0c1b1190503060e081ad017a06dc0de8cd3197a32b46578ca5193a322c63e81d5034a068462e8c5f18b231340608c4a83ab31b4634874e839b07040d680bd19ce33a466a8cd7038a333465e8caf0397326c6498b711929071666b8cd5170233020e1c1c31892060c62541c3834231320e0ccb3032232d20d6c0bd037e327a05ec1c1038606b40d281a118de31c46348c5d18be316462680bd1895070e0de8c7e838306dc64641bf837e06f40d88c80837f06dc64741bd98ee000c63c41b7990a061464341b1833e06b4639419f8346067c63141a38352068c62941a9835e06a462241af835e06c48029003183d06c60058c2c835f067461d41ad833e0694630419f8346067c62841a38352068c62141a9835206b48019001183906b60058c2a8353067461c41a5833e0684627419f8346067c62041a3834606948008fff183506960058c288347067461b41a1833e30fc0d081a31ffa3fec60b41a3801630920d0c19d1865067e0cf81a11ffe3ff460c41a18016309a0cfcc35033b2cac618400b964e308a004c00917ae002a0cdc00917aa002a0ccc00917a6002a0cbc00917a2002a0cac0091792002a003c0091756002a002c00516ba001a0c9c00516b6001a0c8c00516b2001a001c00516ae001a000c00116aa000a0c7c00116a6000a0c2c00116a2000a0c1c001169e000a0bfcb2d16522d220bbcb2b164e2d1a0afcb29165a2d120adcb2716562d0a0accb230015055e58f800a82ab2c4c00541539566002a0a0cab1001504fe557800a827b280c00541399402002a09bc9ff001504d64fe800a826727ec005412591ca001a091c8e3000d04864708006823f237c003411d91ba001a08dc8db000d045e46c8006822b228c00141139136000a088c8970015043e3d48006821b1e8c003410b8f42001a084c777000504163ba800281eb1dcc00140f38ee2000a078c70d000d03be385800681db1c2400340eb8e0a001a074c703000d039e380800681c71bfc00340df8dc6000a06ec6df0005036e36e800281b31b6400340d38dae001a067c6d3000d0336367800681871aa400140c18d46000a05ec6a1000502ee003869f000902e6003869d000902de003869b000902d60038699000902ce0038697000902c60038695000902be0018693000102b60018691000102ae001868f0001028e001868d00010286001868b0001027625c800881370dbc002409786da0012043c36b000902061b4800480f70d9c002407986ca001203bc361000901d6194800080e70c94000407186320022037c1a5000901b60d1800480d7067c002406983360012033c199000901960cb800480c7055c000406182a6000202fc0bd0009017605d800480b702e40024059816e001202bc0b500090156059800480a702bc002404f815a001201ec0ab000900ce0378004806301b4002402f80d20012016c067000900ae03280048053018c002402780be0012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2ce2219c433167110de21b8b388977065425d4435886a2ce2291c1930f5514860c2807c81ef03dc59740f981f22cba07dc0fb165d03fe07f8b2e806b060c01a4375800a0dd2283c5071675140e2818b3a8a0b141459d451f8a5e2cf228ec5371679146e29a8b3c8a3314cc59e41a78326069a28bc1ed166507c60f88b328a2b161c59f45138b162cfa288c589167d07960c581e48a1f063c3bd4323800e0c8a286c58f167d142651d8b3a8a031f2c59944fd8f9a2cca27bc7c7166513be51e8b3a89db2b345a044eb95a22d02274cac9168113965198b3a89c72b4c5a044ab959e2d021f1cacb1681082e2fc8b4083f7002433d41bd96762a441f1839a818f082c0638d0b1a1a340c6808107037a031c6858d011a061d520decb2f026233ac6788cdb037a067639b8cc0818f12ac0fd8ceb033a07ec67584e30956031c0de8cdd198607e422081b103e6070c22781e918ae2d8c62c44e383f633ac2558b2f19ae336c06381bc833b335466d819d0379031e0638cc083d707ac599438187020e0c0ad44b99b0e1ffc6c442f385e62cea25bc9ef11d624b225ac4c902b512ce00486650cf5075659a87f703a912c659a825702161fec0bf44af935a26d45a6444f889e31aa0fdc1fb19e90c461888fcc895b0c447e544ab83f633da0d8c1b1192d11062208ca68067010c01983b089470a3c1468177067e0efc1db44958fda2cd2247c269172209b2246ce9f07be3a82244cef113423bca040c3af01020ec223ec809047e05fc23ac00502ed11c670983031c2111ae6f18dbf1b8d117674f893b1d41116e4ea89cf06f20eba22cc00107ea109a22bcaa70b862cf2229c35d0a6d11461db8b61076508062e081fd8b1a2eec2c241f796760d0c31284fe838b1bb43788101965e04045b080fc83830a2c14241af83720b4c16441ad85b20b120d4c1b90589067e59980d505c607aa0c6c48d13422ce20bacb3b098a166c27f41738a622cf206ac17302ea2cca060c95b12ae057a05ec47108da2d2a005c1a908a2067c0c681b71a6606bc0fe81f7001602f40d681c11a26340468a8cc1038a03046608d031a02324c64a80d50e7e2cba060cc9b195e03046818ca50e95030665e8cab1976333c67180c119f107de0fb8cc90402041c66f41fd8402041c0fe8ce319f6002c68a4451834635720d4cd711ade11446af81a91ac111460db8d2f042a0874106c1a31ab506de106845103f633ec0db81fd19c9114668881fb19ea33ac6878d03171234020fdc1b719c2337c0e281bd834a33120dbc1a503ee332a0d2c1fb08a2114c0db81bd089e0692229c1b1193111462208ca8889f319c3608c68889b387c0038e208897396c0028e5c888f39a447a8e6a888b3cac4fa8f2c881f11142078b3b1f3a2a547cf444596663e742d88f9e881f3e741c48f9e86230c447e483e31f8d0c4659d83111f92103c7e3431186222d02221cfe903363faa0ffcff100123fca0fec1f7199e07fc22081ad195907de0fe8443036207da221c441195506c664981b1165e024464a41cb9c9e072c59e835f1c99110665180a9194910fe59c83f5066e10da21ec17f087706440bb442786ae0e041974425968225641f044238f2a1fc2091cb3b0246047451b44219f0215247c140d9966a1fbc08580d902fd03c659d8a39180228ea074c0e901e21d4a20ec2411695042e59a838502161fba20cc3f307d205da1ccc64907320e5e1cb8417813e05da1ccc1810731104e59a83850fde062c08581e483b32cfc2df81d8881f184c205c3e31675101e2fe8b4080f3117c03c8464880b062c1228797167a0d7429643ff8f922cca1f1cae70c2e2d021dfc28b051a0a440bb83e5077e2d2a1f0cae3140e2b4a1e9c5950b422d2a1e7c61d052209a21e6c18704f90efe2ca83e7076d055e146816104d904d629f854102ed044609a811102ae2d321ddc0c90196056a1d5c4df09ba056a1d4cb391176273c4ac83a595c60e7a1d1cb39130630044c243a184620ec21cfc97f16710e7630784c50c010e6e51a8b3a87330a34142439784fa0a0c0328395851e05da1c9c08f01f10e467c08a771f050e3e4d989b902fd0e2e1338b6d04d50e262cf8b3e870b1fac59a437b967e16345de858682db2cec2a0816d0a090dce32086008547374c1518dd485cb25b4172437191da057a1b7cfcf0c9e3f42188cfc71f920c445758b3886db1fcc5ef87f086d72cf42df858a86a727c41a943699b1a36821b3cdd3052637521b2c7ad05550d8e59f84d10b7e0d221b0c98716710d4e4478b2486972cfc2c28bcb0b110d262c28b3e832f3ec40cb8fb2868f0bf416143359de211d4779432d9f023e0c53e8a7f02fd0cae0bf88b5130d0ca61fb85fc864f3b0c76c43259e72065479d431f9fa60c7a190cbc30bfd06660cc8fdc863f06647ed42c18f5a1e5c160431d94ce2cf218dc6150bf90c662628b3a862f1ebc44187f90fe50c563fc87fd16990c4e7c085431f050c467e386271f910c3e5558584861b24bc5f0892c83333f5c0cc8fd886171fac5fa87ec860f235c59e430596661f1c5fa87c485f72bfc5828b4c85f3233449242999ba60a646ea42f5924e302449242f391762b8c51a411f823e2ce2177c533176e14d2176c96313ce2722172c96b02bd05d60ba878f16750b862fd8b4085bb12f42c542d786f60ddc0ad40938126)) (q (ReplayFast.packedGroup 6 0x9bc375832a8cd72cfc0dc8669967e16741bd4663968218541054629967222ec57c839e85a30b4417882c6881718a4205464d96721bac326434596761694599878d152a14220f0c1e1068a2ce2330c05b00ae03fa32dc5a5008a0eba01fcb2f007e053407d415188ae16fc492414f82a2053c5a5417d851a05f414346599156230429b4657966a2a7c3fe8558822f0bf416640d9924a24a408b80d88983130c260815a8cab0ec45d783b48ca70a3c04f82808ca32ce43738af90c9b2ce445d85f682431424090839a8c8b2824505815e8c8722bc29b4633941218ca31dca7314ea05fa31ccae507c5025604a8b2e8c6f2dcc21a4287850a2dec1434633916215fa25ac4c709690e4e59782e3072518c619b81e28c4f0d6c0f1431b86362d0230bcb2f05c6020c07c433b8676078a26dc4db09b2056a309c08f085d182e485890f07351826052808307c1180e59982e302ca07aa2ffc8cf11a22cf42e084d50b9517f65078a1102bd17ee50788cd0a6d12664ea8499167117e64ea89cf13a62cbc2d28045076117de59c89cf073d17d62cd83790a25172e59e8649030e14b22d7cf5d1ee108867a68f21044116ae77b8f0a8b3f3b3477345979d9a3b822c9cea51d75072e0e58e8e8b1f39ec747444d9cf63a52223c44d088d16366ec8dee8b1737646fa4217842e370a2c4cdaf1b85161e6d78dc8841f083c6d044719aca35fa042c0851af1112e6b28d78887b087c2d78ef8843f087c2d58ee2843f087c2cf8ece843f08442cb8ebc842307cc2388ea683e7072c2258e908397072c0f98211043e390a0e5c1cb1cf907ce21e81f30b26381a21ec3f30b1e37c21f9c3f30b1a376a1f9c2170b16371210bc2170b1236c210bc20f0b0e368a107c1a3042e363a0d1c085041e35ea042c2070346359a03ec1850192021403e43e987e624fc4a383e9087911f6400823708f916ee4fb86fc889f2ab43cf4443963a26f2207cb1b129906960d285ca8387069467881c308863422103c1a5040e103c6794311889e0c420cbc1970b7517ce22785ba8be33df47c745ef9efe3e322f6cf7d1f1917ae7aa8f6a8bd33d547b445e79e2e08922f2ceed1e09178e7778f028bc33bb478145df9d863b6a2eece9b1d61176e74e8eb08bb33a7475945d784363a1a0e4cdfb039117566fe81c88ba7373c6f245d19ba2379a2e7cda91b75002e0058d9a8b9b002c6cc45cb99e2081a0d2c5cb034a331a2e5ccc319b907fe7f081fe843b3f7c0ff42159fc23f92106cfdf1fc9031e0638d8283d3031c6c0400b818e002c6c241b783d235a2063c5cb041a087410a80c7036e34c22e5c1e91ad9170e0f48d6a83ff3f8c0ff41999faa0662188cfc5062116ee7e18310895b3f0425645b99f7e12b20cbcf9b032d113e7cc8196888b3e5422744419f261102112cf290449088e7938222864b3c9419284451e650c961928f408b5f3b7c2d5cecb0b3f3ae42cbcea308e33a34225c1cb1cf1086e725821a8433392410c42139c8a084a223ce410421072e10f8447089638fc0e58e508897112c72f4447888e39b20e4ce0f03910826706820883f338240fc444d9c0a07ca10fc593043e113470184711c2911362268e228b2737b42c7cdd70b1b37042c5cdad0b13367c2c3cd8b042f35dc107c1a31ac5081e68381c28347110c0d18217041e34a468282068347068c6aa444399de103e6618cd8836331640d8422d98ae06c20ffc22d03fe110c7f741ff83fe3fda116c22d081e110c7f6440f83fe3fd20cbc1971f5e103c7d24197832e3ee2227c44f1f5a103c7d1444f832e3eda220c4411f56103c7d04441832e3ed2112c225088a3cda112c3251e89088e11184451e69088e1928f42844308842228f3084430c9479f421b843608840e58e588443112c733421b888e39d210cc2190436072c72b421b8896399210cc4471ce5084e10982190396395210cc44b1cc5084e2238e708423084410981cb1ca5084e2258e608423111c73741c9839208442388e1c842311347154209844a08242388e1a8413113471441f9844607e42388e1883f3113471341f3844207cc2388e1683e7113471241e983d2086c0638d2d042507a60d18d588387070c10c8211041234aa0e1c1a31aad06c60fc8441036207cc0e181e9089d135e3598047165d132e26b8b3d0996283459d45859f4e115c7d4458394221e1440f850e8b033c7478d85811e36126478e458193aa2ce21dfc28f077d09365a08641049915fe00088f1119e229a2bec1b90359108e59a87f7084515e60c2808300f9114e59e863d08a5109e00084268aeb0614052807c87c3061403e435387c22d02004c00906a50d961b28b348ae70b54165456f96822b945078aca84b3063c12c42a7831e0a9a0fec1fd167d013e027805d08c515b62348b7708c515765f689c883df0b145cf82c683db2ccc0f68b8b03dd156e2fd8b40858328541604317862e2cd205fc191017d15663f78b348aaf1fd459a45558bfe2d022a6c5f7168114b62968b3c8a97001c44c45478fe22cd22a2c7cf166510be2178b388a6f00044534535946e2cea299ca63167914c600288e68a5f298459e452b94d22cf20cdc19b0cdd03f607e8b2e8a530644388432f93022ce20f1c001065d02a605481e28a4f260c59c452580061b6a27fc4ff167505760c7815c885b10b459c44318862) (q (ReplayFast.packedGroup 6 0x9a2350c7fb0d41043e087817e8f43008400f8147165e1be233bc67704450fc674f83f11d411e7e45885368f373a841f68e9e8f333a7c5df8ea08b5716ac110455592ba0fdc59c437191de0dc2105cb4104162f142aa479393de1afc494478f81a605140a5813480af099402b826a8f17371c6ee4131965e335c098478597d20bb23c0cbe913911dfe151829916950e5614683948efb1854300407b8a5a01ec28d477192c225940af43fd87fa0cdc1bb8358801b0744006837f00761dc23bdc03b075d0e761fb864107390b0e1648b7f05851de61ab83f506751dde58383528c6b0bfc1488635014e0a0a3bac4d30c4d1dce19b83b88ee3056c1dd80348edf153c5a543ad893227641d643cd8c920f323b6c16503e91c2e6e9870b1ba91d1e59982d90a2d128e2cd83a0847b166c2514239847208f45a545438a86157c59e817714fa1d1a3b5c49316951d5657487548067020401981768ed31c847b24767975a10ca349c6c50c762cf40c386928ebf2cf42e0852c8ebb2cf42e0851a8eb3154453b8b3c8adb23c429b88cd11a215b23abc4651766118a3aacb39092e023c219474f8e9e2cea04acb3b15c6281c3a74091812202523a4cb330b4a1d2232ac6c5000605da251c6550082128a3a7c53517de13ba3a5c00308fe05da3a4c04503d50e861bc83a08e8f000c0bf406b80d605ca04dc087013611423a2ca0f0e7d1d0e5228a3e8e83059417182648e7f23b4321472f8082125c39741db954a076a39ec04102ed1aee59d815f0bfa1aea39dca07160e2b52347ce8b1d523aac22e8e770b1d18de07c805501f5094659a88850d1d08fe1288b40846f361c6c48237047e05da21fc3f5066e18dc21f473986862cea397c3430b360eba395c1eb00d2145a097c33d076d04b6096812f169505ee0b0817b02b91bf61fa835b0c611aae33383e28d3b2cec2cd81f68263041c103813119d50eb61d68bbb076910be59c842f0859179e59c808f0dfa1894217cbc1085d161630a842e8623064c0bf420f96721aac1974085845a35cc597869d19ae021459a83690d96083a0d8c1b1062116062c085e6844316142c08220888306c422043258b020c922e1c22d0b85111e33a8446842719d410943f3845a01241f98df4843319d410c45d78cea175a0f4c22d03d106de11681b6818f08b406341f3845a19d402481f28397012411686750395085e1168049042d087e0248675045a087a108c049045a19d41088eba8e53012411680848e4f08b4024820e834708b402481a2840f08b40248206820f08b402481068b9f002c2e745f3836217ca0cbc1b1032d11160d884448bd716142f545e98b0a17a2111c581044508962c08f1904491c8e2c28f508e4316147a9471f830e057238ec2ff0ae500b60f5802d03e11c4e25e8b3c8e23073c0e8815a8e1f144c5d1850c8e1b0d9c6f0470b9096211c0bf4709967a05fc31d88c906391c1e37084bb16950d7e59982d9037207aa183c35f060d1a0e46786828e0b0cbc5fe85268a8b11e4043817687ff2ccc2a28bef07fd1c0e74f83e91d411c0601d80f889031afc552892488f311e42408b4a8dff0f7402083b48dfb2ce40478625085907be16a81ee8df3340c3aa8d008deb03543c6826c8de717f42e6815e8de3071c17e82c88ddf3e043628f828ddb0bfc06282c68dd3012411681a306d2083c25c8d748dcf16940dc86e58a2a2f3428846e385b206e416546e187b20f6c5a546df811e02441cf40ff965e03ec5b680fe8dbb0224147826c8db705c436d4393965e011424b8392845f189411746db808a16b40fa46d9903a1b5e17e82ca8da729dc2a98b3c8b9b2cec57188b10735002e11685cd0dae35cc36a86d300151b5e0f4800a8dab089c6af4585967e3d1c2658f48845b349406a8d268363161459f4049809206c426b822c80932ccc116804903611b4e0db80c68da306e4367c5bf0b211b3659780cb05b200e407c46cb89723582364cb3d06ba1b1e2df852c809b013401b80348d8b2a1c542817e8d8712642ae46c193ea27ac23441319a0604c468046bb915e0e6a359c72d0e62057a355cbe306c11aa65998a910f1a0c121c4c38916750d661ac81e286170c2c59a46a7966a1fdc3ca84948a4304d4177409981321482352c7590eae2d3233ec0e30cf901b603681768d47115c49446738c7e1802077c2fd0ce5039e07380ef0ea51a863fb817e8d1f1fe42ac468b915214da117c08f0d1503ae0c5864f14b22cf41af868e81c703ac07187528387361c1178d88834b12e46ba844a820f069408381c28d3f13cc28d415382a62d3234ec22d008e06c234dce7f1d25013e6c3880d1b1100ae07e80f9009e00ac0bb46999f022a1c7c1469781fa00ac07c42279b0e089c6c446959de212147794693967a05cc5da851a8d233d847ba468f81a605ca346cd8710123622345c17104c91a263088600871f3bc41c78ef28d0f05c428240ed86c203b41cf468586b614b2341c8ad0a6d1a066c388011b11034e29e80d28cff1df4287467d81d2149a049c0930dda03e20a3cd031a02051c0a681768cf7143c0af46799dd23bfa290c07f0a4119de77f8f128ceb38ec0f08e3c8ce7071c16146718b7e143227bc2ff0585033e27b80cf09f906360c6817681a714ec5a540cd819a034c3a9466f8f5a1ec40af466d9b66371a195cb39023e) (ReplayFast.packedGroup 6 0x13be59d88b909dd1e9e400880902fd1ca60b287ee8e4322c43ea42ad9ba60ab46ea467582ca05720d3c19102fd00de0c081a6806b00dc01a45b98396164a0a9c93f02fd04f609e8152887b0924213422d8b720c7a110c5c50dc106766ce819d0f4d0126402819d1b3a1c841108675009208b421e8f0a810b06746ce80848dd336740ce86e88b2720142c943f3833a36741f945df900a177a193c805064d072e0ce8d9d0395085e0ce8d9d042d087e4028d9d033a1c8410f4727833a1ca22e7c19d1b3a1c9a0d1c19d0345041e0ce810686d336741b4436f9b3a173a005cd9d001636a46de419986de066218fc36f063d22464028ebe911b36746d3488b9b3a3692025c8051d8100d60258034863b2cf43ca8a75063913fe0b8861109fd08460bc815c83e73674402819d03e6164c235821091131ee40c886c490ff102c43f842e910707842284025804a0f52440c2a9167121fe571808f167121f63dc851e8ebf19243af458b8b1607e20b3cb33008a2ccc0b388778b5a07aa412c169104910b6205842c83f712940fd428783120a1a42ac8bb10a911ae3cc8e8a8563373423542ad85620ab40bb470d9b7e372c38645038a0e2e4428148499eea3bec424487580860e82439c7691ef121c647888f302bd1dee24b877a89df2cec53984ee82eb2cec1a1817490df163c436c58d088d128e0bb8041094501f605283f900f921a60ad83bb049215d2433c06700de0a1a432c343076d218e25a87110a29217e2cb85aa90bb2cec539874e90b7374c14e8dd490b31314308868690a3125c42847659a0634043b287631699215e2d38510840f057c3b885368263067410381308cab36d46e38654865319041944817814e205a37cc5fb1d2d1a1e59d859d0d0d0c6e32083f70c2a0b845e7831a840f081c37c48559672273c1b04853967e166c262870e822f071c08b452b8122023c197431d863a301c29544bb85a606a209dc13b07d612ea428cb390686179a188c47f13660c4220cce9f08323a82427c1f91bba37ca426ce9f0ede3a82292c52502fd212e1fa815a90930c947b0445f88be2f042304843908613a2423c4990dbd07e639081f8888f1c8422342098e4208222eac7210ba9072639081c883e71c840f941cb8e42072a108c721042121161ae830c90872fec2714841967205dc154833d086920f620584e29077192404f846286230c440bb48398b362cfa351c5bf0d450d361a681e2906f27bc06c48358cce03ba419c30706b60d5c2408b3c87f70fec4ae8b3889db2d04574895309d90aee5a08959057520be2448edc904b189413247b98eb21b4c0bb44cb89962cfa35ccb350d721ee2411cb3f0b4a06e428a40ef8de22dfc07748159b0e20546c448139d3e251c750465586ce377227ec5a70b361392087c6d30ca9033e067810f09f91af6306819a8a6723cc35e89248a5f2cf42978c110a65150e7c08f8314fe150a338cb3f0ce22e741b1425984b2204c287481d8d721fec2ac481b8932273c32d46558eb21952032c2ff0506019413e46c7967a1b1c2df80670a3920663708450902f0bfc13e46c78d8e2cf2409cb3d03161b1a3afcb3d03121d7a408c29105162d2a407c01700220922035cb3d030201aa406c81f1042057a3b5c49d0ed5202e143828d072d1c8670082e71bfd031e39080c7100e35f2063c0c71b29201e6c38d891aea2e9c6b948059d6e3ad41fd895d1671150e7c085431f0519ee2fe867a90072cec3c688bb09ca1fd6608839a8fe7102c57184328ec31d6c3b0817e85d70bac1a447f181be04240af47ef89aa1c7a3f6cb2f05aa18da1a7c34f03c5017604580f700ba10d2338c4d10ce11fae59d853517fe14223f4c177072a023401ec05500b200f405f47e79ac211c45998d911b26089c6b9844a8fcb2cd418186bf0ab1149e59c89d50a4d1f8e19287e19df63bf42448edd0b2d1f7e16a83bb05891f761fd895916711f6e1358b7304d910de59c843516e610da3ecc62303350b261628b830591082e5a08611041517462e88dbf1b951f5e33383ab0a991b5e59d8ae5073517ae59a8aa506c917a60e386d68b0316042f54225844a17aa109c2250bd107e60fc821283d307a46ca4721818e365a2f5c7210bd5086e3908f668433086433a821b1d111de610c8e848bf7086474142239e2a088a175c457167d0b9e1738b3305d622045974113822617ea1acc01506b10e061c0815b096a1de2379c6f31675184e59c86250c251d5620587548db70b8c36d4713967e2aac55287130a191a0e47486828dcf1b9c59f43458b360d123eac9670bf517d65a08ae3140e2b2a26cc5f5167d093e1278b3a87fb13641fe47d386fa134c37e476f927e10644a383108e8b25ac3a244219f023e0c210876e8a8715842a147058e0a2ce2387c70f167d18ce4ab863288e3170c23847d18d562cfa3e7cb0709c51f3659d8ae302411f2e26984d502b50ffe35083fe8f932b8c5a047c789a22cf23e2cb3f04be1efe2cd85148f7b3c4c11147bb8d7e0e121acc4db06b1135e35884d7075d1ee63fd85468f6f0bfc123467f8f2219fa3dac2d504d1133e26684cf02b51ece2c085e88f570e4459e47a98f360fc45a547a783461c9c1b482271ae500f601e805304d11e96597808902011c8e77d83258e463c3c19247a395023e0a02cc05900be09a202ac05500b6)))) (q (q (ReplayFast.packedGroup 6 0x169c28a495b91be12e43f34957834214524aac4dd09be23da191cd73166a2ccc6af84b90645254639882c102bd253659e835d0d8d0d3e198834e859f2cec0bb833f059d21d6438868a85f3279c17c43ef9dfa0c921f3c33d07710f96146828f07ca0f9c1f781768e77169400c801b10e91b5e3c686d689070a5c0af82e50afd08e6241823887172b944b1873a82d70b8c1ca803d02d60e2a2adcb410c7a136c2ad4823967e199c411442789ba109a3b3cb2f011612440a280f688632ce43b38430923b170c59a8d751afa2472114c7ff04522cd24a4c7d3167d10e61a18438925f199c255403782ee0e5401b45318262170c6be88df0a611d7e59e835b09a61d7a473cf6d14923dba2eac9af11ce26dc2ea465193e61bdc4cb4643967612f409a868684ff134459f42379672256c32841c3919e190a037cd871b1208dc59984b9166a070c497406780de019c13f494387f61572465c8cb167d198e5a086670cc5250616a86ec8da31694368480390062cea49ecb4115c624f249fc913007924f62fe83e286e3273c1b8855c90bb2cec45c885c92730c9c2f046bd8b2a0f6e1ed84508cbb197435e478996761e2453a80f0926f1fec280480395f2200a49aca910f1a0bca401cb3b1522200a0fdc64703f524ce5748910807b0e5401e81768ebb2cec548878314220bca0c4cb3d03121d72497c22902ed248e0a5817692430c944628efa8eef2d044a9877680bf017c0bb47f58fea13f22c8c3ab0b2124760d286d511bd11167c884448f471e8c7c0403d811200f248bcb3d0c7a1b223c5cdb30f1622f235ec5a10d79069623888df034a218a48aca950a19244e146891287e70fcc7c0491382de0e2a341ca130d0524462558c1507c5243e6ee820888af115c59f490b9d5a012a482cec70b2d23f622e8e768e8f1d1c59948ef8cce25645a048cb898a1f12456c0b1071d1b9e59f825f1045164e192858f1df6164c2cf41ff91ea1b9a0ccc19903fd17de45685f69153190412486008e7f264c0a8447f91aa27cc24041f99b7e07e211cc47f04711ca63bc8e96887b0eac21e4675836a19d2322c6450e7e057a2eac007169912ee0da872886e718541fb8372843b1ccc59f85d516661cdc25d420d841a0872424c44313751d8668187611a01177e083844a8baf3ab4445448591de3b4223dc615011e09a20a7cd03029e34020e0c2f1038108e6242847b0471175659f86668ab3167c3f143eb9dd63bfa11dcd87047636221f2c81107d60f92292c8491f0904e67c0810f1f0504de35a855880bb2cbc02e8b38822b26ac09b89ad02721492089c11512ce044a006c011001e003210cc5d5043107260e48218842b07242eb419983320852106c1990419012e02585de911b012c76b488b80963b520f4c1e91119031e063888c841337e410448639b26222a130c5a704c121664318b3e89db13b45a047d78fae2d02316c62d16811fc64548b388ebf1d7c59e431b86362d0233fc2fd0fc910fe21f8b388cef216459d458d8f5a19fa177c2ef1679030e06187f0888f163422340059a063404002814687e729e47c1405384fa014c142415382a60fca2c5cddd0b15195677586768a6336fc32a43e587ca0e521f9c26f0c7614c40bf41f987e607e21b4c3690b0d22464ea84970745163610b83670b1913b640684ec8a5f263c4c8852e8a63232c45c85308fcf1f9c44541b39d5622420b3cb3305b206cc0b348ef9cfe23ba44ac18102ed064e6818d010326051a3bfc9cb13ca272211cc23902ed157e47e844688773e047c1832d0ac2157c21d4005800a1d8214ecdd31baa0a7444a44758f36111c3bf858c8543374c6ea870b05420a7423a490384363de247fce9f12863a8247ec4ad0b1923ee340870290273a7c750881302a523e6467848091ef0eec0d6468f91221e6434748ef9d262372476cef11de6239e23d8483169521de599804510ed23960a4878e91c737dc10448e19f021ee47c148df9b22222a118c653046104be1eb812e86b30bfc16542d785ae0d620b2c1650e3d0d66124835902b52376754889091b72d04574882107c51d1e02287468327064c3b043c9878a0f2422843e587ca2042191c44b06d10bde17b832280bf014c02f875691b3273c2ae471d818a1c72449cef11de6224c241847b04710dd61eb837484cf099c5c5826891af0da46da44ad86d21622188cef11de61a54188431f895a0c7a437c86f0b25234e32084ce91a3163c426859291933a04749431193720c42462cee511833aa44488ed0892b1ad424a48bf9b0e362411b81910f4d11967728722882f11a42328351082d22f66f981f887670da46da8dc68087010c1ee83b280cb029c03248b79682203415d48b58c422d2a459c35703c518b63168607080d133e2678688915322ec57180ec914f3e044448f82903b207459a48a5824a0d8221ec43d02b5228e0bc82308d7b0ba424e86bc8397072c246859289ff13fc59d48a18b1e164a2d5cdd305423752024c049043e3b7424485aa872f05f41cb489f95fa138a44ecb350d7e17aa44dc16902b91a2e460868a81c303841d745038a062cea258c1d5166a05fc35a84b091332c045a648019ae6200459a489781aa03c2400c72710012256150817691271a540bb88059de211fc779480186d21b2c0ce474b9de23bcc34a874b071d09ae0ae827104d5) (ReplayFast.packedGroup 6 0x1cc406085f702bd02160428733167e37ac6ba81e90c4e07244718215123a041c4a08cea810b1cdc042414d8ba21c5a042cb3f029a199c5d18085134233ac08387331bd6069416c82b105762ce438c83928563170c06386d90c4e35cc0e48d7d11c6256c10a414d967e268467581070e6e1ccc4d240858e66268467581070b86031c6f587e7010a0b0450986b2810b2cf44d0873119d61cb42fe81ab1cee23ac38c87371bd62cfc08385c3018e069416c80850bd22cfa042c9a306ae072447182b1010a340c68087a11356053413186428fcf1f9c1ab81c9042a238a4d2c1a506470b644d241a59bd6170c0638d5f034a0d5c0e488e305620c8c17e81c70ae5268659f89410e651c5e4d081c8842b36e438641ab842a031c2e1813119ae1c5c06385c3020e07a46758d73036e357c0d5871c842b189c10a8deb0e65270608385c2856336e46da82b091db36fc1b3898e825304a4045810291270cfc22846279b7e002c1b385d286af002c6dc85d0846b0fd41ab4233912608cc11a88ec89b7136c31349bf979626f425a41db8f2e076a40ecb35154a20740ea817e937b0d0c3bd4741811e1d024dbc0a50af10c66333840b15c60c64300446186a2021c23049b58c2a184459c88b1167526ce010801905aa0e54044848e8eb30d9c43642279f023e0c54287591b0e3624488804f114e2ccc404822716691a3e34788dc873b199c1ce41c391d625ac0e145558aaa1f763ee8b408f1f2cfc333878e936318542c7c66709a218020d9c8dd036611ac2c746139672125c30949af967e07441b149ab965e0e4c0228b3901f225644ea855c93532cec3c1874f115e057a380cb2f011e125c16a8700922f1344333812a8cd312d433447c78f8e245a4d3cb3d030215040b94631967a1f2c3644467811e0f3a120c2e710d60b1a095c3f70c61049e120847880a304ac0288126874b0ce41d28b3a87f70fec4ac846708e62ce24d2c1b90589268e59a8d73097220f24d0c70d11c526761c481d88ca3267c32842e1880e2f3c17045bd8b6616f45a5485795c621dc59d46e98dd216222edc857167d14ce46a8aa50a6517662ec85db08d63a5a467c9ef119e21c4492444b8262112a4cdcb3f0b4a144a41ecd7d11bd13867c0839109c22cea0f1c37d03c511ee047826908f620f2489c625122526661bf877a92e32ce41b089d512e113ae5728649167a281c2754375804600741ba48ab85e20c045a54189831214640b9818b1155265e12087ff1665230e16a82c69157115c3dd429786f20a5a103c8c31156081a4c7cdcb1bc12056442888f1699013e40a804e931b0eac1b9498b909a23724c4c0c90776097c19b865a910327444e583148efb027c44046fb8c82205a1bac2a9067a0dd2252c4a5169518c631e877c86432d0411f8bc506410d5e1ab863089d7193c32084ea889f113c37d498783c20ed24becb410c7e0c824b7c3d712f91fa61eb83dd0fd121de599817110ed10c659c82a908611eee3dd8b34852f166c36740e1892e038202bc29712dd00b602b802c8f7f1efc59f4985811e20941c04211860e14620b1c1630421260e0b4871e93032a44272434983420d22342c68516791ce62b584dd07760b12217cb3908162b9439c842e92ff060428d485b90da16ae2d5885a92fb0cf41da42dd8b360b722fac9590be904fe492813f12590dae2658a0706d5063624d818c92f723c417c485190a22ce2229cb3d0b7e13442294979867222ca144c63d051111be2378b3281d31afc074454b8ec6152a3fac3890fe91ac659986b10d51216e385800310b605da294cb350d6a1fec12b41a78dd614a2027c04f034e01ba16dc96312dd066e16d819a92ef057c466820692bf2d042fe8ae512bd12ce54886d6895312a425949739682256449e40818b4a01140404845860e2112290cb3d097a14824b8c32f041e024407c428586060a1236bc6d7167525be58387cf17f613a24b6c0a101461aca192c325066a3bea430c73710c20b2a4a0c94117461c72105cb41098a199c1054969967e13541a442ab966a1afc55282aa845f0b8c1174801967a0d742e546e98262200236ec2d50db90676374819d166514161ae85049103007c00c87dd12b222043ab49618b7a034a293c52703c20eba4a9cb39016202dc1378953065d192e05c80b70ec107a60f48d87018e06dc6b08d5f174a36222e7cb3d0c962c322d8cb330b622a62298c5cf0a61070e50481c28d7b0de435e485590aa2ce2190cb41064215324afcb4109d6303c1f144278802109a341c95f0d05033e0678ef092b7256c48e41a5834a1f9a3e7c7cf1681244600e801900dd180e011801f00dd14163248460840b062c102854688df0114301443796720cf4237843683e3011c07c402d8a0a00b40f848e58b3606fa3f0c59b0e1d0e960f08337074a2ce215bca070f9d09ae15b82bd04d5088e3f082229003200419147d98d42075a3c7c7110691168e4888b40869b23d44b0433186620d3228ecb2f0d2e24fa28ccb3d0a3a2e5c28c418d8b461f62067cef30d2a0632036c965019d00b6016806c8c272ce41a1861282871e3c4728143026907760ef81dd01f1259e39b872507251d1e59985a50e8d247648e87e6885b10b4271496596761e34572812090cb17f45a042678b362192046c08d04cd0a9e3c182a687132a541c44961967e)) (q (ReplayFast.packedGroup 6 0x180630286008ca71ac459945c38b863d5a192c59f0649136e19a83ea872f1cd408b4229803200843298b93072d05f617e817c806f19243294023804608a401b42cf9676166c167419d9b56357c0ce8367109d0ede77289a5118108ce4f087bc82e3166c1bc833f07ae0eda04bc2330cf100b659d84c51666136c33b80970b3a05c430881b905a600b224acb351012125244fcad9113d0ab66d588a11362269420c82ad13f51ede6b987b7166927ee3d081f2919f36ac34a8805138a233a377ce8b11c61be437789c5109d27e61b3890e8f6f2ccc6af84b90f6d1a3e3478ed0889f113c05446a7966a2a943534969839e25a24fbc65302710fc60e7837687330fc44d889a511560e624fac303113927767b189dc91a32cbc38c47c586ee1f122dcce8b0b7207ca2f3c7690be20e447b745c386261eaa0d4c2d30351165e39183ef0d2a23442cb44c18b8613022b7cb4112d615ba239c5f70e1907360e6875281172ce4045847308690d061a085e68aff25d42bf49f3845a066247bc4dd09be23da4f8c08310d11e9607f87a50e7927b6450859e93d3284450786b293cb0eec01749e387b2124c1dc414b91c2052c21049e1862219e22d6c1c70401122e2988198890f121c2458b4a82db2cec2d6816c93bf3b944d588c093173d844c545ef9d16177447e85fa8b5f16bc7c3421b843617ba4eec21b1ef51da63b485ee93171da47bd45e59dd63c022e9cee90bc917467748f0086df0dbc2e945878b0e1742005c00b0ba1260e1b785d08be73eec2f941979f76065a116cfbb04591b967de85f28b333ef40cb45319f7a08b203ac01500e9140e327850289ff166c29844e589ca2cea26dc4ff167512ce2598b38815f100426d40ad815a02ba14bc4bd052d0e0e32f8598805f0e0c017460f8dca2cfa261c60f167d0676238819c83b7076c59e43778986260a11ac3770469247648e89cc88e304c423840998132056a496c30702e524ae19385e29127262c768486f8aa22a14369886e85eb27cc17a44e591722a14272451393e624b21f3c3d707cd0e261c4851280db01b41a247a382360c32352c3431331187e4938c0b125516662cc861f0936066a0e6c7a31126073435249db9cee1a6a2a9cf811f061a642a9800493af0cdc21e49cd9d161ca43774757813e11cc3ab469f89ce1a7a347ce811d261a3a2dcc8fd0b71272e59e83550a7e147a4e2cdd50526374a4d8c023004210624d5c0b10166204a4d4c0b90176204a4d2c01900361062377c5d711fa1212352cf811f061e8c3778a830d49268632c817e930333ac223497d8c060012317ccd7089612b43ac46018c5e18024bcc1b31da11b566be86d491af36fc46b497796762be4458874e91330bf4166c735059905660ac88988c33237436c45078c32141a498c79b084121be381886e923b1ca449844859cfe1212435ce770df221ac46f8e7e91af235c48e436991ae0da23bccdb30ef11216334886a84032cfc26882008883213c242431f863e3e4422044bf967a150425f81810c7e05ca474c49913911f5647487d48873189421c42cf967604d4167495b92b22b52437c5ab10dd157e6df83670abd24c624685d68f170d9c3c5491d9b8e237e1b3884e8657253c195458589123b7477244b3811e16120dacb3f0026003c0da84b2824f361c6c4823b024e01ba321ce7f0c8522d64c08b3a90972cec50485348c572a4435d444d9d0211321a3c62b0cce1ccc0e38737068d191e124828889ff167427f423d84be08f2315cb35154a02b435f80ae8a9b25744ac854c87f30fe442546078c56181c2c746398c722d02163c2cb17460b1a170c64705c11f5645787d491273e045418f82898304c44d18d6083ef2cec0ad84c102d207da43ec4b90bbe12b2046c28f01190e966b983a490d7175c38b846b1d25218e1eb88928fc31c6466b44b1966a221c3d784b0809b0b9c43582c4805f07440264025805e0092307c4bd0b7e0de43f0417581aa1e3459d860f02e908f61f2823c8c37186c45a4503949221f2167cb3b097a140a098c13111be218c403844a84b7096c13180f882db05b416748cf90da01bc25646d591be1b5408348bd895a1b542c4488d967a16fc28c40698e8e01a43a4488b96722be419747f587ee1fd2421c7370599090e12187f4895f12bc35048339682199c4be47f58c7e26c23f3c40108061c42358c87b0d611ede22584ac8efb2a9446a89308ef3371c487455b93de20ca083c10711be218c40385de874b27046be8863134635842ef414d86de053203ac01103c20e9403a839f0816156a38bceaf11151b66757888c80973abc02545d98ef21762334c7791d3117ee2fd85d88c8717ec74c42099bbe0822313cddf117907a60f48db68bef07a46dc400b83d2002a063c0c71b6d161e063800a833b06742c34589833a1622238c19d1b6904c609884708b8704c42e14107820e11c22fac5a708ae1432103c20702bd14c63fa8b3a89b7005426d405780ae2d02259c669167d12a64d487ea815f02bc4674067967a019c4bf442f90e225da0fcc53103f1076e50a81da87f7258c1fd4375814e1eda15bc2b716810d5e4b1877c86a32ba4217430986ee25e2170c30909510b6e2598b3a831b0ba40c642bb8bea2d02158c2db168103464218b40806b03441bf81d1006908561708b40834b0d441ba40c19672) (q (ReplayFast.packedGroup 6 0x11141c88f6f0d210c865138a2a84ff2cd435f85eb015a1aca11fc25f0065082e5a08667047e100c20087110e6e0b5416241bd90e6165c2f8859c812706e433386770192232a026c8eb01262ce45a0804d166606e41fb8662809b024c59c820b16762d040ba866714362cd4190864107ee01f419484cb09ba137c3eb8711037a0eec0268211921a1aa2105c39d1681024e5a08667096e2d041058b3b11762be44e7866714362cd4401878d167a22d431f827f0d96153442a80ed0c52049435087371302011c48486af0d8a08440ec83a705aa024a25bcb330e6e0c8a108c7930d7e115c10884b68cef199c2be4233846626ac2e9466b9d8e121434d86459d8e2ce433c85d113be0e3a089c72d12be20340898744836711340d9890b0f6619ac30284db11c21ef44d286770095143e49b8b32876713046b98b350e4e0eca254cb410f1a2a4416087311682281c57282e50b46138c410880d0c8a22bc3a141ad8e6e1ccc0d6425996761e345728b3d0b7e286c59a80ab031e1eb4508881f0a1e12a412c83e30316134c3e583571066147a36ccedd0df20cd434d86d91eae2cec4ff873513f920ce4f287b88d972d0426888328cc7199c47b866288e32cec7ac831312f10ece23886cb07651f5e19180cb0fad166659e8f6d07221662341cdeb0d05181622684cd12161812293c52702bd25463968950945b111c22649378d5e24da195c9cf06552606548878d0afa1aa428081a100991a0e427857d145508ce2f18edd0ba625e44d282328c331a0c35946058c0a25e223ac61908ea06ca05fc145017d231657486eb0e5a03022e9cedd0c32174c4bc87bd09d2174476388c4912717ec44944659dba0cd4232485b92822602335c8c110b613321bbc3770fbd06d616c81b90cd606d416284c7077528ae1d28d73166a2ccc6af84b90bbe0eca514c6330d65289e4a08cea944b1ef45004a238f7a25e63d981968b0b0fac2c285e4865b3db459e832d071e25e24fcc7bd0d2a27e2480c901120e284416d46bb96822b94398872d12be207c35d4907920e1acc4b5855c94432d044ac8ae50fa215bc50886b28dd31c9c37442dd85ba2cfa281c18b0a05287e39886ba93ff3b7449c848513fd286619a8edd1cee286250ec44d036528565a08a13142a1aca50dc733167e071c17e87370ae5202647589ef101123664ac88d892fb2d04499882106e11ba667584ad12fa1ba2499cb4112b224ca2bfc87112b21acc2ae8a130afd280e5a08ae50f1a1cc454882e514061aea50cc9390dde27fa4bcc67912f1285e396873102bd210e16981b91085283648587b3118218140cb4a0b9d161a3c46484db1216282a449c939090a224a505c7b312f1122e26287be8437086c2454a0989961c3a3b4c7110589065e4398769032d281646489fd866a3b7430c84e90f7a089446089fc93f713344fd48cf890a0c9c3d985ed0be6066411688dd119e21ca501c8210c712806391804a93ff1ecc4ff49798bda25e24ffc5ed09d225e62f987bd12f206624fecee50e46012a4f9c21b032f23740cb89f293f719e43de846502dd11062d584408097240c2f885f3009606624fcc72302dd27ae5818008841b3b1c3478ee50bca1ef42c0859702df240c2f885f3041a012e11688dd088a05bc34840239d161be434d89cd00961ecc2f685f3041a08b446e887300461ef24bcc5c30459165e763868f1dca165a2d7cf8502de16ba449c6790b31170e43988dc82df170c7ac400b83d2002a011c6790ba23bc477986951dca26e4449401f82de007c00d813500452486381892091fb3b7419a88ad091a17822cbcec70b2d233e3de86790ba2233c4fc486f90de2ce2299c9e70a6522b674586d90bc21dc647e869a8b733a2c46485b88e2b27ac3c087150ee1013e6df8619009e16e21b6c36d1669133622689788613133420083088bc7178c417804a8b2f22b405b85968d1f3a2c34748ad9d8e2ce439188ad0b2f3a2c2cb41d588462f7c0ea491586f2266a036cb33167614341a4891500d9216e4d889a910b5217e59787188b3b1a4422281b103320c7c7c285af0b3a217a4fcc44d12f23b922dcc61911fa06ca251c4a311fa16e24f6c8c111fa25e2485c3350bc516663de82250bda1b944858198891723742cc848a92d30da44fc490b90e6237429840238036007c01146d5874a270436a44459f1611120cbcf89032d16667c4859891bb3e2422247059ec63dd2334ce810cd11b967c886e48be73e442f941b19f2206c22e9c90b0ba5012e02585d2864f0c9c2e945e19216178236cc04b0bc1178e02585e2836706cc36c45b983663b4a251c8dd1da507c60f88b2e8397072c2dc41eb83d62cca197c705065d05c60b884a289f7199c27d489f913e2d0245ec969167d1ba645e86e8815f004405749e1843217ba16bc8e3029a17ba03ac15b00ea0b5a27dc4d109f521be458888a883b361c6c4823b083920ee5a08ad715fe138a3fcc7d51ced013e02784468a4f20342c642978e220a5a197c527065d1b464788720895f1fe43fe84ae8b3b3e047c1869910dd13ee1bc86d083d7167427d81ea853f2d0457285fd053d202647c895089d33b7419a867889572d042748c130955013e4d889a9009d1cd64d289ab114d1ac64d289ec88e311c46e3467791420c92285cf8111c2142c41d428785fa0a1a302c4db0f79) (ReplayFast.packedGroup 6 0x4340bf81e5089e0332048c09106061cdc46140c188020ce40f140bb966a1afc1608aa5015a1aca048c72d03120c8c59f859b14362cd40268b3912b2024447a88710e261eec08282be8123286c026809101763dbc59e8b39016e02c41c780b90e1606440c48dbf13de2cd435f84b912b22ba47638b3f1bd602147838d730e32335c260847311c617bc06080a1103e03640dc8d5f0642213c2a689cd0d1e24ac1f587bd044a11c40b7864d053e1c8c73b8ee503021cfc76e40d9967e12f43df837d06ed030602680851bd6286c6b98b3912b21c6466b84c108e6238c2f78323012202ec7b78b3d016e02c41c780b90e161bac0c881891b7e27bc59a84b915d23b1c59f8f07118a39dc06081b91abe0c8442786ef0a9a24ac347820d07d63b743de82250c9209bc4a9847102de22440f080d908ae060206ccb3d097a2cd435f87bb124a062c18384408183286c0268b3f01762cf425e87bf06fa0dda05dcb350d7e0b0455280ad0d6502460c48a1b166a1afc1918b3f13de3a2c25c804d167225645748ec71bd602147838d7306562cf47b784bd076e06e46af81b7134611cc47185ef01b2115c38c8cd70896235c4e680910142207c06080bb016a017c1c787bd125625cc23840c1967e286c59a86a10aae062c3c881c502fd02467638deb143635cc59f8b350d7e27bc191804d06562cf425e83b70372357c0db89a308e6238c25c8b3912b2166c0c480d90e2623d438c8cd70896235c4e6837d039e0eec168825f08ae02142f78f6f06361a842ab818b1d16286c6b98b3f0372357c0db89a308e6238c59a84b919ae112c46b87291d8e273402680850bde2cf425e8f6f1b7e2ce45748f070c9202944e588170a5a030459e8649097a0bbc140827d0a7614f418082b50ed60242060c19319d603042238e771192178c1068edd08aa15e218dca1b009a2ce47458b3515d23b1c78380bb016a26a41c7892b00be1ef4112847102de0c6c3918e770d3623047728edd0e421cc40af405f967202ec05a838f13523b1c33c83eb1dba230402f89da838b000c59e80370a41024604881c50d2e016c29040d993de2cd435f8b390f7603644388105057d047608e892686572cd41608aa510e203620c4c72d167e0cac0c4818f074e074431f84c504921a220c4cb3f16720c8c195831314362cd435f86571b7e27bc25c804d12b22ba47638deb010a3c1c6b988710e32335c260847311c617bc1d18f6f088a02dc058819101721bac462838f0e1639dc1d381b91abe0c842a6884f0dde1a3c49583eb0f7a08942f6818908ae060448188dd0362066418f8f850d223d6407182d50dd9062605c8191016202dc1d1863f098a166c59a86bf16721eec2098929124a062c3ce8307081e062429684bf026a15ec1f48041129626b41974445967e286c59a86bf064621c441b8457098a07f42cd871306fa0dfc59f8711039e020c4344441831214b409a857b11c90ede0fe87bf08ae23d406c41819d8e1a3c74587230b3e22844d28703030214821d3cb3f098a1efc1be837687472cd4552848114be1eea195c04d14362cd459e82c1068e1aca191c1a106460c0c1614323809a0c8c410818514362cd40d08b3f0d7e0cac0d08b3f098a232c0fe84570616062c44d432b865624cc59c432b967a12f43e2432394362cd43d681a113de19bc438800111f20ddc59e431d9172048c3d1874e826f21c44ac81370d66247c507879e81c727bc35f80e301d221bc35940239d161a6c76389cd16723b74011866b064e3e047c187bd044a1b4c0b7874b12410c6e438878d167225645748a910e621934359850f0bfa2682188ce8b0df23b1c59c89cd0d3608ca09ccb3915d204e447086eb133e254c02083dd1122261a11bc78d16722ba411b862a85271b8c59f428385820d1c4b6815e84ff277438285f1088a06c40cc85af063d082e33b8b3e834f031459f82ff0dc505665998d5f10f90136399804d167d04de59a87fb026d049e6df8a2b11bd01e6201860880cb11dc093405f86562ce2028cedd1d8e2ce433c85d1076e0c42026c31b009a39dc0d58deb143635cc5a086670416137426f83bb0646357c0db8b35166612e441e85f70e1a238c2fd832109a22cf459c84cb098a2cec57c885d1b7e3b1c7ab8f0700a212241d38485125616641f584cd154a0c743b0805f166a2cf4552831d0c821bec17f84f7014e062c14181a10a5e1ae43dd82930e121d443a681a680bf33ac223871919ad01465a081590cce3b740268e77035637ac50d8d730416137426f83bb0646357c0db8b35166612e441e85f70e1a238c2fd84d1167a2ce426584c516762be442e8dbf1d8e0e447b68f571e0e01e4320866705fe13dc05384a700ca0a0c3f3805100bd01e667585df11ae12144498327100a16640c985d11dca1334223871919ad017e03c805e82b3286c5a086670416137426f83bb06462ccc19084d1167a2ce426584c516762be442e8f57009a39dc6f58a1b166a2cf45528d731abe06dc59984b9107a17dc3868ec70dde3a2c0d588e30bf62ce478384410912253c18e88d512560e9c2cc869b07d6230474f8ea1135623fc409894504de1bac1d1827f13a21944442815888833b7419385990cf217447788ef30d2a201477289b9109a11022a6cdeb0ec2216a25bca27088d0e9e4e2884e864336fc190432991ba))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc268899d06922cec0268b390f8e062c2c18b3b0f1a01344f485cd0d65014e59c8023007e2cec0268a1b166a0b0431986b2807f2cfc1bc804d14362cd42cd84c3098a214c59e837b07960f14160861903a20304228885903c206144b684828047013459c8b3f0046199c01f805311e223cc45b8a110d65014e6f58023167e00fc5d187370ae6013459c895913de1cb439885fd167e199c510880d116214dc3908a1b166a014c59e864901a2196440f8f6f1392274424c88d91cee1cdc042871919ae13046b9847311c617bc3c686bf09723c1c18182ff014a33ac02f82f105720c0c1838b3d167e197c332859b097a269c03684570e1e14642e5825f0a7e050c08080fb00fe1cf2036cb3d097a166c18389290616062c075852d02e60fb42bb84f108a1017e7ab86f312ee2a2c0aa805f1552173c3b28b0f0e4e16ec46b80a9039a0c4202fc0cd125100fe4f7804d1672008c38c8cd7167e2e8c3338a1b166a1afc4ac8ae91bd62cec2cd803f11ea23c447988b7101a132c50a892f0e1e115c02f872d15fe2c14438866f020a094435c836d0ffa1fdc13c826f023e0d8437586a1118e047202fc04d010a286c2608d7308e6238c2f78b3b167a0c4c7b788eb1cee3d6459a84b91e0e0c4446b844b1abe1cb459f8b3b0b3623d4265870f08ae23c450d8b3510e219bc082836d0ffe1b6a01fcb3f00462e8c6f587370ae62cfc59d8a1b166a013459c8053167a12f41898f6f12b227bc4e4849911b239dc39b8f590e32335c260865f0cca199c74584b915d23b1c0428f071ae60bfc15c82f119d636fc23988e30bde1be401f89cd0d360c442f1848908e21ef41f5805f0d1e23043cd89b101a6064c2238d5f008a096c343403f99ae13046b988d7024e1c9c0228d030f4200fc12d816c80a727bc16088f90d65008e39680911676013459c802311e223cc2fe88b714362cd4026802310e20b0459e88f10cde024459d878d11e6203433d818b031e27bc35f8b3912b22ba459f824509a2014c16a86ed01b20c0c14282c707761004129867280a7013459f8b3914362cd435f8091004623d459d88f30bfa21c41608b3d09a202bc478866f0f1a203433d824503fe062c0c7852715d21a840bf800300a62cf426888f516760c0c178830100da19fc13082b5057a115c28481bb0a02146c2a78549008e1ee43b5863680a70b0c0e88053167a0954124815b069e0d6c0bb886702e503664e1867c815f2cec3c68ae91172048c4b2874f0bea046c30f406d91ea2cd41a6830f02421a843f2402381223d5c59d8dbf1d16286c59a84b9009a2ce44ac8ae91d8e2cfc6f580851e0e35cc38c8cd7098211cc47185ef00da008c05b80b1017219341c7870b1cee02940578a1b166a01340488b3916760b0451440af9ede039c6af8321109e1bbc2a6892b0d1e1ecc1f587bd02de065c39186b1114d029659c895906060bfc0718a11057d008e036804d010a37ac50d8d7316721c6466b84c108e6238c2f7809116761e347ab8dbf13de3a2c59a84b915d23b1c59f8f0701763dbc05280e71abe112c46b80af139a1ca440f875d1422163473b831d1026008c34d88c10912178c1f587b30f7a05bc391859f021d02be4718f5716762ce406c8e77015e1c84359410f8a9a2282073cb3f03720b0a06ccb3b0e6208da052c04d01222ce44ac806d1676029450882be814b286c59a8d731e0e01346f5809116721c6466b84c1010a11cc47185ef00da02ec7b780d90d7e0c0c41b845705fe33ac59e8f5716763b1c59f80e70372049c4e6831b0d42155c05284cb126a39dc05787210d6502960c58e8b143635cc026871919ae130423988e305fe33ac59f81b9024e1ca476389cd057a3dbc59e80850bde2cd478386490d0a14b403d87110326029408784550af1043e59c8e8b1b7e357c17f8ceb0972111c46489f70465039e50d8b351ae63c1c0268deb01221c6466b84c1010a11cc47185ef00da02ec7b780d90d7e0c0c41b8457167a2cfc0fe84d309aa1f7a06cc47311c62cec3c68f5709722ce43d887ad0cde1bcc11b87210f8639dc6af844b11ae02be1888699004501b60488b3b13de013459c8959167e01b40578b3b009a286c59a82c1145102be59e8f6f015e2ce43758a1b166a068433782c310de0c0c17f80e8815f02bc59c80b701620e3c375864b009a024459d89ef13d224d473b80851bd6286c6b989590e32335c260847311c617bc3c68f571b7e2cd435f8e8b09722ba47638f0706060bfc32b8ceb01c6039c33e87270766207c41f873715aa1dfc4e888d710d621e410582fb0d3624ac6af8edd00a21ecc10b84470f7a06f2036c04d01222cec59c89ef13d2286c59a8ae90f1a0c7435f8b3f01762cf426880d900da286c0268b39167e02ec59e84d1166a2ba44f78b3b0f1a27a418e86a10cfe115c0fe86bf0606155c0c5818080db01b416140af85aa1cdc163406d94362cd459f804d15d21afc4f78b3b13d224d43c6831d0d4202ec59e84d10c7e043c0e781d10372115c59f84d116761e3402681890bea01b436b824103c202bc1dd418986fa097c0418868821f2cec4948925040a0c1c0b980530a5a043c3b785670af6220c3a74181839e074459e863f09a21a14454826310d1036659e8b3b167e013450d8b3503421eb433781fd058625dc39084570d460c0c17f80cd8616) (ReplayFast.packedGroup 6 0x8c01f86670086017c05881910172192c326870b1cee01fc7ab80911abe06dc4d180af009a010c5088a0f0d6502be15f8dbf08e60c84471884f0bf612143218a291ede02bc59f8379091a013459c89591e0e014c7c08f8302721b4c05acedd016d0246026804300be2cfc01f8ba30cce008c1bc8a1b166a024459c8b3f0b4a0134011837912b200fc3338ba300860dac15f8a2881232cf42df899b09a613541dd80a5052501fe0268b3912b2010c59f803f1746199c01183790b36130c1b58b3d057e28a202fc043167e00fc5d1804d00462ce44ac8ae900fe024402f88b9016a2ce459e85bf0f1a0de457484cb071213941ae888c816b1f443a781251062222a02fcb3f0046024459e85bf1ede286c59a804d008601fc0608e771eae017c6af81b713461e3401f8667091a12e459c89591d8e37ac0428f071ae602d402680431422283c35940b591b6034415f86491b7e11cc19088e30bf61afc35988710e3222c44bb85cd0e421dfc29b8cd7016a05545458a8f1dba0c1c48f84850c862054185818b021a147c40b87610da633ac51680b79d8e0c9c3d98b391182014c77286990bca1d2c512409194362cd4026804316720b04514407f80862cfc01f8ba3009a199c0118379167225642cd84c306d62cf415f8a2880bf010c59f803f17460134333802306f22ce44ac8ae905b201142d2836b00be2ce459f804d007e199c4ac80231746010c1bc85a506d60afc514405f967a130c2df899b09a613541dd829300fe22e402f874e80ff2ce40268959057e236c59e8a1b0606130c3c6807f009a2ce450d8959057e1e3405986b312ee17343e1809080ff05fc35981370f86173202fc12512e1015e4c88edc80872cfc026803f0cce008c1bc8b3912b22ba450d8b351676166c2618b3d058225f402b80b1032202e403f8b3900ae02dc058838f0dd6192c0268959167e00fc3338a1b166a008c59d84c3167a0b044be8e771eda166c7ac837909722ba47638deb010a3c1c6b98045034e0cbc675899f074a3b7423988e30bf624e406686790f7a25e421d873b0086126402f407f81b23e047c1843b0ac20f7403f8170819b11cc471848511ae1f843934057809a2ce44ac8b3f007e199c50d8b3500462cec2618b3d058224cc4108057142a21d43594057809a2ce44ac8b3f007e199c50d8b3500462cec2618b3d058224cc41080d301c637ac0268b39167e00fc33380231676130c59e8933143635cc0698d5f036e268c23988e312b22cd4160897d1cee0de42cd88630b560c8442786431d8e121404285fb1b7e20847b68f591746123425c8f070f62015c38c8edd19ae0c9c3d980e705aa0332073c54d099a113477280530c8a150c3de86951401038e0718a1b166a2a940ea40e382fe14a4447888501b23e047c183f314f609e4438855c81b337ac0268b39167e00fc33380231676130c59e8a1b1ae6357c0db89a308e6238c4ac8b35058225f473b83790b36218c2d58321109e190c04285fb032636fc7b68f59091a12e47838053015f113438c80ae81a7286c59c8b3f007e199c0118b3b09862cf44998ba305b2011406c804d1672286c59a8b3b09862cf41608933167e166c41087b101a5036606c804d16722cec2618b3d1266286c59a86a1167e166c1bc89590f0e1e540ea8457141220ac0688a410a4503660bf852906062182069c95913de21c424189c903c2116a066cb3914362cd459d84c3167a24cc35f86a706062182060cb390e621d7411b40539d8e175c0298b38816b0d9c42740af99ae357c6f58d73096d02a67638b390b3e17943de85810fc605ba03fc49900db114402fc1e101d9014e2f188c10ba625e42448654807f2ce401f805f11e223cc45b805300be0134479872d0bf9017e0118b3f007e014c02f8b3d00da01fc2d3856b034202a402684c316721e342e687310e5a203433d829f0316193c36440a9809a284450786b280ff017c59e804d16722564011803f03b2132c15f8b3f00460de402f8b3d0b7e22f40ec84d3077601b40e887cb030a013402984c31672132c50d803f00fe230c59a81a11672256418180a5026e024432c86b281232cd4350817f021a075a03fc9770d6501b659f802306f216fc45e81fd09a60eec16a82c480bf014c50d8b35009a2ce416086330d65014e01f8023009a2ce459d84c3167a014c47888f3101a24ca029cb39009a286c59a80231676130c59e82c10c3239dc0428deb1ae62cfc0da8d5f036e268c23988e30bf60de42cd8dbf1eda1c4c7ac803f13de1afc24684b91d8e3c1c38c8cd70896235c242864300be286c2618b3d1ae606dc4d1847311c62ce40268959166a0b0430c8e7709721c6466b844b11ae190c04285fb1b7e3db459f83790b3627bc35f848d15d23b1c783830305fe33ac50a805300da02c432586eb01d2111c197844d008210ec2e9406d85fe33ac59a86bf167a0c0c3538d73036e268c23988e31cee12e422588d70c8612144318dbf1eda3b7419387b3065a02d429481930342255c223834b089a0f2427085d280bf017c50986b280bf014c76e83270f660b0c0d0842300be02c405c838f0a9a27ea02fcec71dba0c9c3d98a1b1ae63db459e8b39167e0cb405a854d099a113477285d30c8a27e42a1405392b22c1c4b688d50efa13b429b83df110500fe59f802306f22ce401f8053167a)) (q (ReplayFast.packedGroup 6 0xb54015405d830e063c50d8b350d7e192402681bf08a21cb44f78b3b10e21acc3518151141e25dc4a38307111205ca014cb3f1eae2cec0268085143635cc6af81b7166a2ccc25c883d08e6238c2f7807d0c923a2c24b8f070e1e132c3e5818300760034052805d1ede00a203fc9ef167623ac48086a280cf2cd435f8b3b15ca0364056807e809f008c03d8091009e2cfc069859b05ba286c59a807d0fa61afc4f7806703ed01fe479880d0125013e59f80d305ba01f43e98b3314362cd435f89ef00ce056c0c78a1b009a2cfc06987d30c9201f416e804f0ade285a033c59b0686125c01d86a5077223ac49d86a2809f27bc59a86bf097a166c1a1881f104221c43518151120e0c1c3bd815b030e1c7c05d84f302e500d66f58091004602c459f807b016e169c01a8b3f016e008c069856905aa0b1201ac04d167e034c22b82dd14362cd455280851ae6357c0db8b33097220f423988e30bde01f432487d3092e013c17f80a7079a019c0ad803b001a00d408c845f06aa05dc16a8128809f2cec59a8aa51ede35cc6af81b7166612e441e847311c60cd476e8e8b1e0e33ac0938729115a02e42b780cd014228442c688b712ca1d84764804f00fd033659d8aa51ede02e42b786b281732cec3c68ae51d163c1c40f882101463b2436c8a1f1ced028e37980a30d6502de03d8b3f004602c450d8deb01220c8459f807d08ae1c3c3e5800d0076060c265804d01a60b747ab8b3b14362cd45528f6f010a35cc6af81b7166612e441e847311c617bc3248e8b092e3c1c014805c809f3a2c6b98d5f036e2cd459984b9107a11cc47181270e522cec6df865308ba24d466b8ec9088e2812014c1e1067a0b6c73b83b10df200a414e884f0db21a6c764895911b60afc45b87190822107c43886590ada335c285819319d6013c119405d93de00ec0c18b3316761e34572849713320ee4329803f152223ac4808a0305b61fac305890d00520c143968943108a207c3d6858305ce0a7c02e85028163008c59f80b116760e7459f80b1167601ec05b802301722cfc05b80d3004502e659e804d03a2286c59a80b912c614cc0e783f900fa1c44000833b101a11243aa85a2817301f425a40b781622cec03d8b3f016e199c24540b794362cd4026807b01622cec01180b912c6125c0718a1b01222ccc026807b01622cec0118b3f05aa0e0c4b1849705ba0b1c59a86bf08ae25ec59d84bd0b360d0c18182f1061602dc066899301a2041435940e3967a168c0478350819b187c17a83ed04cd02e635f89e7167e207c410887108fe1acc59e88cd02a20b72058c0b1004602e40488b3f1666038c02680cd01a62cfa004cb0515520022071c04d14362cd4410828301a62cf205ccb3f0162199c16a82c4816302c405c804c816320b416a8b3f058e0c0c026881f104221c450d8b350d7e0244599878d13ce258c01184970e2a0bb43598a0f119a0be441d80d1061a04fc5548133011e20ac14d80b1060a2a3c17d83150a95034e03e87d30e2103361c58b3c8173258c2b7863914221aca05bcb3b12c2141c2de40b18e3207c2045c9ef166a23e4359407b967e0df4011807b00fa1c4203dc04d010a37ac50d8d730122357c0db8b35166612e441e847311c617bc05888f50e5a27bc35f8e8b00462cfc05c878508fe1cc466b8b3d0bfa192403d8b3f0cce0b54162407b8226257c73b881f101a10bc1038721119a07840a8807b01222ccc59f80cd004501ee7ab8ec9143635cc0db883d08e6238c22588d70e523dbc59e8dbf167e0dfc24b8f0700fa02dc12f87cb19d6061c2e5807b08aa064c0458447042e06ca066c04d143601f406640b9809a02146f58a1b1ae602446af81b7166a2ccc25c883d08e6238c2f78b3f064202c43c688f50e5a3a2c01184971e0e01f412f818f017203347ab80d3016e33ac09380d91ede038c50d804d01222ccc47a80b1167e008c03e825f031e0dfc0668b351bd61cb46b98d5f036e12e441e832108e6021447185ef01723d5c06980d90f96256435988b1141e14dc18385cb0aee0b5416240e39d921b6473b838d15221cc450b88af167617f4379887f073503664f78b3511f21aca069cf07167a3db402f839110123b2450c40cd84be27bc59a86bf06fe23d425a80bb167a19240c3871f0d3e13cc060c92d02a102e659f802300fa0dfc333898c816f0bfc03e80a7079a097a058cb3f06fe0df40118bbb00fa097c0c781f7009a2cec3968b3d0afe2142057c04d1406207c2758258814b060c3c68ae5058212a404982e513322084406829503c2292442540918e6e1c64048409385820b942d140918726008a03fce770db1010e16d88af12a100fe47588d8804700fc0218b3f00462ccc2d2804506be03540dc82d90a2e01a40268b3912b22ba450d8b3513de01fc39b820a80ff01fc0268a11141e1aca03fc63911b6034415f86b310e20dc445885cd0d161cdc430872113921dfc0d68535028225c418080a513a2197c0aa85b10472212454d403f80862cfc0118b330b4a01141af81b905b2013459c816703d6139c279803f12b227bc02f807f1422283c359407f91b60afc3598871116227240d6853710360c1c2bb851880bf256450382bf1451010e0118b3316760b6459f81b910ed00fe0498b3e8047013459c895915d23b1c59f8deb010a286c6b98b350972) (q (ReplayFast.packedGroup 6 0xb545a5876b093e0e84020854502ee1c1c23080e504ee09b205dc00d01761b74451815c81770584030823080c70de40e7836b16722b8c4ac80b9001e004c05d84e30c9e018c39981cf017a132426c40bd839e0de459c895915c60dac05d84e30172034459c8ae3001a073c1bc895901760dac15b8edd072202f4332865f1eae0f8c7838dab06ce36fc1b78ec7031e0b546f5894119d6270406388ed11c6086406982d50e6e17a2069cd73074a19b442785d9019a39dc24288cf064e177c4bc8d5f0f7a011404b876c80c72cf43e583f10d9e1fbc0c383890a36197c33280d500c6070407882f303c2153c40c40d1801e004c7b688e70f961fbc1c48896819b2ce41d480dd06e102f60e783790a2102ee0e7800f0026199c2c8406381aa018c1c4839a81732ccc2d2846e816f003446840b3820e1de2058c78111d203e2057c00d0e81029e47588d8814b197c0c640a1938a213a049cedd09463b942c287bd044a012c1f784651209024630b825e810b36ac4e080c7074a1c346b98b351666357c25c85df12d1009e098866d1b560032012c35d0b7e009401380fe80ff2ccc17180450b4a11bc395823f03d901ee333857c804f00c4013406b811e0ba4311826880cf2cbc38c404f8bae230402740519dca1494028404f9216136c027405f923a11ac2eb405d9ae6056459a402389d2008a027c7b30f7a17b443986e5009d01460d8831f0331013e46e85310331008e34d8edd0045009e01383d4809b16a41ed4043967a15044bf402f889a014a015cb3f0b2a16cc286400d801a1cca014c667052d008e33580b300a10036027802f009a2cec572802b01222ccc0118b3f02ea199c014849707ee01f402e82c3001a0bc418084ff03c2109c02182d509be15a439c404396762cfc0268ae5140e125c599800d068a29c4537817509fe07842ca85a10b4e199c1bc8a1b166a1e3c175860113d608845a58043076a065402382a5060901760e881cf13ae1c42006c04d1676281c59f866706f2286c59a85110a2a0eac01d800d00860f0c1d8404f8056008c1ce8b3e805f008c0158029167e199c1bc8b3d07fa0d8c03e8710805702440158029004600bc59d804d14362cd459982c1009e1cc4172897d10a1013e59f807d06f2166c1a189bf07921c3a017cb3f128200ac01480911abe2ccc0118deb143633ac093805d1eda013c50d8b35095201f40268085143635cc0db8b35097220f423988e30bb22cfc1bc8e77137e3d5c017404f80ba3db40118091166600a40158deb143635cc6af81b7166a12e441e847311c633ac093804f009a02142ec8a07167e0de403e82350e221efc7ab80431cee00ba02ec02301222ccc014802b1bd6286c6b98d5f036e2cd425c883d08e6238c6758127009e01345038ae505822cfc1bc85bf117a0174269807d01a6056c3078183068a0b9452484e280bb2cfc2df80d303f9013e02680850bb2281c5728b3f06f2125c50d8b35174612a41588e7700fa013c026807d14362cd42548b3f098601742b480a50f9501760268a070c920d7459f85bf0f1a2b941bc84970e1e13fc1a281e1149229dc37f84e3034a14e41ab8894809f3db40178f570686166c4de88e504ce0e0409784b509b20f041de816302ee027c1fd845f0c9e138a017ca0705620cd41c88f0713fe017c764402b967e00a459e85bf06f200ac011802f01a6176a017c0911666013c43d8a1b166a013459f8029167a16fc1bc802b117a00bc26983bb0996130c59d878d0046125c36b830503c2135c2b582d50589013e0148b3d005e2cfc2df8379005622f426983bb004601f4380815a805f00ac0148b3d167e16fc01180d303f900ae0488b3300522cf42618b3b167e0de4011849706ba01f401584cb0ad21f2c0c1803b001a02bc1e383b08057013450d8091166a00a40118b3d005619241ae8b3f09862cec57285bf06f2125c38780350d8e223429680cb0076003401782a9009e2ccc3c68379013e09ec3dc8177058e13f44b782e70421013e1e88504806b2cf42df87d300fa20040ad402b812200a40118b3f167a16fc3e9807d0056032c1dd87cb100100ae03e8b3d09862cfc01587cb0e321c02015cb3d0c9201f43e9835d17462ccc59d878d0b7e0de424b838910021b1c35d815b007600bc4b78177013e1c6431b86610572091a014c737009a286c0488b35166600a459e8aa505821afc05686b28053008c59f87f5167e008c06980290056159416a82c480572cfc01485950b42169c0488b33009e2cec3c68a1b1ae6357c0db8b35097220f41908023092e37ac015812711ae213c675844b05460a641708cd7169602f443d84a1060a04ec02e402b943601340118091166602c403e8deb1ae6357c0db8b35097220f423988e3010a17bc01a804f005200ac01187190e01017635682a080572cfc3e9815b031e019c7b78b3f0b4e2cec3e9815b031e02e42b786b28053013c01a8deb1436024401180b1167e0c8403d802900561c64380402b809a2cfc5998a1b166a1afc03f8d731abe06dc25c883d08e6238c03e86490fa6056c0c7818700ce205c0158ceb024d00ae73b8b3f0fa6034c307857100fa056c59d804d010a17bc74584971e0e3dbc36c8ec900ba0cf42158411144201344f78719167e1f4c069807d02b61c7c0c78a1b166a1afc3248497104221c40a8830700d6) (ReplayFast.packedGroup 6 0x2b416a8667011502b659a81db0d65028e5978718813b1ccc59f8667013a073c0e883ab0499027646882d5167e199c39b82c48117071c44c86f0809733ac374404789de093c2d3819e806f0c0c44382ae805f0d9c6df8dab1382031c47680b2801f00341b38dbf039e2d040c782d51b56003c764802f0cbe1cdc39987190e621cb42f48deb19ae2cd46b984c103d21c3433688e3109e027405c84b9006e022c2428b3d015a39da01bc00f005e197c39987310e5a003416a87370bd22cd404e81cf000e023c4128f571b7e055c7648f0701461c640c786b306b237ac05a830311e22d044b5855d13de02c402386c30d2e03f401b8dab1ae607a466b84c10e1a238c0a683670cda213c2ec8b350d7e33ac4788b4112d6283c32c89ef0faa20ec00480cf1cee02e41c984850972195c6af892b0c5e1ecc26684db0f7a012c3ad811107fd012e681875303e61bdc192881d1ede012a01bcdab1ae607a466b84c10e1a238c0a683670cda213c2ec84b9006e022c3d5409d8d7e3db47b78aa50139028e0518b3505aa0bf405ac7370e660b1a056c1c30d65028e0e780a30f6202e2051c18f000e003c764802f01462d041c880b50e5a21c47b68aa50d7e27bc332865f1e0e003404782d5079e0d9c6df88251eae073c6d582e50906057c39b87330f02078445780ad0bd20d640588deb19ae1af473b8ceb008a1edc0a781ab010a21b40ce85fb0cd202ee50e8604816b028c55286bf005e197c00784bb16661ebc3d8872d013b2d040c782e5001a12ec5998a07000e023c16a83cf10e2120c0af87370e321b0c0f088af015a0b1c2f481010d7a0c0c455830b013a297421640a3967a3dbc25d8b330f5e12e43d8872d011737ac0068dab0976357c0db80c711da238c4a08ceb020e05341b38dbf0cda213c2ec8b41031e0b9401786650cbe3c1c0078ec9000e023c16a88251eae21c40af87370e321b0c16385e901fa1a5c1788d730c5e19a404580930c0a1fe401b409391c20514210408b8bae1c5c2358770806f3b7427483351272288a017c1cf05aa1cdc39982c4801f1ccc5a08007001e00bc01b84cb140e00d201bcb41039e00340178379017225645718007011e0b54412800f0026063c1f180370c661aca01bcb3d0f9616fc3f7838901aa037c051402f9682073c00680a71cee06ac6f58dab128233ac4e080c711da238c2fd80b9000e256478382d5011e055c1b38dbf1d161be401780370da218cc45888f10a6e2cf47b787190bfe0cd425d8cd7166a35cc1d287b70642357c25c85df0c5e162c0458edd11fa178447d88d6811716e446482ad012500de0c786b2805f2d040c78a0f0d65001e0e78b41001a36ac59c8ec70e6637ac78380071d1600bc2658a07167a3dbc0bd8dbf06ce25040b283f119d6357c7ab80a71382041c73b80c70e1a19b437788e305ae213c37c80370d361a642a985e30e061c643d988c1016a335c2c284890b121ef443685930095018e38682d6806f3a2c47186f91b7e061c336884f0d36014c01b8418805f2d0459c873312822564571818f09c60f8c514800716822ce40068733014e39dc6f58dab19d6270406388ed11c60d9c3278dbf1d8e2cf47b78187097607046af81070cda1bbc4278b41000e073c59c8733014e39dc745869b07e23d5c009800f0f9605ec37c81ab0bf63c1c0c782d50e6e1acc43082c50da20c0432f8311126202d2003cb41000e018c5a0802f140e004c0078b3d0f96001c400402f805e2d0459c895915c6063c06683e2805f00bc2d28d5f0b3639dc0d58379039e02e42d3800716822ce45718a070f1213bc1c88b41140e00346d581b7018e3d5c59c81cf0e6625647838deb15c63b1c16a8353056e36fc47680d11dba0d9c4a088e319d617ec3b081070cda213c46785df034635cc66b871b0bd100be0038b3d0026003c3e58800800f2d0459c81cf001a1ccc7838deb05aa36ac2df85c9167a3db46b98a07072207a400385a70aca158c16482c5058633ac1d2870d029a238c1b38dbf0cda213c2ec808b1eae02ec0c5867502ba017406a886d05e619a473b848d005d02ee00381cf0e66159416185c908ae0c0c05d830b0d7e2cd205dc1cf0171022e0b484f504d5001e0e78733000e15c416a87370589001e5a085bf167a281c5de8b39039e00344ac8ae3031e0b5428a86ab06a6033432780bb000e11440b489b302c6078427c8171108e0992013c8710115001e59c8ae3001a073c05c80630b7e2cf41bc836b10ba3d5c6d585c91ae607a41c88f6d08ae2564763818f0d5615c427187cf113e3c1c6df88ed0c9e2c0c76e80bb019a114473b800703c206ac5458095148e02f44e982790bf2335c18b8d5f0f6e009c2258deb0412189c2fd88ce817b16fc59e8a75151e2a2c2b8865f0b922cd42e285b508ae2ce40c7800d06c203b41cf84af0baa1a4c06e84b1166a209c414836d0d6a110c3e081151375001e59c80630b7e2cf400681cf01720de41b587890ae2256457184e30c9e1f3c05d8edd160636ac2e48d7303d223b46df8f07113e197c42e8f5706ce2cd425c83911eda17142da84571d8e0b5473b81ab08a2078404a839b148e29bc06a815d02f202f416a8007051609e436f86f4817b02f431a829119d61bd43b083a50dbe19b44e982790bf2243c66b83171abe17ec0fc844b1bd6233a05ec00d0dba)))) (q (q (ReplayFast.packedGroup 6 0x33ac00286bf0e321b540178cd70cda1be4025858b0d36016c23380531eda3dbc2128a4f154a296c52489270a6a0fa4441403380aa011c01c873711de2d0405e8b3509722ccc3018d87014e1c642ae89d50b4a01143f6803280cb21dc59d405b89722ccc022823b1b12361c4cb8603083a1dac0198089051e027c23c80be80ab00e402388ef017a2cd425c8b3311ea1cdc02a800f0e3215744ea80450121015659981b905a621dc59d4047817a2cd425c8b3303720b4c042403d807a199c05e8b3509722ccc16981b9010900f602a80bd166a12e45998039007a011c5a081b915c610942718b3d099616fc48a4055817a2cd425c8b3303720b4c43b8b3a808f00e447780bd12b2253c2aa8b410c822cd425c8b410c5a2ccc42182150c1a36246c3899709722ccc11d80b30c062444180841700ca22aa01ec0bd166a12e459981b9001a00e4169868d0c0624442d2804501720de443b819f167601cc05e8b3509722ccc0dc82d310ee0de4022800d0072180c488803d00aa02f459a84b9166616940dc80b906f20b4c43b8b3b00b6193c01c823b1b12361c4cb802108fa011c42b8b410439011e1eb849d0926275459981b905a621dc59d85a506f201b45a086671086011c45d80ed12ba18b4455404788a2026c0f0807701da253c4ae862d016611a201ec8bf00ce2d040438047081600f2039cb3d09f616fc5a0836b15c62564046809d0c16196c04083a103c222fc01e80890a6a10a44448125041e25c436680c907761f2c039409d80720de44ac80bd166a12e459981b905a621dc59d8ae30b4a0dac022819f001a180c488809d011a02f459a84b9166606e41698877167600e45718379008a16946c48d8700420f5c1f3806d08f9027645f803d00de10a4311861d13c60342039c0730a31023601c837912b202f459a84b9166606e4169887716762b8c2d2836b008a067c340868d13aa125c037817f117e0f5c036406f967622e4452853480db25643f8806c80ab02f459a84b9166616940dc80b906f20b4c43b8b3b00b601140cf864f007236246c380550042020423e806f0cce02f459a84b9166606e4169808480df2d045038ae312b2182c3f84055817a2cd425c8b3303720b4c43b80b9008a003401c806f117e02240338b410cce021c023840b080e0154081880f0775019e59d8a0715c6011a02dc0bd166a12e45998045001a00e416986810d1a180c24b83e700de064402d815300ce10543f440678c9e1d5a02dc497011e00341dc877308520eec081805b0f6900e601c8066810f132c411403980722cfa02ccaa313d500e659c808d081602f459a84b91666244430182a900b22d0401c800d045e2cec5038087011e0b4c346809d017a2cd425c8b3305a606e4046824b0e9102763ed80d5092e10d40f085350c760644420408d967224443018087011e10c202cc0871672003405e8b3509722ccc169849700b1021e59c8087017a2cd425c8b3f166606e405c408787f236246c380bd166a265c59c84b916662cfc04783f5010e023c00682d3081202bc13483bb12ce124405281a90cca2042043c6cd0e3100e659c885f001a02f459a84b916660b4c01c849b09222cfc0dc846701a100e605e8b35167212e4599885f05a6023c39b808d10be02f459a8b39010e2cfc25c8b33167a12ec01c83f8811b03e438c40879672217c00680bd166a12e459982d31b0e119c0438021011a1b7431181df03a6027459f408790be2ce424b80bd166a36246c3899709722ccc59c885f05a62cfc59e84bb014a06e4037808f047602143328487086a0ccc42f83bb011e003416987330e320b2c36681dd02b61f6c13983e080b32ce430a808f096610cc043805900dd027604780bd166a12e459982d30c06034438c809c81a312e459982d31b12361c4cb841d1156199416681ae817b02f459f40cf85aa0bf405a40cd86822ce205ec0bd165e1c6205ec2d505fa02d205bc0c9009102ce24f84a48163138c3278228814702dc6d58ceb0daa19b4050409d89221d9c49180f6811700543ef40858e6e1ccc1624051816202d44fa86b2809323443998003967e2504001402b8f9a1a82001cceb1382028c0068dab018e161c02883a50e1a36fc3368367121e2784001863f166a1afc6b98b3f09a20b5404e86671d163c1c39b87330e321cc439680b50afa0b1401b82d10d0637ac66b83011666357c02e81cf03a21c4439484b90eb2090c0008401119216e459c8ec702be181c267858f0bc61a3c2f58f570eba18343d985851ede39dc12f87a90f7a00ac450814f0b3e012410f83ef04fd014659f80030cce16b2001c0a3167e199c0568b3f0cce028c16a80030e661cdc1624003814600346d58ceb1382031c1d2870d167a2cd455286bf1ae6000c59f809d01163b741c88f6d0b0e199c78381b9039e07440d08b331abe021412484230972177c4f08dbf06d212b41b3898d11a6162c59c8ec71eae0e3c49c89cd0cf21ccc3d987bd1bd617b4439886d11ba1a3c0284003967e2cf400180b3166a2a9432080bd0372073c0e881a10e222ccc12f824907561ae4294833103160c0c40540bd967a02cc59a8aa501462cfc35b83470cce02f406683650d65033659a8aa50e8e0d1c24a87970d6502f61818887058502ce0518b3f0cce02b2058c7370e6607ba056c2d5072e03ba045cb3d068e) (q (ReplayFast.packedGroup 6 0x25241dd40a796721c641c9406d91a2036459f80d1167623c406980d50d7e01b452e8a57014e0b5406d83030169036e061838481b3234459f82d505fa02d206ac8d10e660b5459a87370bd1034e4688b3f05aa03544688f6d167e0b5406982fd0169034e46880d11676027c1c888eb1cee06ac3998deb001a36ac59f894119d6270406388ed11c617ec7ab80051ae60e9404c864301a623445528b3f0d7e034416a80d91676029c47880f50d65036618583030169034e6b08f070bbe000c2af879901a5035659a82fd0169034e22680b081a323443998b3f11e223d416a883901261c3c26484c7097a0eec59e85e9058e0c0c44e86b2818b199418081fa817f010400840b7855210e2059c86d016d02767b7809d0f7a2384059409391a20b5404940a18d36014a005c7331bd600346d5800b039202842ec40bd8c26234202fc05f167502ee39788d08173234432f86210335025646882df0456052404840218042007459d833f059d017e0b484c90d3901264f6866900be0122046c04901190096012809480ab009402a400f804a003a003c025000d02a601280a8816f009405d4053804a014a004c02500122d02059c02512f1022e012808a816300942e94077804a01da057c025107502b601284aa80cf0094033405b804a016a053c025057501660128058814b009449e409f804a1dda04dc0250b450216012886480db00941a94051804a0142025c025009500a60128028802f009400b4015804a0052023c0250f9100e627180258e66234401282d5167e199c39b80850072073c0e884dd008d01a62f1809a809b262c2f3832900d901262c284db167100fe02e886c806f218c0df8451009a24fc1ec861a805b0c9c417892a804707cc2ac4003967e000c41a8667009202dc59a81a9006e06140114003872218cc01f87770e3239dc39b80028047009c5994003967e250467589c1001a36ac063858711da37ac47189e119ae36fc16a8f070bd20b1c26083030132000c44e86b280072cfc00682d50bd235cc74586f919ae3b744a08ceb000a37ac6d58b331ac206e41c9862f10ee01a476385b90d1e165c1568f57064e008c01687b31316000a046cf570f7a084c7b68b3d16763d5c1c8808c813b1ef42c08f5916762cf47b783130119026e7648b39066a24aa04ccdbf0f150156154817700aa02c201acb2f00fa2cf438087cb006902563ee861311a1024e59981b910ed024614582f6811b17b42e1806c811716e4505404f8bae013c50640718f360e62001c9f30006086a008c011165d01b6038806d0be502263d28b2e80df01bc59c40878126234203dc14b11a101e60dc8b3e80ef23645a0406985aa01a203ac00d104901ce00689b280e301c40cc400d801a2342038c22d000614c2027c003009d00fe01f8b4080db000c372406783b62d0202dc857168101662418b4080ab1fcc5a0405192d62d02025ca0f1681011e001824c805325645a04017940e2d0200aca111681000e0018b3e80230b5404180c901f1000e0018719165d000e333800309ba137c1dd802500721cca001c73700a21ccc33382d50e6e045c00a84010022234c59d8049002e00a459a803700062cf402c82c5008e0684294804b0d7e095a028c0250cce1ccc01c40298cce0dca012c0c900f1000e33384d1000604ac59c4003804a23440014025804a23d433380290ce22cca015c9c30cf900a633384d100a22b8c2df802511ea256448b802911a226bc45e802b084e07844e180ec80530154014402b93e21e3a014c0290cce1344028899d0b7e00942d68b3510e21eb448d88f310e224642fe84050f0600ac2a340558cce009447a81850b7e22f44d7891712b201544e1802480ab036c03a40298c22199c1448403080200a2028c0250cce2cec47a86110b7e26bc45e8646804b199c033805509a2199c31e805b0d122cec39b806d09f62ccc012866709a218f402d8689167627a418c895900a20a9c4ad86b314b61e7a012c4fb166618f4268894d08a6134402d83790b7e015439b802503c222cc4db878e804b199c268863d00b61a2459d899d00aa1cdc4f483190c0e19744ac874f073615442a4878306f2015416a855d0e3212643d280b5010a1acc03881cf03a200040598099004a05da036c049010615d2033cb35038e0802032c9d10ab9016e02a82d50cce100420187110109014602a8ac50c7a0b5426889590cce021402381cf03a209242c7868900a226d429b8a4b0129014616a805080ab1c64597404b96722564184843d16760784571809514e218ec44080ec80070b5433387330e6e0b140e8800300960eaa001c66705aa1cdc39982c5039e0744025800316761844454404b8e66199c39b82d5058a073c0e88015010621a2013c89d004d011e3998667166601ec0dc8955019202e4373403d8fb22cd201cc2d50ed100ce29f81430f4900be39b87190e0100b62cf82228027199405640058026001459f4013965e1c62002c00d017a2cd425c803d000a00b40248667166606e4009808b0e65001605e8b3509722ccc0dc82d300ca01540238f070072199432f8b41007a3a2c05e8b3509722ccc0dc800d1b560b4c11d8d611b12361c4cb8681100e180c1138ae3006623ac6058e770b4a01143818877035636fc0cf8f570bba0d9c00286650cbe031431a871d025a1dac39280fe800b) (ReplayFast.packedGroup 6 0x3b1c04c8485005a190c6df800705aa0b1c18082f11ae6001412f837901060acc0088e8b0d2e01141c3869b1abe3a7c460862f00a62284043865f0151004e0098019003600744d28041028e022439380310abe0ec422685a100f6014a009c8d1167239dc0d58deb001a36ac4a08ceb1382031c38688e30bf63b1c242802d008e0b5416383010026357c0dc80450b4a15f4040865b02d603e43f6865f03c2097404e852b03ea015c04b400f91a22cf459d802100e6166c1f884bd001e1c3c021825f017e05da009c7b31bd600346d589c1018e1c344718d7319ae3b1c59c8367000a18bc266844d00921ef404e804d0f42008a004c8d1167a0c0418182d50b3612f4007870f04be020c34b8008801f23442cd80b9167a12f416a845702a20c2c183818b134e00cc0b9400b91a21ccc16a8001167200a439b82c706020bc418180030e621cb42ae849900ee0034013889d06f2016451481e11676166c01b400191a21ccc16a8001166a2cfc39b85e88013234459e82d5001a01cc2478135097a09c413a80c10a35000639b88d100022cfc004800b167a004c03e800f0fa6056a009c029004a2cea005c8d10002014459f873305aa17a41638303015a2ccc44e8a1680131c643804001967e2344006808f05aa000459d848f00ea01f4001838300160c04361855d047a234400682d5011e01d431289cf13b202f406683f901961472000c8d1001a0b54000864f0c922cf459f801708f609d405a400191a2000459f807d001e097a000c73711a21ccc59f82d500120b1c13980030d860a3403e808f13de003c3c08697072a0aa400a800107ea156c00986b300ce118a00ac02f02b5004e1fa83330ee900260178009167e234400682d5011e09a4205809b019e234416a80b5060601f400988d1001d004e0ad800101860aac359400991a2003416a87db00fa000c59e8f6f0026002459f855d0e6e00544688b3d0e6e0d7400682d5011e09a4001840d08361b043c08034802b00544688733001a0b5459e85bf058e0bc4062806b08ce00d4370803b0759005631887cb00c211640ad4009967e2344399800d1b5637ac1ba8ceb050e35cc36a809903d223b44718e8b0e521afc4f782d508f605342ec80030d86119c0358071011e09a4205848f1eae1f6c6df80051e0e15743c08737016a0a6c34b80f906060bc41808087002a079c6af862f1192022c0588ec9001202bc4ca899300ca25d43a985130e9e1d8c09e4015815a2cca009c01500961aca005c8d10e660b5439b82c68007271c59f88f10d662344055801300162cf42df8e8b11d639dc3998deb001a36ac4a08ceb1382031c2e083a50e1a238c37c8b350d7e018c7b788f111e6000c59c845705aa02d478383030056029459d8f5901260c4c337867f0216026400f8703014100ae59a86bf01ea036a005c8d111e21ccc0018b3905aa1cdc05a86b30bd20c0c155889d0342030c02d809a8007234400988f50e6600341b38dab05aa37ac0478467167e250401e8ceb1b7e0c0c4e0836f058e031c4c78f0711c6086400188d10e6637ac0068367167e36fc6d5894119d62704063898f11c60b5401e8303058e3c1c00985c90b7e35cc1d28b3d1eda19b404c800b00d22cec4758e77092e1234321804f001e11344c4803e80073a2c2f788eb092e39dc37c805f13120eec6af8337020e026434d806d00061bc42e085c70cbe15947b681bf075e114407083bf01ae335c2478055009e080c04887a880072344399800d1b5637ac4a08ceb074a026416a8497058e36fc01583bb00062f3437e400391a21ccc6f5800d06ce36ac4a08ceb1382031c4c788e31d1639dc37c836f043217bc0658f6d07f2000c468800d011e244c05d80b680072cec7ab800307223b2402e406d967a2f344688b3d0dfa0eea02fc8d1001e017a034c8d10192032c16a800d130900f6468873305aa23c439b87190d6617a41c9818f1666227401e8b3c809f2cec7ab83910162013c04f8ec880ab23443998deb001a0d9c6d5894119d62704063898f11c6260c10c8e770bf6125c16a8467011e001459a8d750bd21bc42e085c90b8e16dc051865f0aca3c1c745814f0c861a6c39384ad10da11d4034802b0776262419b8d5f08a2072c1f284a3091e0232015c8d1001e017a009c8d1167e034459d800f00262cf4015803d91a201f44a4802f02b500ae4688b3f05aa00ac18180b4805723443998b3f1282015459a86bf01a22cec59c8047181600ac47888f30e5a270c35980a5010a03cc07a810900de075c01e87a7166601e43a3405591a2004c3998b3f01a22cec00782d50bd21d7c1dd401391a2029c7b688eb00da2ce424b873305aa0034233808f1d92034459d8391002e2cfc0078f5711ea02cc2f4801302fa032c1dd83f9087e0cdc21b805508da06fc04a83d2816723443998b3f128223ac0068e77035637ac6d58ceb1382031c47688e30bf636fc16a83a50132190c02e82c7060602b44788b33113a1aca056c719072501764688497167e25046758e77001a0d9c6d58deb13123c1c02e80b2814f029c468806d16721ccc16a80d116762cfc00785e912920eea053cb3511a21ccc59f806d1672034459d800f05aa034c4688b3f11d601b459c849701a22cec0078303014e2a9435f80d116762274185887114ba037c05640a79666262405340d3858e))) (q (ReplayFast.packedGroup 2 0x1cc4396855d13a61264324800f000e00247ab808511a2000459c80471ede2cf439982d5058e0c041788941000601dc73b81ab1bd600346d58ceb1382031c1d2870d11c617ec6b980290aba274c66b84991e0e001401c8dbf0132190c00988d1167206ac6f5800d1b56250467589c1018e0e9438688e30bf6) (q (ReplayFast.packedGroup 1 0x1ccc16a87370bd1001600389ef0009001e59981b9008a004403f87370c6d0016468800b167a2cd439986bf05aa000459c80290e6e0b1c18083030006) (ReplayFast.packedGroup 0 0x167e23440008b390052000c16a80770aba12644e9800511a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400080080000040000088000000000000000480200008a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400080080000040000088000000000000000480200008a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400080080000040000088000000000000000480200008a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 59, 77, 87, 90, 155, 159, 182, 207, 219, 234, 250] 0x4000400080080000040000088000000000000000480200008a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
