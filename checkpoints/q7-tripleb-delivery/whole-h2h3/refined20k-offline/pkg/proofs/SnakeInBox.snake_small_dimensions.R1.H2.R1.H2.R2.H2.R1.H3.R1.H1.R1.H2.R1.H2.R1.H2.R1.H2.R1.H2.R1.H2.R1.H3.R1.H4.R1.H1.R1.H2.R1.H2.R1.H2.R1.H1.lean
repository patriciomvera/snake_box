import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12581a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1a224446889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10e615266)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ee1dc39867) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xbc5712e0)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12964b276)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61ec39833) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe6dc638a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec5b8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1378be)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0x13623445883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x102dfe260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xcb58f240)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x136e664ca)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x108a0f) (leaf 0x144858))) (.fork (.fork (leaf 0x107147) (leaf 0xe05b9370)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f44087d)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x113e2043e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc60881)) (.fork (leaf 0x2022043f841) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfcdf23e2)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xc3d802fe)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13165b27a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1d439835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb355f2bc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x121e3c272)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e27c4788b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10960b264)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xd2d9e33a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13be70280)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdd5b324a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x110e1a432)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12e8ac)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc05792f0)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12d653278)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14785e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea5cd252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11de34270)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44888d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105603262)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcf597242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1408d0)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61dc39833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe3dc024e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c5b897)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1368bc)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xffdf825e)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc758730c)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13466127c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ea1d432855) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x125643484)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x133836)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd65a5348)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13ee76282)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239464869)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdbdb035e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x340580a012223846010) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10fe18268)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e434839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf85e925a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x11d80a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13c8c8)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x129822)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac668cb)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11be3026e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2444688b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x103e00260)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xcd593242)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e684ce)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be33c4f88f)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x114e22442)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x7)) (.fork (leaf 0x14622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfedf625e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11f88e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x13365f27c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5563234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10a60d264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd4da2246)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13d673282)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdf5b724c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x111e1c436)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x110a1f)) (.fork (leaf 0x102a03) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfbdf025c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11e88c)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d439855) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12a8a4)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb155b2b4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11fe38270)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19222424809)) (.fork (leaf 0x13e2444788b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x106e06262)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd159b244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x13ae6e280)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61dc39833) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2dc578a7)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x117e2826c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x15226444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1308b0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x120890)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13f84e)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf21dc33837) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf3de0258)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb956b236)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13b846)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x16224447889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd85a9248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x140e7a284)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4728c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1942a845)) (.fork (leaf 0x1a228448889) (leaf 0x15787e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x134838)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf75e725a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbd5732e4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a64d276)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61cc31833) (leaf 0x14685c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe7dc8250)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11ae2e26e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0x19626c45883) (leaf 0x150870))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1035ff260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x121812)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1376674cc)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12781e)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3345688d)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x114621440)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x5)) (.fork (leaf 0x20220430841) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12f8ae)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc4d82302)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13e8cc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xea1cc32835) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xeedd63aa)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e23c4580f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x109e0c264)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x123896)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x141852)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xde1ac2782f) (leaf 0x145683286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12689c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x20238440861)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b9))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11161b434)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfb5ef25c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc157b2f4)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeb5cf252)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc728e3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11ee36270)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1322240c809)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x105e04406)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x122894)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13a66d280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc29833) (leaf 0x1458da))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17a2d4568a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11762726c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x6604c)) (.fork (leaf 0x15224444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc8589310)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e6227c)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf21dc39867) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c828)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb8569236)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x126645274)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622b41882d)) (.fork (leaf 0x12223c46889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10ce12266)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x124898)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x142854)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3b47586b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0xdc5b1360)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x110619430)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf95eb25a)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbf57723a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda19422825) (leaf 0x12c651278)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe95cb252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a8d3)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x138840)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44688b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x131832)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xce595242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1386694d0)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe2dbe37a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3545a895)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x115623444)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xff5f725e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc6d8623e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e6027c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1d432835) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf0dda256)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xb6565234)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x124e42274)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ae0e264)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xd5da4246)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13de744e6)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x146685286))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xdfdb824c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11361f26a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc778df)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfc5f13e0)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc357f23c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13065927a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d439865) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xed5d3254)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1398c2)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4888f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1328b4)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xd1d9c336)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13b66f280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61ec39863) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x118e2a26c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1025fd260)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xca58d240)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13666527e)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfe1dc39837) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba56d236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x128649276)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc1b833)) (.fork (leaf 0x14224446889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd95ab248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14167b4f4)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21bc3584f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12589a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda19426845)) (.fork (leaf 0x16228448889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12d8aa)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbcd722e2)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x129e4c276)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e61cc31853) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe75c738c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11a62d26e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2402803004003004)) (.fork (leaf 0x19623c45883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x102dfe3fa)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xcbd9031e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13766727e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021c434851) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba24c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023fc4087f)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11462126a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c460881)) (.fork (leaf 0x20220438841) (leaf 0x14d86a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12f82e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc4581300)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13e84c)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xea1cc32855) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xee5d53a8)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12263d272)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1540e815)) (.fork (leaf 0x19e27c4788b) (leaf 0x153876))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10960b414)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x123816)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13be704de)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b3364)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf61cc2d853)) (.fork (leaf 0x1aa25449815) (leaf 0x2b7))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11161b268)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023e47a8b9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfadee25c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc0d7a2f2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12de54278)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1478de))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xeadce252)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3ac728e3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11e635270)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44680d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x105e04262)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x139e6c280)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x116e2626c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5d03a)) (.fork (leaf 0x13224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xffdf83ee)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc7d8830e)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1346614c0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ea1d432835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf25dd256)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb7d68236)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x125e44274)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (.fork (leaf 0x11018f) (leaf 0x15587a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10c611266)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x124818)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13f677282)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239454869)) (.fork (leaf 0xe21bc2782f) (leaf 0x143856))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xdc5b124a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe16c2784b)) (.fork (leaf 0x13625c49883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x110619268)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x11d88a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1298a2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac678cb)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11c63126e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0x19a2444688b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x103e003fe)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcdd94242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13866927e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1cc29833) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe2dbe24e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de33c5788f)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11562326a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x87)) (.fork (leaf 0x18622c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfedf63ea)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc658523e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f4bc)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21d432835) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf05d9256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xb5d64234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x154878))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d418)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd55a3246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13de74282)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde19c2782f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdf5b736c)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xee1cc33863)) (.fork (leaf 0x16e27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13583a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf03de)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc2d7e23c)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12fe5827a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d439835) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xecdd2254)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb1d5c2b6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x139842)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x107607262)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xd1d9c244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13ae6e4da)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 21 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 36 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf61cc31833) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe5dc4250)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1722dc5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11862926c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x6b056)) (.fork (leaf 0x19226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x101dfc260)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13f8ce)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xf45e1258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb9d6c236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13b8c6)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a224447889) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10d613424)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd8daa248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14167b284)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdbdb024a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x1a22c448889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1348b8)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e43b859) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xf7de825a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbdd742e6)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13c848)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61cc29833) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe7dc838e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x10815f) (leaf 0x11b62f26e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1035ff3fc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x121892)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x137e6827e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xee1d439853) (leaf 0x148689510))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12789e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x85)) (.fork (leaf 0x12622c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfe5f525e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11f80e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x132e5e27c)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12b826)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12363f272)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0d416825)) (.fork (leaf 0x19e2bc4788b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x109e0c416)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd45a1246)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1418d2)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdedb624c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x111e1c268)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10ea1b)) (.fork (leaf 0xf61cc3585b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfb5ef3dc)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11e80c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13d8ca)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d439865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12a824)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11f637270)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15222414809)) (.fork (leaf 0x10f18d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x106605262)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13a66d4d8)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x128820)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da394568a5)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11762744c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x130830)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x120810)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x134e624c2)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf21dc39837) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12c8a8)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb8d6a236)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x126e46274)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1622bc1882f)) (.fork (leaf 0x14224447889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10ce12422)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd7da8248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1428d4)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3ac6586b)) (.fork (leaf 0xde1ac3382f) (leaf 0x144681286))) (.fork (.fork (leaf 0x103145) (leaf 0xdcdb2362)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2644a893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x110e1a268)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12e82c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbfd782ee)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12ce52278)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc6a8d3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1388c0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0x19a2344580d) (leaf 0x151872))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1318b2)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xced96242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x140850)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61d439833) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe35bf24e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13683c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xff5f73ec)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc758723e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e604be)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xea1942a835) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf15db256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb6d66234)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x125643274)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xde19c17827)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10ae0e41a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4346)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13e675282)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x146685508))) (.fork (.fork (leaf 0x101147) (leaf 0xe05b924c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e440879)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x113e2026a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfcdf225c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc357f2fc)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x130e5a27a)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d439855) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb2d5e2ba)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12163b272)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xda1341680d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x108e0a264)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0xd259d338)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13b66f4dc)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe65c5388)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13783e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x11e23445883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1025fd3f8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcad8e240)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x136e6627e)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xee1cc33837) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xbbd702de)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x128e4a276)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16224446889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x10de14426)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd9dac248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x141e7c284)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee4200842488e3336c2388cdc84fb33ac13e8cec89cf244c18d44d790621b3440d44d58c26184411444cf8eda133a045c60f0c1a08a200cc0190115133e3b5822889971ccc39a88c8898b05ec1164183830608a2261c39d120a0e7a25fc8bd02e612fa260c663116512fe2328450897b1a0c32f44bb906212e642184b78d9a206a14bc8b7052e241c1494297852e22da25ac6091179122e13e848a896714a445d44b18c1212a2257c44d117912b61cc83a101260ef411544ab916203ec207813c890b092424241e98f2607a43cc44a9911618c2253c0fb0755129639b87310459128e45d8799111e0d4c22a44898f461222250c32d062a127616982d5044d12263d3822c890f22c440685ce890b0904113448188fe120431b446b8eaa1d64114445f8e5222da22cc2cb058e089a217c24306410b4616882cf044d10ae14e82a30455108e6868d1c85b70b6c5b3441985b62d9220bc2db16c50ffe16d8b6087f70b6c5af4285850a2a021fcc28514fd0fd61428a7c87e70a1453d43ef850a29e2144c28914e50fae1448a7087c30a2453743dd851229b21edc28914d50a361468a5487b30a3452943d7851a29421eac28d149d0f2e1468a4c878b0ce44fe43c3867227ea1cbc33913f10e4e19c89f687170b644ed430d861a272a1c1c30d13910c3e18789bc86970c3c4dd42a9935a0d2c154899e87030d2c4cd434d91561ad21a4c8ab0b310876454821c809b22a40264321864e0c52172c8b10baa24ac2e942db96b600045ae413d827a22c2156c7f10fe608a2153c8b504de015413b428d949208cc525428994ce29a407ec59701fa22c2142ca7504be29da005c00b144a28d2005c34d051a0ce44ff832313e20c844f0830d13a20b9414482a7055a0b6c142800b1a3634644b0400b801625ba142c28512f90b6e16d8986855b0ab44ca42a7854e2692144c28913690b9617289c2851b0ce419182d9061a0c3c5088a13140627f44f689ef13ca27744e589bd06920aa4146899d133e26644c6813313150d264d6834913510d3650a8a2286970d2c4c4822f13150d2e146898c8693153c456433993e608d44fa432385b20c844ef42d986460ce416c82a9051a26bc4d889a9133a267c4cc898d0262262a19cc30f137d0c8e18689cc86430c8418782e513810c8618689ce861f26dc00189b8861b271411889c685cb0a2416c89b285130a9c14489a2854f0ab41538992855b0b6c156898485b70b6c1728d191a2e257a172c00b12d90b6e142897a85b30a2415489a085130a9c1448990854f0ab41538982855b0ab416c8d171a2a257216cc00b12d50ab6142897885530a24146898e85130a9c1448980854f0a9c1548d151a26256a154c00b12d10a9e1428976851b0a244bf828d054e34446878956854f002c4b2428d850a25ca144c289051a344c6888958851b002c4b3428992ea0a164548970801722944b140098012248c005428180122484005427d8012247c005426d801224740054265801224540054007801224040054005800a2364003425f800a235c0034235800a23540034003800a234c00340018002234400142338002233c001423180022334001422f8002232c001422d9156229c462422b915222944614229914e22ac4604227914a22a445f4225913a002a111c8930015087e426800a841b212c00541f58fc6002a0f6c6c3000d07ae360800683d31af400341e58d76001a0f1c6b9000d078634c800283ab1a5c00141cf8d2a000a0e6c6930005072e2d580068393169c00341c58b4a001a0d0c5a3000d06662d080068317167c00341898b3a001a0c3c579000506162bb8002830715cc001417d8ae2000a0bdc537000d05e629a800682d314cc00341678a5a001a0b2c52b000d058e283800682c31414003415f8a06001a0a6c501000d052e27f8006829313f4003414789f6001a0a2c4f9000d04e627b8006826f13d400341358986000a099c4c1000504c625f8002825f001c25e8004825b001c25d80048257001c25c80048253001c25b8004824f001c25a8004824b001c25980048247000c2588000823b000c25780008237000c25680008233000c2558000822f000c2548000822b000c253800082230024250800a821f1274004410d89120022085c487001104262118008820f0d34004410586960022081c3490011040611a800481ff08cc00240f984620012076c22f000903a6116800481cf08ac00240e384520012070c2270009036e112800481b3088c00240d783d6000206ac1e9000102760f280088137078c004409983c2002204bc1110009025608680048127042c002409182120012047c1070009023608280048107040c002408181fe001203ac0d9000101c606a800080db0274002406b81360012034c0990009019e04b800480cb0254002406381260012030c0910009017e047800480bb0234002405b80da000202cc0630009015e030800480ab017c002405380ba001201fc05b000900f602c80048077015c002403780aa0012019c053000900b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7e41aa81ee893f09943d987e489371f6c45640098012227a228c4971035104e20980090682125424f432b86560a041f684910935113645e8451122611320f4c1e91175197e32f88b2813f08d404f45cf8b9e22c22eac5d511611c6e22888bc88a7114c45e45d18ba222c22e9c5d3116116f62de88ae85bf0b7c45c469b80021a6a363c0050d8d1c5639188b68e170a0424d46618cc222ca32ec65d11651c263c688b88e0f1e6c45d47058f2a22ea381c79d11751c063c488b8869303f41a44087896622a40434085896622a404246ff800207ba37ec78b1171142600185088df71c0c45a46f98e0222d237bc72d116d1bd639388b6884b08cc06e42dd85ba22e2170c2e111710d3e132834e84df09bc45a402f845e00ba0a0c141116108de00282368227097c089426d84da109209fc13f116115ee119857a83cf001c0f34291852222da13bc277116909d613a88b484e309c445a45b98b7222ba2ddc5bb115d1bce37c88b48b6b16d445746f18df622d2377c28111351b4e37f88b485330a6445b428f851e22da362c79911751b0e3c988ba8d83218445e46bf8012227a35ec85b1179198e33188b28d77218c45e46b990be22f235ac85d1179112e22588bc8aaf155c4564665846214322adc55b115915462a888ac8ab3156445645538aa622b22aac6651165134e2aa88ac87af197c45943978cb622ca020c041116a134c457430f87ae0e5c5208a15144a28ac50c830f140202945014397944a0e5a352cc210a6a308a34cc3330f860c5a34bc5f109111a5655b85e115711a4e1ae82268d230164115468f903e252440b461f8c3e26aa1cbc397145d119e2338ce08d1b119c66f460f8c1e275a2fec5fd13cd18e61218247047618e440b46858dfa22d233cccbb083a32f233bc8b70436106c2c34197832623b40cb467391720cb419988b50d4e1e3a337c0eb012e0652152cbcf054a2f42323cb050c8e2c1a336cc210f52308a333c7d51159039e45a826f01ce09c232bc8b10d06136c2ea464f96820f0c59f464d96262c1447f8b068c972f3c39c8bd08c8b0c4c472831c8c871a0c32d46418a86196a31fc0fb076509ce45a827711ba09ca276c4ed115918f641685be8bb712942ed822c8287050c4584639908622da315c20308de0e62314c7a50f422322313c1ff077a0e72312c0c111ba02f22a4c85f0eae22e2254c5270951131e36d84cd0df50f0e459868511590d0e1a188ad0717149c2a841e183c222f219cc0ef0ac90bb617687a911710c8e27484eb052b0a5445b42d986b20fa41cc428d845e131a144c8b50d9a20ac3814285979e0ad45e8400b8c4a189c1428289061a299414683c30716002c16c8323067229145238a150a92280451b80a713a515264ed89ef0c52280c51c89e50a9222b2314c9fd13d627ec5078a1f144a28c21c5c38b1416285450e43c3942a0f0c50f8a330016291a313ca831519189654f8a8e87b32a0c545430d87b218941cb8a33061a0f0c510462594860e5c5128a2e872f0c3450a8a1c861f0aa4503430d85520e2c50642a9872e1894313830d061e187c15446278c1e2762312c5fd13d1187e30f88ad134e13b44d4461f916e187c45689a909d6269a30fc8b11352012c4d3461d969a001c5a7461b970e00145c44619972a18645ca8247172d186645a8619172a094c5cb4619916e1b445cb4617915a31442248c5288e332c41fe8cb288cf11c466e846719b511c623888bc8c2b33f41408cfe878b34140048d0687870e2c50783c50bfa0c8c4f6438b87861854307838a8c2b17f44f5460f93a601fc4ea46039176180c5bd821b16f1180e45b8b790d662dea300cb05037e2c1a2fec9e3096627922fdcbc917ba2f7c5e78bd11786243c5dc45f9845a08d411545db8d461c0a2e6c7cd0f9623222e0c001047e07e40f745bf903e252c40c45b790562072161c2c30e7222d22d9c8ad0a36154c0bc863682c722c42e7818902c608b20c4c8b10a9e06242e745af858a0aec11545ab91621a1c2ca854e8b5322f442d894f10c1169e03680670321113e22788bc8b4b22b42a185a38d0615422d0c7e90fd608a22cfc5b7115d1676366832d116916660b78171044d0a9e45a8277054e0e841cc80ff012608aa2cbc673115d163e36f86e5045116361de83bf0455162e1b8836f044d161e45b8299089222b22c2c7470ea208b20b2c8ad0aaa05942a8457f8106025c1d84579885609c22bbc787117115d60d5822a8ae719cc19a807d017115c63da87b70459159e41586d5103115960c888e103290ff61fe88331169153e2e688b08a770ed447783ae8a732fd43bc8bf68a6f1b4c114447199b633742388871117114d63d887ad045914ce36a87f1103114c623782de8a5f1e5c45d4293852622da296cabd15a506be58281af160d14ae494855a8a531e7449787968a2f1e3c45c45158f3a24c43cd45118b0615ea285ccc504da331a283c35908a514165f98c068a07210c366881a8a0331741328c5e89fb339c27e44ff8fb622ea110c421044109f613e8cf089fb09f467742e385c622e2224c7df1175078622988fb0891060e0f0818289f7155c4938558834322bc2db81a10b6913e645b840d052913de45b8415052913d6234844e89e722f423f84be85c70b8448282e289e3176c2ef88c8880309b420044ef99260f0464a440187ca) (ReplayFast.packedGroup 6 0x89a22fc8b70dea251422f45039062140a460cb6904122daa449c893117522fe622833b188d22ae5b4820716d521fe1dd887e91531a9c400457d8afa15ea453c88b0a4e12a40c586368d4708b428c86a3124a1be2451c4e911590a2645a86a70511228651c8a37113f0324067822a913b15ec114489b82b209b2202c40507ca0f8a3cfc22d09121ab43cf4899983230b210ccc2d1879052610c86fe826f052409b85529127224c44bc4890d89225645b84a5045a1ab437b4893917624c428f885e91230ca418a486390c622da441c2ed0455220665d841f197921fe1dc88c690fb051c0b0855290f7132c36948778632242c18a487195ca2be2431c863128a21c2437c8b509a221ba439c8310d0921c645b84df1086117a437c83110db1a144a186d290c722dc26f88430de9131645d88ad0a4e1b140f484c50aad218626682288ab722b43ed855a90bf22ec244822d0d5a1c0a2adc8ad0a4e13a42a844d38ab624bc269485d8d4e0536378814d0df5216e234844a909b148c332440388060f8a425c0a10146089a102c207040a22e241ac06900ca02fa419c28d0451087e41f86be81a7083410f881a81a3034c06888c68feb05dc0ba87ec82c71c5437a81e502c5176e266828c86af0d5c1aa822686db1fd41b688bc84eb210c40b427184e2240c13a416782ce05e42ab45198bb622d2286c5190a1920be41688228d27090c05187fa86b70d6c34941d783ae0764463467b8cf619a432f4829917a11a40bb844e904b22f42328175089520861e18396903b0dac1b48226900f01f416f4803906216fa3fdc035024200ba3fbc53d0cc90cee19d87cf11711fb612a8257044d1f263f687ef04511f1e3f686a98d5e1a6a19bc6a90f8e0cdc45c46a98f9222d2103c2070d5222d23f2c8b30cd6198a3a2c1bd03191d0e064807b80f602f2307cc970c1d1ce663b8c86882f31b462484168e6b309461b47338ade305a397cbfb182d1cb65fd8c108e572f545f5472987262efa393cba9177d18765d48bc48c33187430c472596162c7a33acb0b1649193e1f78af48c372b8457a461595c22bea1edc3db15a5180e54a8aae868b0d1455445f9952a2aa22cdc59b0e8a309a2cdc56f0e86304a2b7c56f0e722ff22b7c3fb0e6a2fb21fdc3e10c9e2f5a1f0c3930c362f021c9c56f07260f841fd8b708adf180c5d543938ade0e4c3998b368adf142c3978b208a1712643968b0c89330fbc3958af687df0fbc3948ae287df0f6c3938ad487b70f2c3928abe87970d141f78aaa868b0f6c1e58a96858b11241a242bb858a1cec3a082bb0bf111c645986830a7e196a140c67505021f3441c887d11351086448859a8703225c2b74051884201420e1c499038505b624c816c85530aa451583810c2a28fa1edc2a907b6142c516446788e2119a3a4c74908cd1d4623887508fc71d243a847e1991e32823efcc91193d1ede6478c9e8f6b31cc64147b398e632023d8cc410bf91eb660f8c328f3b3074619479b983e30c23cccc1d18611e5e5f98c088f2b2f2c5f04793979a2f823c7cbcb17c51e365e68be28f170ffc5da42db96560b6a3c4cb2d05b51e1e5818b168f0b2c0458b478396062c621fccadb15d9002e0058aca85530fe41548a0887f3281450d43c599ea0f121f5ccf307890f6667a8cf8870733cc67c430d861a2aca005c30d00162ad2187c38315310c363c183d907f20fac187830d14c51e0e1c18a9c8efb0e0c54d43c599ee0f1213ecce904f9119e66c84668ea3335c233468d99aa1a323a6ccd30d1911c665784708e9332b4238461f9956187a3a3cca90c3d183e653860e8c2f329430745fd989e17f220ccc4d0831140662585010c2e315a280c50118c51d16607874397f21ce65f4873597a6193e5de861b8c062e9a1ffcb7707fd0fd65ba83f487e72dcc1f9461996de0f82301c3fb0c32186c5b6860316f9186e30d8b8a8c3318645cc42db967a0b6a1eecb3b07b90f5659c83d48c3b2cd41c943fb8e660fec30e8b330c9e2d0a30ec61d16a11cce58e872f96121cb6579872b95be1ca6568872795761c9655383ef87962a4a1edca3d07010f2e30a872507de0f6c52d8a3b07951c965418a848c2b28a4285ca05142d0d2e4cc834a8847265c1a543c588460f1430a8d02878b0f1468544238846142c30a8d008a170f1468444718a16330c2388cb88a17142c666461f8c3e33042388cb68c3f142c665460f8c1e32fc2388cb48c1f142c66445fd8bfa185c62d45fd8a02319a20cc4190c2e316220cc50118c9105e20b861718a9105e2808c6087ff0ffc20b86031709105e30d8b9287ff18645d043f587ea0ffc3018b8287ff186c5c843f58c322e7a1f9c3f307ea180c5c043f58c362e3a1f9c61917390f861f083f30c062dfa1f9c61b17190f8630c8b9a85b70b6c1f0864f16950f8630e8b5887bb10641ee864f16910f7630e8b5687ab105c1ea864f168d0f5630e8b5487270ffc1c9864f16890e4e30e8b5287070e0c1fa830f14be0f821c1ca8315110e061c083f307ba0f5452e438195062a1a1a5c3930bfa183c1c1834b0702187a339cc47065e3112224c44911591526232847308de152206ec233023e03d406e450f865219ca286c2310a1e1432289c2310a261432037c23100e601ba25bc831096d1c8e32088b28a0f22f423185068a2308cc28841ef8002))) (q (ReplayFast.packedGroup 6 0x275e15686bc93ab207448b49d391761d5c44586c493a31d5c45e45d18bba17421afc35f06c2089a4e7c0410de127362d08818939719cc3d944eb855e0b0c46342ef85de22ec33688b88097012c27588b080bb01740308192939301e431249c7985227164bb8c390a0101b64e0839680d32adc0ae8ab880cf019c036819280c7018c03481929203177448049c382ae079a34bcab71572218c34b49c18c0e181411442ef98420bbc61149bf8046008445049b780c626da4dec67f1159165e459859713770f5c4a0865c8433306410c841885872f3c1618bd08e3b2eec38e8bb8857f1684350869a855f2f445e782af057e26e645b864b1169243e5e7890f17a10ace15782b3118d0b0e16182b3116d1cd639a84168ed322cc33e86628db31da445d45378db214da4dbc069032126d645687d70aa11b4631b89390c69094e1df80f3075d091e1298247116e1b4445a40c790fe031c066858c81f303e411549b38b1a01960c7806503291a2e578864715f22c3a2fdc5fb1291002634580088aeb06a42ba49b1859211a422a49af8756038c1d949ad916217642c985d2935720f44208628935322f423f817308991d9e09c818b09891d8e3b1876704510b3e16781f70472245a4d3c03504dd24161f389048c9b2c543268af115f113ee27d88ac934b23bc466822c9327074c25ec4bd1165122e4c9848a8af322d41f4857893470fa445a405580aa016405b49a1841231f24cfc40f0755151e20783b28a8b151c2a28228933b0cdc3e182e0933718244ccc88b10c9265e4ab8986932b19fc31849938f5222ea2bcc8b5047a15e24c8c0e5031d263e45a8203054d26360728398931700e419a80be8d631ac41d549899062208a4c3c1d3031d261601c822a930722cc33e87e4885f125c2174981977222dc5ec8bdb0c962e94393482986520b3443b44ed8df605340f6822c880702e403180ba87cb0f942014091831e02440c94101820208aa025c04b09da22da359c06900c606321b8c8bd10520dc4359858a905322f4234871b08a605d416846b385a220a210dc6b3043622da4bfca25055125f6232890692f7116444848818a7e138c2ed47b188d20b7a25ec5430979081610288b48e93081c460869a8cf319e43a446738ce61ec220bc8810ce6105a307c6790c1d185e33c86168a0319cc280477d91c61df230cc8ab0c310e4e47188ab06960e4c5e243f391560fca285c8e30696142c59243f591560fd23c5c8ab0f150c3e471830e861b238c186456f869622ac471856f18210f8647188ab06960f82394c34b11c622ac394464f91c60d2c327449991c60d2c24c43fb8696238c45583fb17d50d161a588e3068925e61a588e30a162c7a1edc8e306960f6a1e5c8e306960f2a154c8e306960aa21f7c8e306960fbc57d43f980160fe2399c8e311560d2c39947e38cf21f8a233c67908cd1d4633c87508c3f19e430f47478cf21d1a3dac8810f691ece44087b2883319cc20c45fd8ce6310c2fe4977910231ba104c88118e1081e1038209117125d645984710d0608a429e83968c87190c4594973865a00fa3b0c22b0b1a07fc1cd4577917208a43b0869d0aed0d3e4ae834f118d250e38089430df91d863af8761045125c6074822a926f22bc2de89370b3d0aee5e782bb17a125be1968035017125b645a803504e125ae58281bd160d25a630484c08e07086c3814967847e09141134965917201f423782dc92c722f4304888b0d79258628f852e8cb722cc30488b30cfe196a404cc93101232524afc34b11c60f2c29683db0d2a2a924aec29f0542231a4adc7d30f7d256621582150531255e03e807f0aed253e05d88e1017d237e46f88ba89931364264828c929722cc1eb86630a7e13524a4cbbb116e2f745ef8947854a2f0c5d18bac8bdf2adc2f788ae927b09f43a684fd128d24ee319893b0c61230636486cf045122fe30288b28017238c547893d00152206634836d18d519e633c88b7197a220448f48ab9156230445c46738ce622fc45a494799f60f1249ec30f0619017e02f805d017924d620683e2926313842ed492f894a161414b492b881a0eaa494c045006200ba493cbbb1785202640588090459107e20f840f10351506114854109c20a32492c0470b19248e0f681e50e09057e445888f08a505160a2815f0aa504ce09981310aa104e62ab81390aa1010e0188043005d248620783e291132224465491f908622c248ec1fb122d246645b884309d21c5248bc2170dfd15860f681e50a5d157e2b0855f1191245645885d90b261752488c8b10bb2164c17246a3916a12943514909855608aa483c47f08a924161f288c69203176411648f59176222c29386c291e7322464c415b956e056c55c48ef960a194458348eb8d2a2a942fc42a9942a0aa21c4c3890765108e02080b88697108c020834a91d3129443648e7975a2f0a431cab70bda2ae201fc0bd007e02e239bc8b70e6e218a471ca5901de295a294c52911750ebe1d789070765237e3d3851d0d89237663c8c88914b1954116420b9172081c452820a91b7214440c48d9906222ba46bc0790366065a46acadd15c9234e232845491a31cdc43748cf8fe2230a466cb050caa2c1a2b8cc210ae2308a0c5c637031618c2465c83f00112316418881882d3145c0b4857691871a7434d46f5883e22c2128c2510496) (q (ReplayFast.packedGroup 6 0x185c27ec68d09f92abe5d78bc295573054554cbd915122ffa553cbcf05562f42550c85b14f700144d2468b95ce2bc43458af914f52a7e60a89c6879f2c8c1ea404d809601321e6c3cd079e08aa54ec8b10cfa2442518ca3111610a364fc822909c60a324e1c9c30b712a6e0e8833d08c12a661d08396931b11944c6472b8f861b5c3df41e7838e079a394c72907c21cac54bc2a517451c2e198870a88ef11dc54ac45b0e352a4e393872a951b22b43ed85270aad2a2e072842493131b344c44a6b8c1a28062ca857a90bf22ec3ed885e92c311243ea864491db22ec3d3896091c71d4c44946a98d421aa235fc06b045517ae3ee86be8bcf179c2f5822c91571a843e3485b960a298c58347b58faa1efa3adc8bd0592216a3a6c2350459166e079811288bb1ca439544578e7608b2229c8bd08ae11d4229432b88ba0caa20bc74d09f90d2e3ad8a0111da1ed420b88ab0696238c2cd8c3692bf23b4500895e8e571d6c395439391da28043da83928a172804476850a8f2f1d6c3cb45058eb614122b7c75b140223b43da856e8e53280447687288c9f2804476864e893328044768498868b28041a24979940223b44bc43db940223b41ed43cb94020f2a154ca01055114b6476852c87df23b450083ee87f323b41fc400b91da002c56d8aee8e671d6c4768a010f6a1cca13eca6b04f913f653584fc95131d6c5f74a8791da2b62542c8ed15ad2a0e3ad8bf08a5714ac2ab48fd917a114c47e844a87f71f6c48c43e191da1d6c50083e10e5629b41fd493d94d61d4449e4a81835e2bc253fc67f072d29f6002890094f72c4456e861a94f320b440c416590d601f445c416389d205940b14a77836a231a33ac67507a929d607e854e94e718443f98a0e94e303941e44a6f90561f9c40c46b98d72255450740f980d6016407c4a6d9772243c5dd4a6b99c61bd4672475b97ca29ac5f288bb0eb62f9a535c8b9059a2f9a534caff0c990d3610d81d50699299e07e86f5075d2996418881e94c706f40dc822a91db2b341d08ace8c1722f423182c908950e8630588b2873b0e84476839c86770cec45a46e39342322a36ec6dd0dc608a24d3c335134d1c9639286188af322d411580390af1298610184630741243618d890d06311a6e11487630d35297e16b831281bb039406e4a03916e1054127828e92ff25fc500ca01014a280a51dcae715f228ea52ec845178d296e36a86db045106ce21581b312b9296603f807d0e01295e08f812109390c9619f8325062d295645e83631351189e0ff862711da0e82529c22b040212b22d7cbcf0b5e2f4249fc3d5161e2c8a35dc6bb0d790f563da83d48c331ed430c43dd8f6a0f723c4c7b50f110b6e3da82da87c31ed41f047298f6a1ca21fdc7b507f51aee49f86ba94a31a0c2e74a4f86b60fa41f149998eca26624cfc0fd0b2a267c45845fb979217ea526c8bd0eca1af2525c0eb077e0e7a524c66d18192356589864d0c8e2352523c7eb0c79291645a84a50a32134443643c988de063a1e3c3c7079208aa521c3fd0ff20db41cc45d19162137c2e84a418cfa270411485950c7517c655b85f1157128fe45d86ad0f46145251ec8b109d21a0c0c44741979e1d045e84a3b835e2c3a2adc55b0d0e22b2230c4610e15260e2fa8982946b2f3c5e88285121110462ea85d300961044147485f91be217a519c6690ce22322518c4df0bba173a517ca1d067128b6002822c9457018c4e44a2992561034046c08d0769288e04983a09443148c2a84a1f822e046c2c185950f9128760d681a7118d286e07e899e9433005c008849c942f2f3c2c28bd0942703f42ca88b108360eaa508c41b094d283e45e876f0d791ed659881d3165d0c363da830d11ee2ab2186c30d158923de55b8ab9154a23dc55147c98f922272506c49714170b244484a0988e621ac1704a078ac615a4116409b831e026c0c84a05831e23e647c818c93ff149c3b349fd8d5e138c11449fb8a4e04e24cec7c3066e267407482de8427084c37f44a788fe129a4fcc53d0a7e08a24fbc7e709aa21924a6c8bb0d86253438249f580c6019c02e809e93e700dc02b813e8dfb30646458c2d13b62682197c6fd12860cbc45a49f19086208a4f7c8af0bb216242dd49ed8faa27ae22483168097012c456421b843622ea3b7c76f1175139627284e3051d23fe58281b9160d1e1e33f83968f071e1c3c18b05160e2bf447f8af093ab1f0c3ae87be8f6714f429f82ac8ce72f3c5e882a50e9e22d2104c673041117f62fe820887e717f43d943d587aa0fca3dac30d158d082610487b48a03082463f43ff8a02309461d43f587ea22ac1ff8bb692ef0fd45d9484587ea2ec2280c50112ed106661f84188deb223c45d441d883a22dc42286f4936700544ea42bf823a0afa1bcc37906fa26ca102c1230fe2163c3a482050d35247612582c71239201e45c846f100d0026420800892d325a445949e9899a22ba4eec3551239233e36a88ce8ff70fa41fe85be8f8f1dac3e3467b8cf622ca124c2490ff5131e26388b48c7f11fc31f424d849a2772167c369059d250e4a188b890db21b445a427184e222d22f7c5ef1571180e3be860293cf1ba4373822893cb0fdc1f888c693c7222c35c49e1917a162c22545158a2a22ea4efc6a7116927761b2891693b730f420c49d9809200ba05fc035017d) (ReplayFast.packedGroup 6 0x1c24496818c800f0af4226888f08f6231c00385b301fa0ec410d894d0a5e11243ed87dd062e1a6414980b30de61d3c04d82810c5116ce319893b02cf06d42b2413586820c5a076c46506b2072c24b88bb02aa33440f0882511fa112c44783a102ee2c6c20a824f04c62e8c24b8359151e191451282a911d62bc4187830d15d62bf446a8ac5108a002c3c183d9089222ec293894d0436265407e867f0c6e062c45a866d181630d41038c85076213bc0768387077e0dec63a88a107c620c40908167044e04d40fd817d17ea2d6c50a895f0d160f3c5d685fb179229cc3c68c190a0a1eb461689cb13b61edc4d08c8b19361d441c184170c3e32646448c79138a30a460a8bff16722af45e18bbb0e321ab42d9822c96b704dc0a285b8949f27043c3492784fe0a2c5e78926943722ec4a689950436286a2c2c8b509a221f409c886d039e27e20b3c6c5116a22ec3b3818b014a122443b84d110fa0ccc37941358eaa22d4293867f08d627e444084cd16aa15440b38135052a161443649f580f227d20e5c3590a86055445d87530cfe11940e58497049e10543e78a4f15320b5422541cb8e5622d20ccc199039618ca5acc8d704551546025855096af074c05c40c3838e030a54dc3a10cfe0e5a1f6c3ed153523ae3018abf11d629425aac67f07152a2e08f817501ee2a2a5a9c21b0d852d4607883bf075d2d360d48b4c81ab03541134a4f83f2293c5a7c11f044d05560aa88ad0a86196a5a6c0eb0ac90556127841502aa098c45a480f909621da3e7c0490d25098e24b835912060f8c090811f03f22d320aac8bb02aa1e3c39588ac82ab0554221824f092e105452b82630c1222ec44583e3086e0dec1d780fd132a22b2131c1550886295c1278497082a0f8c1bd863e82ab125c12788bb0f1e081c3228449115a2d3c44586090a4e19fc0c588df03d21d9c11680a509a221f443b82630f9e1be440786f2829f053c0aa822a969f05cc24b835908fe234a5a6c84b09412d2e2ff866b0e811e3e3ab88ba8e83197449986628e772ee445b87950f1e2f3c5e88741178e1cec42289a516932c3c1ee4b238ca228b453147c986da205a0d8c8451645044e0d881128b0316442c087c8968f1fac2d08b2d915a19fc5964b458a4e18da5a1c06704552d065ee8796967b1c9432386188c9f18643278b3c967f192c5d24b3d8c8e1c923a5c74b102d277e4ef86f0967722dc5dc864b15252ce651a8235142d29fe29386c4936b22dc5dd82a515a516de52d85b68bd312242f486289147092c53f470b914626d2236c9a50006216a1e2c46d0e1509f613e83c4966f1b5c40d49458d8a2514297472b8a861caa2d5c8b1115a13a42ad85ab13f12cd653b8724966714842a849b182e626c2598c6470ce92cbe052855a912b30a420c44df92ee2f1a22fc8b7094a225426f845e940f2eec45b8baf150e2f0c5d182a515790fae239886b08950e0e1c183ea8bcb28e45038a368bc7178c2f288c8965b22b429387db02660a32476c94511d913d63ad891b09e92cae48d844a96531fa43544b2792ce0c52592c2a90bf12c8e5e38b2197ba29ca58fcc0b0e5913d616484f495c32b845ff4b1d88d201f40c94b199472034451b4a9588ea2a5258bc7eb0c0a16042c8857a959b2b74572861515992c56357875e9587306c6164927924e2af22f5c88d0bd52a1e30e8abd1512192c5dd872693530d4c23289a88c332b7424c872515021862541c88d043d116e23489a8857b11d422d844c856f287415e82b6836706cc0d8895c94ef2c14583860114ed179e55b85e71571173e26d85ce94ff0b4c48b4a1f814a0e8453f47898246183450f43f58f120fd216dc2db07e91e2e3c4878a87b30b6c3c5427d84fa0f621c1c27d07051e5e5418796950b2a0c6024a739506300a186c30d150d0f7659483dc94a32b0c542441185ca10423c3c787116515064f385409477074c05e46418c8222ca354c7550d5111de23b88bc936729cc45e49a7934e22d21fdc3fb116d1ae635c88bc9307294445842bf82320afa48ec0111365081608e82048e9304740918748919f260c459435586aa2472440c6cf11011d7e3af88ce843b086c10e468b94761a2a586c9670941256e3e1895a961705dc039818e95b328e451b8ad911412c26164832910ed26f64de8660960701cc4c349958a4e2652580c46508952bee6168c0b1831084610886fe95ef223c4a649798cfe04e230cc9790c312bd62598636879b0f346494adb85922b6a15bc2b70ae9142e6058c1486430b2419043d58a160f52395c7d50e552bce296861495df281c4a74aed8a4613ea571c66312661972544cbdb15112b865d68ad295bf191c5874adb864e0c6a55aca39146e2ad4450478793f21e1a56cc005140d190633f864095af1404645473d979e1cf45e845c186be170256acba5116a22dc5dd82a51525115e5e78bd10e82115a4c0c23b116d243e544890f13012b4e5e18abc95a326f4567c0a5072d2b3634581af161d2b2e2208429031d2b260528396958f032c0634ac5964e0f721e3cc93078e3252560c81d13512afe5608a8492a7206c4a98816957b2f645444abb80f210aa55ac25f140d0ade15b8a1c956717e42964ab182ea05dc1134237853a08da1e6c3cd1929290e2968ae68e97290c40d468d8a5a186a339cbcf17a219cc3a588c88c2f)))) (q (q (ReplayFast.packedGroup 6 0x11243ed854b062e28945dd828f147202d4059821512be216c56683dd108a2f1c3c685050f32272c3db80b1088e10dc1bc809111e60a02058cbbb09de32146058cd109e62bc430d8675175a25245e18a73183230b44ed89a11916326c49e861f041e31e44e28c29182a2ffc58d82848133119424b80a5064a10541ac806f07c60f9c1f28099088e10dc05881d9143a093431f40b1828222ea04cc35915161274052806f1252001c29f8497064a026420a83e3041a289445d849706b213cc2938af119a22a2c24e80a500de012401784ef190a10541f183e917462a3c187830d001628544bf88eb15d61e0c56e8ae515fe19343c58a0d17ea0c943368c0b116a0f9c1fe83e5186a02bc63a843516361d0450d8ac50ce219a44468885108a19cc3c985050f32272c3db80b1061e0c344bf88eb15d62b745728aff0c9a2b144228af909de32141a08a77161e0f3c5d685fb14e6306461689db1342322c64d893d0c3e083c63c89c5185230545ff8a87124e1c941da861b077624b2058c3170d3202c451b895f159a186c1e78bad0bf629cc60c8c2d13b626846458c9b127a187c1078c79138a30a460a8bff157a2a1c5e18725177623bc4668166841b22ec1ac84f30a4e119438d8a95032a11ec48289950d86071c07e821b04190a061d980fd095109361be8564841b0de41d841678d9a29120a4c4970c8a0d04224800700de029429f83250132119449988bb082a0d641f1814902ce22ec0b984390281059e469890708ea0a04482852706fa059c240414986b22a2c24b86450892119419288bb082a0f8c1fe81e111fa27540ca8049005e149c126818b0d8a03bc38941419116149c50d409988ca22ec20a8359092e0f8c16b875708d61d5452f882503c2112c47e8449068206540bb847d0a4e165407e814908a601244828099027901be24b80070282295c0e9866b115a19141a084650656125c00388ad041a196c24b88310282295c322844900dd0cae45a83e9097e0cac1f5406f915a24cc0528497000e19ac45d820d0f1e119452b812106b224740e58ab100de2c0c48384b301de229c251871396b61222057c8ad015e19ac3a041418e8222b2057c497115a05043fc87e7015e1d020a0c82d0281144e10d8713051d0fae45a827302aa15940cb80eb157505060a088ac832b223c45d4141892e1d040a080af0f1e266c45d40af88ca0d6420a80af0a862a6c45d844b14ae144a057c1d3015e074c232841506b2001c45d820d07c60e44585837f0cfe2b4429383251516228c1138049125200bc12683eb090211d423d8435120a06d40ca45138ea60f8c39589a2815f11941ac80ae87d710545a883b50a8e085407e822b0c7601e43a2424d88ca0d6422981e1049a120423d87cd036a2412106c3590242295c4ea41418e82125c0e9846506b210540a08359082a0fa41f1820d0a862a6c52b83ea841b12fc52b83ea8283050429e8a9b11760fac3ac85230a26295c0c7839107c5050645a814111761d4c395414186b219a40e9886b08ca001c20a8a8b1146212c1928a0712420e445858227009208bc45d8527116a1ffc43a802f008216e4106837f06b2144450080fd0766050423a847b154d08362358a5b13be08343ba87dd111a1b12057c0af11f92a9e0ab8904940f0d640908a5711f127d63ea8138901f073c383424d849a203a246c5050f310fb624683ec82ab0a741518154898b19fc4fa41499176127411381e102922bda25fc49702ea287c25f413982721312209c671082527d63038396905f212c18a420d916a20dc353882f13be1b4c10685cc8367218c2f8822c82ab05540d949e38436161a142cabd140e2a9c142885b0e49275645e891d11f1270e4bf88ea8917074c245492d9632257a27bc71909ed217642e88b491f32ac458044bf849e1f3c250447d9382265223bca5705a6119412788b510622a2c24e884b009224a4017869900821bc443685b503421a9c49780ef073608d42c641d7910a28ca057c415049e295c1f183e707ca0b4c23280dd02e612fc23b847d093a212c024802f064a010450e81d7120a0dec19c80af1385026604c81408f9b02d43e648f38aea27d411540dd82de03722acc5591266154a3e6c0b303191eb6113859901b91bbe45e860913c51a2e07d8546833b068c0ce85648c6b054c1154633808e0a4a209c7cd082513de10d84f68a6f150c3ea853713a916ce4e28aab1851122e47c89868907212c18d441390d21bba1bdc8c7143a071c0c941d98906076420942c381260632003c8ad1176001c45e875712c61ecc32d428191761824445899501fa1d5c22488f504360ec2131c6290a51083e64284ef11e5082e2fa867f0aa9072e0908b4e837719ac4c341b78cd6198a0aac1bb036e08aa003c007115903b61b18a9481b323ac547409f85862cd2042c633128218d200cc17700dd001e0e580ed02aa19fc12784971176149c20a835914ae0f8c1c6837b07ce098c45a883107ca0b4c16b8465040e18fc545849d1096012401783250082001c52b835915161274024824f05a6212c0178929082a125c1f1837b0c7e0e3416b82d50592098c45a8465040e0e8421a8547076a2d4407e821b01b208ac31d820b00f206f41078019050222ec3d4848b010a093c19280c5016204d44824085810a027a140c51508920c5c34c80b50a2e) (q (ReplayFast.packedGroup 6 0x1920edc8ad0fb623aa036c67d00d904460ed8111078607720edc3c303b526ee10d8a1293630ca42114281899a0a02414c757105222e24d4c8b30cfe06de2fa81b6934722b429387d50cfe150c2ab474d90c61d340ad4553915a13a43ed86870a4e154a3a5c23b02691a4637088430e95100e201869104e11a6e11486af0d3525f645d86ad129925164a288ba92bf22c44218a308d4b1a94001874492b70ab445e408d811a08aa176c47308521b0216ec20105da0b724acc8bd08c60d4c10649559176022c445876692a311fc1a982529293256411548c3800e22ba460c8c1118524f64e28b1f185504ce293813291db22ec28f87a711161d5c47689d2926f1b7c594444f917a2cac227493381fa03ec318492d800e22ba494c1d30cbd249e02182268c6b25fc31a490992be22ba483ca4b1206059a482cb0111790cbe197820704dd202e096812b0bca22b22a4c4650a9222f22c4c58910162002419c22909c220ca2f0c30d061e2a3a0b5c8b1115e17840b548fd8fd22d1a2cdc6cd0b350fae1f583788e9f05cc4be43ef86c61d3a1edc3db07dd17de1ed85f691f323e445e48f1814a26f2477cb4b1165131626288b2816b1d4c05a40ed81da22f2475cb551159211e1b58a8a89eb13d445e4839952a22f215ec2bd1179116e22d88bc8d6b10744234413917a1b044a886b483df08e40f7435d9072104a06ec35d01b9144e22485128ab315644564741937622ca32ac65516451a263a088b28bd71a242f548d5935222f23a2c745184122fe00f801b02b5228e012802102b5225e5968228911f010405c48839062206a43ac299007a0a3a20cc419185230ac3368bf70e5907de0fb88b887770eec45e481f84be1a923ffc41d103d1fe6038884a8fcb22e410185308f9b22f4558875a8f6b22e403e82df05c2024407488f28f5b210c4c4478b876a23c41d847758fda28323acc22914b627e42ed47558d7e02f23a7c49708fe26c23a2cc2305de220a2d1c8ad09c214fc2d145919172080c40341f783ee0b7a0f2c0ef0319031e0638ac7018a16320f1c1e303ca1b4a261c35110fe130a2bec5910af91ce6025828e8e5722e423482c905bd04f63a9872a8077050c01d813c8ceb19d445e4713905a22ba37cc84b12de089a354c7e714f1036606c88ae8ceb1bbc4aa896283df085c0f7464d88e611a43604635954622c44578a8f0d2a2aca046c08d075515be36289e30a5d0d2e2b787350696084e3368bf6832b065411541f183e2084a307c22b03fe12b22ffc8b30bfe1f922fdc7390c1d17de1f783ce8b370ab441889f08b0b22ec3e985148b0325ac0ad454b838e06d40c941c585da0ce40e2854b14c503e60e980bc817f03e405f454b800614d2296c007116d0ae60e98192856f06a40d582b705720b04115420d841a22f227bc5f7140113ce5728aff11a9054e2f0815311610b9e10182e689a308ac2ba859a897f163c14644a3822e16021f7c97f0efa2ab455f8ae707de2b7c1bc436586ce0d944254491905a2062225c8bd08ca0d4c22544818cfe229a23bc8c10d51114e12386f887d7126459843e78a7a0e5a1adc35b0f590ac65d18b3a84db0ac413643d591761f5453f415b956e2ae445786951162056c31a43c58f5222ea1ddc6090d790ede1ab853a87330b24507437d87421da21bcc97f0efa2ab455f85f90a5a2b3456e849907aa2a0433a432b87420e5a15ac0a50cbd0aae52d82bf04510a6e107861e8527134449b428591fe2b62141c8bb0316225a003c24f000d0a0645a883713bd083623f84ae832b163410a83b482cf03ac1df839a82830ab44c44007800e22b205ac6cb12b502c65a688f280df0f9c24881d10789001e03780070cb622f2037c8ad00de001c30488bc80df001c45e87b30b52222c45d4007800e22b2017c2b51211001e03785f508ca0d640b382d305aa0b5c03783a10cfe18242268195000e00bc02480b1044d00be14089bb03a608341a0800706b2119403783a10c1211340ca8607082a050424b83e307d222d445f8a5b1176149c33f83fd02ce0b4c16a82d708920cfc17d82830272097c5458285044e0aac05a802e850b10541ac849707c60f9c1f28a8b057a089c463892916b108363348671000e0d64232806f0742182422681950c0e10540a0849707c60fa445a88bf14b60ff445d816705a60b5416b82850fba08344e080b10d3a089c4258049005e1a644e742859176149c33f85510d862d5410d871914050a0645d8527082a0a0445d84490686154427b86c285030a4c14d87db16a5098e35789c0841b22d445d84cd0bb61394436821b0e9e098a0ecc0e5044d001e1ac846500de0e84304844d032a181c20a8141092e0f8c1f488b5117e296c45d85270cfe0ff40b382d305aa0b5c00380a50cb202c41138477009200bc22480410d8607a446f81a10b0a08b20b3c46500de0e841ac84970c12112a0a4c7530f6905061ac849714ae01bc1d084650c12112a06dca23073102d6020886c81670bac17340b186b22a2a037c8ad0c8222b4037867f072d01be037866b0e8101be0378148815f0a4c06d828e813308541db406f80de029424b841506b20f8c1f48ba3151e0c3c186800b142a25fc4758aeb0f062b745728aff0c9a1e2c2328a0d17ea24cc45d866d181622d461a80af18ea32142778a8b093a0124494802f0132) (ReplayFast.packedGroup 6 0x19d222bca1708ae22d415288b68b5f28d42d789b896db02844bd4b6b916a08ac2158b63865a2d8a4d3c203048a269a315c22706ae03943154b698d2a2d9e592868c95232a8c5484af78e9a1a32485cb2114e629b45e14291944a186c392413f852a242c148405380a600cc09f4abf918a22ba139c8b5053a09ca544c1d3032d0a9e05d82a700722bda53fc059052d29460d5858d14fd23de123823b15110f0e1d083c3072d180e3018abf14a223dc2fc4b659176149c5754b63807209c24d8c07d13612d86579893f079e2d7e0d7890296bb0ca440348a9951e0aa23c5ca8f0c35199e45c880708de07ec24580e5109517a6206878a8bc720dc4544281850222d22a8c7a50bc617a20f6c6670aa107ae0f581ed0da52c465628afc940711fc0b98a0295d722ec3ed894c95d317e4346490395e21a321cfc67d0c6108de0ff823687370e7c481839a955b18241cb410194c2036c080447788ee08a2154c2a9157e294447b8b2495232d545568a51159a2a445924ac787f22b1a539cbdf14e52a165ef8a848f2f2f7c3cb497797ba2a123c6c9770f192b9e4bb8bc8908b21143c64a13908a2f221eecb1107b90f3e58883ce8bc3178457449f58bc22baa005c5e100150c361868ae893ab0c345754909861a002a30ac9090c29186e484861a92ff2424573460392fe180a3bec97f0ef90aa61548602927324e445648c193ea22ea298c4490a6105ee0bd88ba8dbb0d444ea42dd85ba22e234dc6dd0d3520ce09188c080db01b445943eb93f220ca1edc3db07d515be4a2856e8947183425147158e2a22ea2e8c5d111611c6e38d88bc93c7074c4f14829942622ea28ec86b0a391fde3b288288e9f0d4c3a7452b8a5622b235dc6bb1179148629086070fed01960078064925302944944b5991761e8c3558514958f1e0c56382da96ab0aa43be4b4f9172116429141b78fce18f206ccb1b07b22d540058b4f0f062ba456e80d9116619fc0db88ae81b3289c15480d896ab0c344bf877c96a72bc43238a6e84e707fc1394b4f80162bac3c14b4b862e2d1e1a188ba968b178456e800b15d21e0a59ac8b90592148a599c023004a007c37a819496630d445554b2d8eae22ea402c8050b992cae0b980b08933126459e42b1856222d219dc625067602f2594c1731699271611e81cb13891ef622487bd16470cb41218316963f296c4624b1386c22632544c8c5116925e645a8203134d10fe18d843f062d110e21e84430629102e12184a084db102c13645fb812e159227ec5fb09f91886077807f0c42261a24ac8ad13f225e209ac24f092a04d24dac0410b691c5629387d50d85051e0a38714921f26d44878abc90e722d452d8872879301f41e44a1d8ede22f2106c8bd08ca0d4c0b9820c940711a424b836308a91c9e55e8a8914da1c9a4ddc07d0121255650188b88edb1c942c8c8bf0be22a82291c8b9066a1642258c8b914062ac2189c8ad11660c4c29e811d022a28742208447048e191422488bb0a461db40b989548627287421c84450742091c45984b111720c4c4598441088e0e841968ad106290c4e45a8a5b115a0c4c224878f02e622ec33f88f5137612a2258c4b11166287422083a1048e2c4c2208447048e296c1198792962722d41908b010cfe22b2258c8b30962005c0088a1d0882091c45d88ad162610e422283a10db60ab4347841d042e0eac07e81730cfe12a2589c8b5143e12824cfc6870b2a12a2258c8ad143a22ec1238313089222cc2208439088a0e840b98a1f1052149c33f88f5072e12c410d81cf133e27e2189c8b30882111c50f83128e0b1c1445d4b0f842e284250ec6e70dd22c2c4564705915a1f5450e45318a4e1c1203bc8b900ee14c2585c8b313821902581c243092e0f8a576caed115928c645986110c8524e60a284db0bad174651889390ba12c06052839695ff0d8c40c4afd977622dc3c68795152e211257bc1ff0455280e19a8a0295bf222c5a24ad38c261fda566c8b115461a545404ac789e62b1255dc6f508661af2559c33310ed18d631a861a903f207c3a24aab842a0ef43c54793865220ba38dc46506a61c6a3c6c78d0f2629b45e34aa78fb622ea54dc59508f917e64bf85f88abb149c3ed855c952b123c24988c688bf22dc366845e834b1bd40d24a8b95ba05cc5728b1b15e22be41e78aa1161d2a1e3f6864495032ab455f46ff915a27e459982288d73259c196882e88072c6c562424184821bfa073c6f50ede10dc35c40bb8176039c2014a7f8c4e15d2330c8b30cfe19824efc8430dc2206a2a0c23d13bd04ce08c88ad0d0e15043ea813292771a1c293893a94df2bf45894a5f8b421242511c8b71772192c5694a1d915a1a1c1c54a1b94b629ba3a6c5f10e991bde30486c08aaf029c51b451d88e6059416f417b915a14742ab817b0e09069607e81a51329051e0a386f693eb22b433f852713e9284e29387d503d1252633f85270315084606780b683ef11640fb41f383e608422f6c5ed115d18ce45b842b083618cc4a44a078856085414a4a03917201f423481f6940322dc5dd8a350f29134e26988ac93c719ac03e8a7093bf0fa449a49d587d22482426c76d1099273e3f982ad099e21324aac67f12a927161f4841507c526f63048994932311944c841dd916e08ac01782150b0d03ce07983b280cb039400b8ab108ca))) (q (q (ReplayFast.packedGroup 6 0x263ee8008827f04fc45b411b8236128a5c3c3f5170d27c65628ac7170d185654786148c532e9c4ed420f990a31ec6448c9d041e18a244dcba90451102659687e710d6266a160c4090582226a3ecc35312351c062c789f0865f0cbc38046818fb21a025d4c5950a212e9e40f889883c7078c1164af9808e04fa452c97f15f1084e2e7848883d7271c10988a483c707ac0f1852897431fac40c493d8db62062452c72f1279142e2858b828dff1bfc45646518ca222925b0c96b174124d654788af174622d43948a931146218c59c476d95ba2a3c578861b115e1db430c415d82ba1002193c24f126907c60f88226863f1164193831e8fbf22ec3ed876b0fbd01de45c820300ed1a163868684940f006c00e863291370ee41f8889a847322dc10b82390529134645b8a070455054e012815309a102662c6809904552b9656e8a8f0c062b944578615079624fc4b58add16c224fc5d0c8cd14592e7e304864084ef269449f423d916a0fa411e81ff053a09da03bc32700ed2e761d081731329267e406859e8c1b18344cf43e195ba2a4c0978b150b5e216c1f04b5f96421ec40978b1510b624fa511caa3144622c21f0c9bf07c12ba62e8889287bb2d245af83dc944722bc547869515d120ce3578832921f243c5ff47519162210c2e8429b98f632143f08c89193a1d4413e829b082d11765dc88b708ba0f820b1c8b1116e058c45649a785921d3a03bc8b9059601da35dc8bd1116133c35d4887934e22d23b9c4b70e1a21b23b8c8b510621dc43b984c68013221c004490f921e288a2b6c0c90ad90ba64188a5b1031055e20b827c80d32adc55c806902b6055c1744b8b99462e2a385c6870e1526164a789c913092e6e54786028e8f328c3a34b99865a21da5cbc87f075918a630f8628855b1a34156878a91a322d436688d09723057c3b3462996fe2e42175c8bb0ea62324314888507a90ba617482eb118d2a0e39683fe8d031a0454142e788c60b9a22fc84308bd2e561b6835312c52e4e5be827c97232df41c14b8f982a04945544b8d85522a3a5c5cb8119360e0c3a38b7c971313bc4d04b8598f22e125c3cbb9116e1e5459f88448fbf1abc47a43ff98520ffa280c5010fbd26864d087de970b26846464b83983630ba3cecc190f39242660c8c2e8f0b24243c2478392121e0a005c00b0f050fe61fc87828fc7333c3f14751999e1d4220bcccf082d2e0666887e296ff33443a84b7d99a2105a332c07f0cc9199e47286668aa31e842a84b6d80262db25bbcb7711651a6e34d88b88267045408b81328a830d442a04833823a20ca251c123094518564bf86149217242c1c4497f8c0625fa5bdc6f512352de602084be90df22d4366886f0459246e20d891a90df1294437426b84d6253a5bbc66b0d112c3e282879a850f0a2c143831a86d30da45874b75915a149c2ac4b738dea14a25b8c8af135222b2140c333065a0a02511c8b51746288a0b0c161026e21b25b7c04b0abd2d9e2a1867f072d157e456854311d5127e2af849e83632e8c45a88b71772192c0d84af795ee1c92511cbad144528b643185f114592d8e4ae82708acf1fa42b34977957a276c4bb889896bb210c4a94b318e4a28945b34b0388ca2cc43074389977222dc26f8b0286ef0ddc1c446ff8cfe1bfa493c251124d243e5d78bc3121d2d4e232890696631194525445d967e1172597cb070ca22c12097c025004616ba092c125024e115a096c12d025e115a58ac01b003a16ba581cb21167e233a516ca2d02b512c645c817505a212c22dbc5a10b6d2bce0f8822a85870b0c4564ac191462b62539c0c913451a661238698946b0d4c52b840f07d22c0a50bc49d0e9d284e4578a8f10c62d9a4fdc72717fd27be45a823b05462d8a4dccbf71641266655e8a84932f212c584498d9056168440c491b96a20652485c4df0f61233e5d688ce91ef290c57948f3849e23da467cae71215209e41d882710351b2656088bc8d3f1b2434f43d186da0f441fe85be91570fa41fe881890a311bc17347bb965a21923d8cb21128e29ca0d7c1af127d11d623d8475118d0a4e457883713de2404149822c8ef7103459847498cda303460a46a19496294a34dc07d0f611616335848a885b008c010801b03a619ac47942d9861230d2156c9bf02b509be5a98add09e508165d68a12828f22f455884f480e322dc03888b511762c543f888b700e2051c45d876b133622ca0a3c8bb0ed61abc45c82c9116a21443a4814196ba22e208fc8bb0fb623d2038c8b700e2080c45c8b2d11761abc1024071966a2cb41f4824306c6125c45b8119023a048c19688b30c1201c420e8843160622c45688a57055a161418a4071915e22cc304832d165a0fa41218363092e22dc0008119023a048c08f88b70dbe22dc0388b2f117501c6121832d07d222dc08c811d00e200d40a0826e80e3000424b8243116601c433e8609001a004c2508723115901c61968b2d07d20d8c45b822700e219f43048b2d0002233c331839708ca2ac44c680e50f761a84435899680e30c54591842d11761124357888b1156051c44982d9153a01c4490411f91622484156811f14ae20bc2c2c8bb0d5e266434d877b0b091f1e19983168c3b2ebc30e46dd90ae1a22242c4850db90eb61d6891b07610b0e33f89fa812f025c161469f8d3e1f1a33ac8bd099e) (ReplayFast.packedGroup 6 0xd4c1e08a6687d7296c1f548db85ae1d4c43b486182462a6a1f5c86107d5136619688a683c71abc5b24131916a20c43ac822914b6136409881e2910720c444188db1356250a453c7db130227b2445c8bb0a4e0f544f586c48ad311945518a8f15ba22bc5b088b10d2a27ec24c8a39146e26fc2b480cf15421c944848af1165216bc5518b6111621a5455489fb11ce12645dd8bc115b10e0e63a8c8509de0e0a37bcaa915ee29220b1c8b1116e210c0b146518c12229a31dc92d116502ee01a80ba8bab22c42c9863b039217520e0c65103811a8e45a88ed11d117463518129148a08b440685d08d7b1bd4445871a84b3259c12e825916251aee04980eb073519362648a5e8c4722c438d86f50cfa244457444458ef602c221cc8bd178a0eea0d4c1a9117909de27989f083cb09dc47341a9978a1bda04ac8b3010722b404180951162182433e807d16922f1423780970122020421c8ad10b0211c43d986bd035222ea0d1c24f178a125c0d188ba83532f143fb84cf05da1834535818d03520792041c083012a22c430487f10fe625d445640838106111404a88b10cfa18245e2895106a62c041df8b0908660ebc45d80fd127622b20d1c5270345111604a88b10c12111423888ac888b025422288b089ef06941d84445978a1824360867d0cc6188c27b86bb117506360e9876881072dc430480951162020c3f887f30a8a1602041c609012a22c433e8b4900fa2f14304846f0122025c0408439149a22ea040c0830102063221cc44508720eba04ac0951159068e18e84490271025633f8609169211bc304867f16e201f43268091034603ac0c681b915be22ea047c08f012919365e288bb0a4e2dc403e80f10cfe18245a483bf075e0db4326868901d6063424581b90c6d2f1644588ba96c30aa44588aa30d2a2f121eec3dd115d2d260e984c08b0322cc33e8396829f0c342798a6f0b022a02089c0250042053c08941fb917207ec0a04095812a0632142cb2f05090f7656e8b4916c20f72090c0c7129d010e12b812100852f2e5198740979322cc32187b30f591e16301887115ba2dc2323c7850f06191c56e830c914b26fc4b588a4971f22cc33887688bf722d448380bb00721fec5814093812617ea0acc8b906521a6a0a8c15902a1043e085810f171d2dfe1ac890495871b8c561472391661a0c3914a97955e2a5a536c90b14da2c8254bc999152e1c9a4a3c799128e2a12484caa3121222c2561cb7f11ba2b0a5e3c8b1108624dc2d54b0f96fe2b0e30f8bc6921f22546058c1484eb09d43f8897483d707ac45d4419961e2b0c4e589db0f6e1b8c5a08b81178d0ffe45d8c0b0cda106439683ff121d2f1e5be827c94932abc4e7c9fb152e2aa20abc7b3139d049652e84ef190a239c0ab812512f1055e52e8bf709de3214485815692ef239c4bb4629891a2c84524415791ce14144c789cb162a18a40ab4bc3915a150c46040f3877e03ca5c7c103118d247650c81f9123929264e5889914912da64e58a4993b6055e64284ef02ad263e5908bc292f326645d6881f149124264578a8f16d1238e231898f12f20d7a343c7d311c5173e45885dd0b9d084e4588687135a084a449c911112515c65fa88cf11ce2fd445c889912122e3c2b84bc5964a06ba5e1cbad15522f0a0cac25303292f0e2858a48978322c434389109707276c3a4cac30e922e0a560c3451581284e5128a8f164a284c56045318a6a14c2560ca25115a1a34560878a82a305441154bbf9772137c59f4af7825e04b45d88af6976713bc64c4591927e16440d7400b8bc2002a481c9f500150abe45489f4813f2664157809e82a703ac010801d0b1a054a0d7c8f7035e240c1e74bb1825e2c5442d409f9332027c5344b8b93b62b5c5c5481f9132142c3368bb286970d2c39688bf0be2207c39a4ba993b617f45d44b898e9a117259fcbb9116e2a143cc8b3f11cd29a65dc88b7155e2ef2452c8a5127d29264e589db02ad0f6e4cc879d1726272c5fb87b70cda0f6a4fdc61d13f51e5e5348a490f2d055e37189a102ad243e5c28b8916822ec413e47e39772243a0abc7e31702055a5d8cb7d09de2e0251ec8431479101e45b840705420a621c1cc3513b6302c1c147478fc21d1c5d84bbd93322cfc3934bb78fba2cfc55e4b8b8bfa2e2a5c9c99915522eb42858b92976b2aa459f89fa97672fdc5544bb18c2e19e413e43838dc630545c089c70cf223741c18c990c2d2ebe33c86170705226e2d0889a8c3f326430f4bad98161e5a5d5c8d504dd226e4e0889a97171f845c54ba795ce2c8444c89db0bfa2abc5548c15138e2b5c3f08b41174e0e0a5c9c9cb13b62e4a5d4cad70fc22d0413e8ba796fa13bc5c043db91322d044ed83db04f92e4e37189a116fe2e045c943db8dc62e045be439387b612645d7839282a7007401081528b83004400a85c0973f2e7c4594b6d801a2db2233cc9d08cd1d1e64e87468c3f327430f4b7f99362dfa5c0cc9b0e8d2d9e63d8c8895cf2ebc57346179946185a5a0cca317011f8e65187e28cf3328c33c479d96821e723cbc7970f391416282879c8f332d043cc4a858f2e1e623cdcb410f3529a63cb879a92ff25fc5344a43948629a2393c72715092af63938c008fbb2af4600472983a619722bcc72908b90cbe4a1832e847b08f42bc470b8e1622b2251cb671165)) (q (ReplayFast.packedGroup 6 0x22e400488af000e22dc59688ad0cfe18245e2849700e2211c2428aa7116a25a446588310d9a0d7432d86690f0e1ecc2be898910ca20ec43384cb1466173424f8a44844322cc0d188b9001222bc00388b7165a22b4022867f0c122f1424b80a10eb60b5400c88b509661b340c5883111761a8c42f87db026d069643587e70f75068e02288b3043a068c45b88b30c12125c5688b08834701f40d18469008a22cc30488ad178a125c0d282211166011410e422196120ca4164824f11760294170864512921f6c0ed82c30e3214c210ec609178a22ec3b28266834b069445688b30cfe18241cb41a580122dc403e81a308d222b402288b30cfe182424b80a50a86283412a87f506c6103c19482c908aa0b841f78319117611ec0d28103058a2b7c1a3854b044208740378b96834722b402288b30cfe18245e28b2d1176099c29389490592102c0228bc511661824596826705920ca445688bb129219fc24b8b09014a068a205c8b710be25143ed887d026e1de43bf8767014a10bc2298a0c87df24c41704009801222ca133c8bb115a150c1334009915e22c40b4857f0c1222c433e86630cd22e3c1f78169014a125c58488b90816093c45d87f711622f1419688ad111600242a8440b916a125c1f7840d049e20c402288b10cfa05a40528b09117622e43fb8bc5115a26f4328832f01fa1a7420588bb06b210dc358875e881719145598961127623d40e7814c87df011445888bb02d201c4456832f8c1a27e215ac4490fa6191211ec00f0022095c3c940678122019a0b4c8b30c12058e33e8396808b22b445788ef02d222cc0228c8509de125c0b183ef17ea22e4457824f06c624b44568a15116211940b98b4d081a2aac450847f11a60ad461a80a50d061dbc429884f10d621a43318c75085a08f445d866d18162c6c5128a8f05522d544ea8add09e62b144578b61154622c434a849915ce29b444c89db0dc622cc45686830cc619a4563878d091a17f43db8bc900122eec5248c15138e237464c861f08ce09f427e87350e5a29341968551111505a64598045092e22ec1b188ad02e611fc469876f0f66266a022c8b3115a058c1f788b9125a22c4341804510a60e5a022c32f02c622cc45683ef117224b44588a3102c60fbc45c88b3125a22b4458864306c611fc0b9849711a60bc417a833302c6093c4578465169a22cc45683ef117224b445886830cbe10b411e883103a60f8c3b788bb10a6184c205811910661a742bb895702d2145c310848b0f460394480849d0b72010406080450889102e45788b11166184c1f588ac865f058c127849706c61034457846502e62d3445988ad07de22e449688b10d06197c216823d106219c40e983e30cf611fc46988bb0ede11143218a310de61eb430984d514b61d7c411821b135621d417d803f0d3a2962022c04514fd08f645a832d04790ad645d88b30afe0bdc39184bd13d6184c2168537047909360bc852a82c722cc12688b1116e058c05288ad0d0622bc19782b487c72164321432f916222cc27488431306190c51885ad10b2184c3804163915e0f8c0b188b50486125c126832d062a28641f788b9117622b445b88b311621d6c2748683165a210c4c18a3d12be12243ab8857109e215436e8397169216b429e87010466102c37c803500fe0fa41974163849a22b445988b1116e058c3088bc9115d058e45b824d116222b427488b311761f6c03886830f7227e436781628f7322b445988b70fb601c44fc8a2104510f8e12688b10afe22cc33e8aac849b125c1268011002e285a126c847092e09340068a16849b2dc40b980fb081e11fc1b1849703961fb411383e313021a2c4d7857508ca09323adc00d0026028420546cb86c60fa458144b1917a22e4258875a82b3056445a88bd1166125c45d87d30f7223044b88aff0d9622f457f849706c6078423f86f5116622ec2bf875308960e8413346cb917a125c1b181e108fe1bd445988bb117213d41d086ca92e322f424b8aff06c6078437a88b311761d4c5e148c1917212c427a47b996de1a4a365c9491159056657f86cb02b1099e45689491181056645e8497116622ec0ac836303c211fc2bf897082b322f424b857f115e1ee43a988b902b20ca403e84f5040e1d042cb83a115a220c44d88b5704ce1bc257fc8bd0afe0b2445d88b9016a22f451a88b495d3131444b4ac19412237254dc4d511792a0e1de80c7130929ae23482c902bd299e47386f6949b119456e8b1b17462a4c0c6812f162a2ec449a8b2b15e1282645c8bf50cda2a0a2bfc8b30a8622b206fc40d06c628a406f857f084e15924ebc9d7117927ae308864293a7212c01f49818146010a4b8c8bd115a1f5433f85270f7e1f0c45c84f5059211a41d08b9092ab0db457f4951917a1f9c21c49438bc22e6c279493b8892129645d85270912274a211c8af0be22ae455b85ed116a146451684a5066601e4211886c85a322e416889548a3b2824074851c926303a434d470780ce1a6a29dc7070d8a086c37a858d06a614ea313c3fd1062189c45a47578eae217a1e7cb7115ba28944548871079e284a37bcadd0ded24461e7893f050a186a033c2e1007e019c4b84909944a2b02474c8ad1176149c24a89c105051bce36d89308d3321b434c86f28bc7226c08b83ea8aa326ac2a88212878321ac2c185110bc6) (ReplayFast.packedGroup 6 0xe00188b30cfe041201dc045116a002445988310a661a2442c893d09a9000e45b8073116211fc5b8817303a6014c214843d013205f40e9804517462c6c5b88add00e62a9400583d90bc222c40b98bbb116e22cc61a80090036007445f8b15140202c445788b30012011445a882b0fce24f4353886b0006014c21e81d300e622c407d88b708362cb45b8853311760da431f84d513ee16241e0848913f2143c52c8821007e2b2c3fc803a816331d427788af151e270c64288bb06d213cc3368c0b0bf22b140d78a5d11ce251c4cc89cb11321edc4ed86e3170219e413e8617193223744e38c1515522fd4194807d13c6274a04cc0fb083602c45a680230131014e0e9804517462c6c5b88add00e62a9400583d90bc222c407d88b708362cb45dd88b5001222cc4578a8f106214cc5cd85f909e62b144228a5d019a22fc58a81af11ce26643cb810d0fce21ac49e84d513ee22ec1e089f91436208442689f300a601fc065410d801205f461a8c7509de269c4e58bf51176302c554866d1132243c60a89a1138e2e145c08baf1932321446e40cd80e622bc45880fb116e106c23f8b7102e622cc1a98465169a10b404c40cb8182239405b407382fa2dc4232817311660024341810503a6011445a80cb0d1e10741a988b7155602c4086807318162fd400d8b15019a31d423f8253114213bc45d866d190a2b745dd8ba3163630d44578a8f061e270c50a830d158e13cc5008ac5091a29744e58b210f6e22641c18aa911ce2894572410d96e222dc1948355079201f407289d2820b22cc304866280e701cc429884f10d2219c45788b30c8614f400484710926123c5b88465008a22d41a980cb11761a3c41e8841083a2cb423f8173116e20c43348a330a6626ac13287d10e060ed41d583b901fa28bc44e40cd808a22d400488b3019622dc596886b1056159c49e84d513ee25d41e088ae819722cc3d983e280e722cc30485810f660c62030cb6717661d1a022c8b30c122dc423288af008a01840d680cb00e61fcc3f887871159032e0228061020a2cd445988bb081205f41968443116e22b420d843f089211940d6834714560d7435d842b019610cc48d8047052a086c47a40cb82fa10fc45b88ad083611242218315086e246c0238295043623d2039c17d00120cb42218347145606dc40187fb0d760a9a030cad1116501160228aa502fa22cc0048105115e0d1c61a82470d523214456868915a20166512823f048a2a3c1a98b5309de31d45588a1517362c6c56e85e109e608ec4f88bb9158a22bc2328b35065a22cc51585af00b2007c45f8039007e0b04450818b06f218642b98073019a032c26f8a69155e2fd44b3825915521e5c0728ba50e92272c2b2839b1526276c3db810d0e5e1b8c54a8b81175e22ec6058ac1193101661a98b5308ca0cb4581876104b6039405c807312cd011602286390fe21fcc4ba88ac808b06ac0d68105115e11941a3817d065a22cc2218045068e0194072823302fa002419681ab088606b408288af08ca2cd407b84250276018433783bd0b1a062c01c8059115a09c44ba88310a6501861cd83b30dea0692022c045001a01cc16a80190942064c0308433007e22b432187b3032a068a022c00902fa069c24e81ab065a04144578437143206fc03c807f045e22ec21f8449088622cc59a835d0ed219c433488ad02ae065445b8b51083610ac0248045027e299410d89ab0a2906fe1a386f8834f06ac0d68465037e05f4004832d0356110c45988af166a0d7403f807d00f222b432186890f6619c43348195116e069c45d41bf868e02440be832d0356110c37c803f14562bca0d6c17d065a111c0bb81ac820b22c40d5835300120414039807900fa01fc45788b311622cd41ae88ad0c861a243d986710cd218e40ca88b7034e22ea0d6c17508822c9a0d5c0a50c8622b20d3c0451106299437686eb13561c22022cb35116610241a9832d16a601120cac0090c7211941a3832d036e140c3fd85fa820b00244588105081611941a3844705aa063c07286f8820b0414123823b0c7222dc3f98275115904161a9840b116222bc0be800908ca0d1c196810502e611fc3a7818f0326123c24980e503560adc4258483034e1f9c41681b707220e543ff88b704f200e40ca41a786a60d1c19681a6820b0d4c0be88b308ca2cd41a3832d178a19f456881a5017a00fc4b7843f062a2d4c0828ab109262b2c0c98a2b01ca027430786f913ca00640df8af4834f069c0d680bd007e04144f28a50881722bc45988b1166a0d7420588b71176126c5e2867d0ea2224a205ca1903dd0d765968b34868f22cc0e988ad0c121a2218cc8b3178a18243dd42c594b62afa13dcc0b0cda2a7a10ec0911685076645c807d0e0d068e48d88b683170cb44c2417d973e22b2038c41b179e2c542d7827b0b1a03c41d640458856119448e827112da00e40ec876080130114459821d008a2f1400488ad116619fc30482c500e2295c5b880a1003212cc499818b0c6222bc0d188b9000e22dc24b875b116a22040bb8231081e2cb445d8b650fbe217c3ed821b0452000c09b8145075a11940be858d0b7a074c02e42c5801201c452b88b3034622e44578007116e2cb445680450c122f140e58aa711762d9447685271292086c3cf85c111a1088645689ff117501c611088b30346))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5128a8f15462c946058bf5117222ec3368ba316362d5415489d50f060f6405288ad115e037c56e84f3158a21142468209190a13bc2b480e508ca0d1c3db8045031e2bc456b820f014e1a3439a8a37167a1cb449a88ff07c105b650a81d3181622e445d866d17ea2c6c51282a916aa275456e84f3158a242c44c80e508ca04440c78557079505ae60588b9117619b45fa8b1b05522d544ea8add09e62b14485889911ce1e0c1ec8845091a321445988b1154a001c0b54111990a2c6c5fa8111117105ae592811189de0d1c2268af10dee011206fc8b30cd6082a064c6e300a31edc2218b81082e09f2027c3a1009b2b444594049915e22b402488ad0cfe0e841cb40499176149c35e840d014619fc121804904920b3409c800705ae12742fa804d116222ec2ee85d9091214a42b7821b05460a7406f822b07ae074c032404d8492012445d82cd0bea001c45880a3093a0b5c1b2867f0486013410d852f04261d043348671135501361f688b10ab610342248587051e21d420380df08220a7c215804b009a03f431784d3009e014449580c902da077c23d847502d604440aa81e6854305d424e41e985ae287209cc2491176149c206836705ae22bc02480071162090c46f81e9129a1b14480821b04261c5c09c82fb0e7223aa09cc049049222ec293894d04360b5c0f488af000e22c446f890101da10341b383ed0cfa0cb4121813904be24542c9832308220a84215834100f213ec0688a3b07ad04e612488bb0a4e0b5c02488af000e22c41b3867d02710d9e12488af0092001c16685f50c0a22ec16b88b10cfa0cb412180a50f7a15fc32c874b115a149c4fc8b59090a22ec4578007115a149c1f688b10cfa176448a89ad081a0d9c4a6880d043616ec19180ef02aa0dc2242c3671116237c2448901026e267c2e7437188ca1592166c2cd115e012400388b10ed219a433883710492012445d88af000e22c4121832d059a1da43388669115a029416b867d135a0d9c4d5888a86e3092402488bb115e001c4588243065a22b405282d70cfa0d9c44584891356173a1b3c6bd11750b3602488af000e22c433e83968493012412484b5115e001c45880a50b01092645d804906e222bc00388b10cfa258c40988ad135a22ec26c85cf0909012645c82c905960b3416388b30092089c1b389c5116212d422988ad07760b942c0404981460124458867d006a22bc2b982748093012412444a985ca0eea252cb71168912865b88add0bc1105e20b800316f9026600188bd092e0262082c00302090436001810c893f000c04c44998cb622f2242c4a51179020e04188bc890314cc45e4467800612c20acc00302b1116e0018ac281f322cc33f80f9098105a60b488bc88ab000c57f4453978a22f220cc0030831113e0018b0e87ff000c1ff444d80062e2a225c0031751111e0018ba6888b000c5d5420f8006083a221c0031681110600188d4887f2b7c45e443d8d5222f20a3c003028d10de00186c8823f047c45e44338d3e22f20dbc1b7117910be56988bc88532aec45e420d80060832073c0e711791096001871a85db0bb445e440b8006113a204c00312b10f8e00187cc8793000c48243c18c1222f21dfc48111790ee62cd88bc8707000c2254379800623e208dc11b117903b600180ec86e31e3c45e4369800613d21aec00310710af600182bc868f000c46a432f8006116a0b2c16511790c76001860a8633000c52a43138f1222f2172c7b311790b0600189e0856f000c1b842a78cb622f213dc94b117909d64b488bc84cb222445e41e18006078212cc0030a0d094e001844c849b133c45e408b811622f20dfc7f1117906b63b588bc8357184c45e41a78eba22f20d2c7e71179068e3f788bc832b000c257417d8fe622f20abc611117904ee45988af000e22c437a88ad12c2149c09d857f0abe1c2c025894d043613e209dc007116222b44b085270cfe21dc18e894d014a086c1a1855b009613e2086c8bb11661a042bf81590ea61b844588751153a1efc33e86870f8a1f041cb888509e218b41724105917622f424b88b700c222bc08288bd08ca113a082c8bd05ae125c27a88b9116628d448f8622819b22cc303866514761982065c4e313820024058c949045902665bf88bc80e722bc4588695151e0c3c5668aa3163617e40d740618fb622b2029caa9008b09ec45d4009915a146c1268636800722b400187f30fe222cc4fc865a8007002402288b500061b3446c8818800722ec5b8846502fa22cc3048ad1116e302c001866d11720ca41648083161200ec2208b4903b1000e0398aa500a60efc1de8045174605f458d800315e22a3c187864707b22dc456e830d001222cc4578b9b04de2b144228bbb14ba22dc438803b0bf216444a388e70c12285464283971692228445a883115a230d44568a250f662b7c240876d10322ce454b8a930626226455e89db182a17f44e38ad700c21cd43968bf5065201f458e803f14c5014e1a988b7115e014c20d88b30006182456888ad0cfe196c3d984a911e603f41d783ad086610dc10d87f712c223d2039c045000622d400488af106222cc29986090b020cbc4564053915a002402288b5116622c400188af0c1216044188533065e22ea01dc67f1159000e4568b7102e6000c45c8329059211a403e88af0076074c3da8667007d) (q (ReplayFast.packedGroup 6 0xb2417083dd088222bc45983c303a600fc05e821d01aa025c04088ad0a7e14f452f85a1048e18f450588b7086210ec1d743c3915e22cc456853f0a7a1a242d08605163e2cd445a414382861ba43738b0b1159050e45788b3088222e403e882d12a620645d0841d06da1fa42a2859706520b2405c803f017a023c06ac8b908d201f417083ef0d7d023e45c8b7108d201f40478097010202441d683b302ee05d41e1843502861a6c01480d48883110445b88b3115e22b4052863d148e13142c788fd1175110e5b88add09422a3c30184f2888322e4220817506aa212a220c8b9065222e416480a50b2e2dc434d88b900fa11a41ca818e88332b1c06f864b0f290cf65fb8c8509de0cf220bc091087610c404b8081075d0fde5fb89fb0c3a142c5d689db07ed104637e805086232ddc456424998ea2fdc124831087f706fc0be83fa880f00fc35f43fb8a8a0f121fbc3f301910f7645c807d08d20b2419483ee87b7209c5e541f783ee16621e2c4b500760e5a19bc7cf169d0c465d6850b16d10c2619b82e3133a1afa0c5c9ef0612062c25a4309894622b20c5c3c5003e007445b87d3115a23ac4d184e3113e2c2c0c5800106220c24051835306f10f160e9874087772d9c277844e875714c4170439f892e2db424b82c908d208f41604019814200621b8c8710b210d9600982c908d2125c0ba82c085bf1a6445a406780ce0b7a168c011002e0b421b0c7c30f8d0d760e980bc869f1bd423f8636800725e400183da868324d4158433d931e000c5c94305905a189a180c8db13a10a3e19e828e85eb045c430416582ca147445e42d7928e2cfa04ac09511790afe40f88ba853f0b4c2e0429d88a60eea13cc5ff117909861b08003104909264e787e284172dc41ee41e794921f8a0efc2d71439061e45687db15de15620bcc1e911760d64459867d153a174428f87a7128a1bd4206817909fe22b20bcc51504361c5c38c8a75075505b6514805b084e10d4049416b86a612ec45a80bb0dbe1b944e087690cd219c40c6806d014a210c33e88bb0d0205ac232890682d722b42a984e90a4e1f6c29e89f90b2a24e42eb83470bb2177c520839f02f2221411688c9000a15ac0c540bb9086205c40d80bb02d622b205dc8bb1086205c0ea84bb116a02ec11d83fb115902ee5ae88430f9212ec45a8b530002206c1fe832d0cfa05b41d08ab1031a2b3c05d416d90861f2425d88b5102e07542328b3504a61bd45b288ac82d713a4421816b0c8613143a081870b6212fa0b5c67d0a7e27e44e085950ed216b42eb4111948e254c49b89f9098a163a027c455186a2ee41648bf518162dc456e8c75190a28d41a384ef0f6e22d45d181b115e2192c44c887113b61644027845a81bf13cc5638b1081a3074c4da40ad8d9a20c440d40a98e221a12053c9fb008901fe22984a880b713dc1da404d80b60b4c45984b50099016e02d82c9116612d4026405b809222cc25a804c809f2b840224049860a22cc42580a3009e029416c82f50602016c17d81e9103a05ac0f3804903be22bc05288b9116608cc1058bbb09de32140f382a5144a2d5445d88ad0a4e19fc3368c0b16362fd406f8add06ba039435e8465068e1094186856508f6098414b804b09a623ac14780a707e22a3c0688b19055205b42228ac7158a1e54485848d1132276c2268209008a014452486e318ea01fc1f88b19038e0d3c50a83c50eda15bc20d8aa280ff063c03f8521142a296c3ac876d057e19dc55140a7814a079c45688b301be03942328565084a11ec130834715e228945aa8add061a22e4119820b17760a9445d866d18162c6c5fa80a7015a02a45478279142a28dc154816d0c3625fc1e581ff158e2b143ca890b091a22640888aaf0eda1c945518a0710b5029e05288b3117622e4119820b190a079c45680df01ca11942b2842508f6098414b804b11d60d1c5788a2516aa2b741868bbb09de0a943368c0b16362fd4032818f00fe029c0558521142a28dc13c8a5b0eb22e340ff85db088a2b1c5628795091a0924503867705562c0a124caa30c6a2b941a2890b1132276c0888209155e014439286e308da31d435582be83bf07a40528305009e016c051881d03ce0bd4180835d049105ae6428305144a22b445c88bb0cda212c6058b1b11662fd405282d903d222d45d181df060a22ec4568527116622e402780a502d6076c38c86bd15d505ae45680a5115e2a3c06f816d11660c14456867f05b2013c052884b177605ac1eb41df916e2ee42ad87db03b6192c4588aa50942129416184e316e222a41ec8add151e1e542798b25091a2b140d8889903be22bc5b88add117222ec3ed8a3f190a08cc5fa89370452270428681b3101206bc4738aa9008a211c22641df98ea211c277816d03bd0a3e1fb828e84c309840aa828f83a2118213eca8f16c109265b880e508ca10942b2847b0492063c055827102aa0fdc2304249815a071c0e88b6283cf22ec4568527116619fc11988b9116e1f6c0ed84e30d7a0d1c0f3420b917622b40ed84e30fb6149c33f84410d7a079e57586af11d1077e570841882db2b7451282a9115a2c6c1a38af110e22854488416b98162fd445c88bb0cda2e8c58d8a2516aa2a3c15489d50f060f6405288ad115e037c56e84f3158a2114246890b1132276c47388b303a628540b5869502da) (ReplayFast.packedGroup 6 0xd3a064c8e7000502fe022844a812b1fa463a8c85011f13bc064408193320afa03bc7990f3a19b44dc403797ee302c282403382de22e40198037116e041c03b8081001e18ac04a87fa8103020445c83290066041c101896500ee05bc237807d006e22dc4258b4f12ce221c4b683d1120e02fa040c037116e020445788310d9a041c03b816f1172023c237807d1166231424088ad11022a6c17288b30e52197437c80e50b09041e01b88b7115e22d436688c5012b22cc04088ad05ca0a9a047c081006e2ee445b803318ea2a3c18788af1172180c4ea826f16e22b74237808f097622d45d282030a462c6c45d8c0b04ee2b1404a88af16e200dc45b808f097622d445d80810a46287458d88b9066a2bc4547860315ba21c4237807d08a622b449f811f0a4e1ab44a282dd08d902560928c3505b2277c3488303060e0bf41fe80e5110e0c7a047caf1151e180c4578b7115ba21c401988b908de0c3c4ea826f0c8e020401b8bb917ee2a942fc820b170e025458d805709be239c5578ba51746148c50e88bb181622cc5b88af10bf22b7457b8c75096a023c5ca8c35120e18a435283bf1159025658d88b3006e2ee4547830f0c0627541378af1115e2dc456e8871154a17e4105805709be191c5c38081116e00cc63a8107010212d401b8bb9151e0c3c30189d504de2bc44578b7115ba21c455285f90416015c26f8bf70712191c5c38453006631d450783fb186a0cf457b8094820f148c45a864b011e30d419e4081806e2ee445b803318ea2a3c18788af11722c6c08388af163600dc5dc88b7006631d4547830f17ee22e45b88add00fa0c341fc832905922cd404082e31746192c25d84d707b20d4c5528443190a20fc3ca85f9158a13bc19786030362297457888710b22239c5d68aa90a160fcc02886e31176042c37088b318461eac3d788ad0a860f6a085c89518163052083cc350102192c25d8353154a12945b88add07ba2cd41978ba315e20f640a78795158a297419e88e700af2a3c45786030bf20dc201bc0370102015c01b88b5020e148c36c84391165041e02b83fb116500de4578057006e22cc047c6d707f6231201bc03700ae22cc0ab808f0a8622b2047c8af0dae22e4462836d10622cd4194807d0e56081c59b841d059211bc3a0859716ae26c405e803f011e0c2437840d59396104201bc05701aa22e419488b30592055c33e88ad11722dc4237807d1326150c01b40d580ae1b5c457883110320fec459409580662abc124405791720ca461a803318ea2a3c18788af17ee01f4237816503ee148c0a082e1116a2e8c10080951636015c4588aa3159a1a5425d890313ea2eec1ec80d5074205cc1be8af104de0c440e98ac50bf21e1456e803f017a211452e81af0d1a216c0358b5f0e4a32141e683f681ab02540fb820d117201f4019846f065207dc17080950a4622d402b88b106a606540858ba3163622bc547830f159a2a8c48183d909762eec4fa869502ca21dc249848f186a31d41378b71158a2b744228a5d00ce17e40e381af09d6239c19e4057812a22bc45c88b302ca0ca40fb88770926123c29188b5106201f423782e116e2015c5b888b9012a22cc0fb8165065221dc237807d074222b457181d3007e02f420b80d480af015c0ec81bb154a0d4c0ca86f5020e231440d85c30b92171c1a385bb0b3e198c4f486071382060c0ea88ad1176149c04281c50a51076601981f70a462e8c04a8b1b151e0c3c5b88add061a0fe41ec88b902820804237807d06520b840b28877091e124c02b85a702b62a042798ac5108a30d463a8bf70bf206bc467820509de076447f8b2915e21a343928c8507ed076645c832902ca07dc03e846f05c221dc04a848f16e2124c02b81410402169c0ad84ef190a00cc45c81f70282080445085231746025458d8a8f061e2b741868a8109e62b1450a85f9035e08145fb88cf07f20f644228c3518ea0fdc5128618820f22cc36d86d5115a2704571405796e222bc45c8523116a20c403e846f06520b840a080ef01d60e341b98385032a076408581d3038e16d4020894f01aa041c02b826d118d025645988b903ee0504100807d08de0ca41708165012a00ec25a8b49007e1d520fbc8b3117207a41648453096a10e44d981bf0f0e22b20b7c8b9058e07ea0b2c8ad014a0a9c0abc8af116622b405288b90592287c0fd884b13c61d02045c30d029e29bc59788cd154a117c45b4081966a22d2019c033115e10f445c816f06521b5436d8157010222dc03e8033034a114c04a808b07321b041708165115a22cc01d8ad11692101c07c4157916600cc0b78473034a22bc0ab84131175055e21e81570356296a0b7c033116a05bc50e852282df00cc45981a50539050e0b781f6810300cc0db88ae80ab2ce435285b2806f2a640334033810222cc45788b900fa22b40198b5d148e1b7c37289c112e900ce01b8369117201f4164832908d20b841ee8b7100aa029417f830b0b2e00cc10e4055915e2dc445688b908d201f41648329010222cc41680670b2e063429f853d1382273436a8b35116900de341882d074205dc0ba8a9906fa11c429e81d3139a226c00086d50df222d2019c055052e00dc01980b68103110445c8b7108d201f4459832905920f7417080810b2e00fc10e8a990cfe22b2040c8b916e201f423481430652))) (q (q (ReplayFast.packedGroup 6 0x26a456e8a1518162e8c04a8567061e0c345378ac50c0621c449f8205158e1e3416b846500f219fc61a83970a7a14fc2d085e3149e2a9428885f901fa02fc05e80630d6610c41bb40a99746239c10288af116a20c44d48add16362a3c187830d0c062b1c3c6868f08a217ac36a86db149e27043f5818515c631d44ca86710cd222143398002813f2b8c1eb853f13810256187830d14de2b143018871127e2b1c61a8c7501aa1c94512861a80a722d441880a9096d00861a38af1023e30d46428021091e124c58d8a8f1176302c029896b16e22b7450a860310e224fc5dc89bf155e1c94512861a80a725ac547830f16e22b741868a6f0c8e2c6c5628b8705de22bc50a860310e224fc5df8bb909be22dc4df8033144a1e2c04f889913b6082404789370221008604a896b068e2bc4547830f16e22b741868a6f0c8e2c6c5628b87177222dc00d8353023e13bc64288af137e0bbc60580d710e224fc5df8a150042137c5d2864b1102014c5578725144a186a029c8bb0fb6149c6058c3505de08d401989991132276c2268209008a023c554893717ea27041908a6b014a0b0c4be80b0804322bc45b8a1512d60d1c5788a8f061e2dc456e830d14de191c58d8ac5170e0bbc60580d710e224fc5df88bb0d0202545dc811f09de32144df802111ce014c1d08131179e2f4439e82bb0e7e25244428a330d1104c6187830d14de2b1452e8c0b186a00cc4cc8899089a01143ee82911525014e1a98c0b051e119408f8c3509de0bbc01982bd04a60c741e4847b17ea01344678a2b1132071c22684eb00a5044631e8111148e20444fc8ae881af2a3c3014095916e22bc45a88810d9a2e8c5b88add17720d1c57884650cfe047c61a8b1b06a6321454780330976231455280570bf2239c04a83a11382094c0ea805e812b00cc5dc8b1b12d62a3c1878b7115ba0c345378ac51746297445b88b50c96191c5c3813f133222bc36688c5110220c411a8ac915c60e5c0e9853d084616843468c750e4a272c59d808f0fba2e0a02fc6f516c9006e08f8c3506a613bc6428a8f061e22bc00d8033012a0e841a38af10c8e180c4ea826f080601e40bb817512ce094445a8ba3116e2ee45b88b8711a2192c52e8a8b11ce266409f81310926123c218830b05f22b8c25d81d316ae22c405e805f0056031c00c80d7076d04c645a864b115e0bbc11a80331176302c29387db113211340228aa917ea29ac4be894910dd025601981d91176149c0f681df05aa013417980950476259c26c88b716e208cc03288e108ca1af4072894d032226dc35789f9106a03345bc409583da077c0ec88bb115e08d445a88310d7a2dc404a8117022a046411789e9026212740d081d300c902561a981d9063a2fd460582ef17462c6c547830f190a13bc45d803303da0b541a38af10c8e0f644b588b5084a1af45b88add061a29bc5628845091a11ec15e80790a4e19fc123811f186a07d40de86070c0a27043018871127e233c44c89db089a0824022808f012a11dc45b8bbb04a2239c0328aa9038e074427541bd8c6e15540de8a8883eb302c1778ba3151e0c3c578864707b20c345378ac5108a1234457853d0c0621c449f88cf1132276c1048a5f011d07b61c181d9848e047c61a8b1b06a6321454788af13520c2c17c8add12d601e42328347057a180c1298af110e21bd449f81d9117622bc4d4830b006608ec51588b703a6165c5b28ae30a7e098a0ecc8b5174623140ec8b1b151e0c3c45789a915ba0c3430184f3158a0814563878d1176149c605848f09260bbc01981d3038e165c57184eb0a7a14fc0b285a1138231d40ea89cb15d6023c5dd897683b3018c05e41c58cfe10fa0d9c67f006624dc4fc8a8c811f31d404740c989be03220c5c23508ae2e6c58d8c35181626fc1778871127e111c48487248033127400c8226830719b457d41659176302c03b413f93321e5a05fc033117619b46058b1b065a0ca45d18bf511ce2d7c37b80be805f08a445b8759099a012c369802f027d058e5a38b4b009a19120abc8ad0a4e19f429f84e10b462d2c0268960829322b445d85270b4619f417a894d08d60754474413382c622ca08fc8af023e22dc37083530066119441388ad0dc222cc2a18641098a19fc3eb874106561814334867104a61bd45b2821f117627f4175814903ea157208fc15716e222cc232803306a622b42a18641098a19fc2cb874106561814334825313ce1bd445d8753027a1f5438a88290316237c10d829f02ca060c08f835316e211944598347115a19fc2a1832b04a61bd401988bb0ea60f5426286410c0a279c0a48539181619b409e8ba502ae036458d8add0efa0c340c587410cd21c5441487d511be05940c18a8f0c0611145628845091a31d40d98af10f0a1f043d281331166087c1ed4133977629745af889907e60a9426489a5006622ec3368c0b174a2c6c5b88add0efa0c345478603088a2b141a38af10f0a24fc46788991776239c5548c1507fe2b54392868d0bf204cc552411f96160754455860f00ca212c08f41838066150c0a487c10a4e19fc11d89530922297c20e871709920d3435b81ed0702268c2b684d082cb097c5a9864d0459055e4598033116a22ec09e88ac824b09a413540d5908a08144738727150a035205fc899017d047e53989c8821722ec083c67f0a4e) (ReplayFast.packedGroup 6 0xc2c12288af017622c406b825b0ae61d0406d80a711760d4c23288af065a006c01983a10c0e181412986f5016e004c00a82d5003212cc456853f13f211ac05488b7083608ec2418449129a1b1410d81d5015a1ea458f80f1075208dc5b540db8d1222b206bc23b17722c6c5b88add048e125c1a3823f048a2ac445780bb09422a94547830f066a01f41648851091e124c00d88b100d22a042798ac504ee2bc4438830b08c6080c64283531176302c06b863d105a1ff406d80e513c60e8c4da812081b722ec1238967046223f206bc35309de2dc456e8ba5014e30d400d8b1b08c6080c63a80db0b5e03242fc859081ab2b740d78a66818306040bf80b8817f0044007800d030205fc37c405d82ea05dc5864059814e0d4c2328047115e0cb400d868903a601640ba817705422ac44b38b0d00ba00040fc89170926123c3c388b7148e241c1158a8312e606041cd405991760d4c2328b71003600cc12986f5020e02fc45d80a7068e265434481d306a6119402388af065a2dc461a801b006602a46428787030a0bd452387fb10062a9402c85fa817f02fc07581b90ac902fe45d8527116e106c11d842b0c6611244a6821b00b6249414a40b788ca0d4c1d082530dea18143038047115e22b445d8353014e0cb401985270a7e27e42358001044e03dc05488b7083608ec05686c30892139c26c40ad8036086c0ea83b1163e27bc2c640a983c622ea023c8af003600cc05180a106ae02b445680a301420d5c0528047014602841ab8033018a02a2023c8b7083608ec02382a3140e08e417f82fb06f21262056c58d016e106c45b80c5036e02b205bc8ad014602841ab8033016e035405f80f1076203041d940bf915a028c0508357014a006c019822b015222ec02681db09c602fc11980e50ec224dc52740d5816e028c0508357003622dc06a80d701d603c4089811f042e0ec208fc0eb116e08ec45680a301420d5c05288af065a2dc4425823301522ac412982bd013e19fc23d848f05fe0f5c262895d052e261c02580ab04e2159c3ac40d7814e22dc11d80a301420d5c196801b0c6608ac17f82fb042a07bc41780f70761035645b823b014602841ab8907073618cc07282fb03de212a062c8ad014a119445d81db0cfe2b2402fc8bb0742181c302825313fa017a060c21b00bd02fe4b3805c816f22b40528465093102c64ed8bb70e9102b645d8453006612d42d4817d115e107405688b5003627442a486ef120e08ac182841f0b1e149401989450f0210bc45640a9815222b40be81bf13f20a9a054c0330782114c2d440a78066047c1fd81a70871019623489ba80bb20740f8401b915a006c029c033096a114c15382e50b510086458807f02d1006e08f88af00f2008402e88bb00a60cb400d8ba5013e136443b80651176149c33f80330d120f5c1d086070c0a1af458f89f903aa253204fc353014601340f7837880cb0b4c16a81d30cd6019437c401b868e2a3c1878021023e289415489d504de2bc43238b1b158a0fd400d805d00c62fd46058c3509de32141778845091a28545128c0b12d62a3c4df82ef006622941028a6d1132113402289fb0e4a186c56e8b7080c70b2419489dd04c220ba029cb1b151e0c3c1a38af10c8e2e8c1ec88b5023e006c02e896b186a0d4c6428b7115ba0c343018a6f10e22b1449f8845040a029c1d086070c0a014c18e8a5b0b2e2fd404f4053915e2dc4032805d0042119403c801b06a60e843038605057a094c1e488d700c611ec026849d01820cec05e80270082014c439833105e20acc14b40a7963622bc5b88add151e28543018871127e0c3c1868a6f158a302c33f8c3505de2c041cb8a0b0a7a14fc5fa8a6d091a22644ed8209011e159c4c685e313f21b345528b171776062a04fc53f03e90176010834715e2119403c896b0cfe006c58d8353023e13bc64288af151e26fc177891313522b7450a8c0b013e029405188e5143e2b441eb8597098a06ec031805d0c0a019405b8019008200040f78917097e2e8c1ca8bbb0129027e45d852718162c6c4b5834715e22a3c18788af13522b741868a6f158a28543018ac710e224fc3c68465023e30d41a984ef190a26fc1778033013e02a445d85271226123c249802108ca01e433f801b06a6047c019832d06362d5c4a7844915c60f5c06283a10c0e181415e825313f2257437a8271129a0754162409f916a2e8c04f8205099a029c457883118162c6c54789bf05de00cc1d086070c0a27041298a5b163e159c37a845103aa025438e894c814f2b8c0e989b117ea2894536848d0f16226439280a7089502a645d8527181622bc50a89a915ba244c010834715e211944b5801b16360d4c08f84ef190a2a3c4df82ef0066010404f832d03de00d418d8ab10892094c51586f503a6165c4a68ae30a7a14fc4e081cf0d5e075452f8bbb118a2e9404a409f804222bc01988b51062027c5dd86cd0ee5027e5d188b5181622bc50a89a915ba0d1c578896b0cfe2c6c08f84ef190a2a3c4df82ef012a159c04f88b5115e0bbc4df8a8f190a13bc08f8b1b12d60d1c578802113522b7450a8c0b174602542b38c35061e0c345378ac50c0621c449f88bb0152107423280790066074c05883a10c0e18144e0806314b60a041ae40b1916a22bc17789bf151e3214277811f163625ac1a38af10042)) (q (ReplayFast.packedGroup 6 0x8541de805b07420e0a034c1450cad00b60168497002a1d6c1968031116e21dc051858b03c20f7401280230856093c09d402d806222dc4568025004610ac12780171162125c459802d0542103410a83230b0e0d9c475402d892e00c445b8025049e008c215821509f200b42a0405d916622c40b9867d07420cb4456855b0a4e13a405285d500ba00d40c34031802e22cc0008bc7117100ae58d8ba3002e240c1ec884500022fd445c88b1002a30d400f80250e8a04bc5dc8b710362297456e879b10e2272c60587b71132276c5dc8ba3116a04bc002845b008a2aa4366873703c9005e1b1840f0056005c12a825706c6125c423849d06f100ae25380e30c7d005e0158017190a005461a801f004a1d140118af100d200ac00b800107ba001445988af01020b4c02488ad0a4e00c409388d109ba0cb40828187006a0a82040c8af002e103c1b183dd002a125c45981e10dea22b415a80050cfe02a40408b65043602a419688b5110227041de805a81030c5405282c3019623aa034cc75115e1b2c1e68a8f181600045fa812f17722c6c5d1830f0c8e0f643ca848d13961edc5b88add061a0f7400f88d1154229bc56281b11132276c22d80451552239c49f860310e100c65b880171816007c012874500022fd456e8a8f061e0c3458d802b07ba24dc456860304ee12342798ac515e221c445985270fb60b4c02481df00460f1c6428015186a001424b8aa1127e0e2444c89db0bfa1edc034832d020a0a841178693006a012c01840699816007c012874516362dc456e8a8f061e0c344578a150c0613cc562800117ea2bc44388aa1127e0e2444c89db116619fc29387db177232141ee812f004622d45d188810d9a239c4e08aa90506011456b820f0e6a1cb429d82b10f221c9448c8aa5142500c637f8b17030d00ae1ee88b3000e22ba00bc3dd0c7622da00ac8b3115e0f7400a81590a59005600a857f092e22cc4588363115a1f542ad855f116e012c1278215015e0c8c17e80ff00b60e841c1401587ba004420688b6802322bc3e9810c800715fc05a4001915e002400088b508d200cc4598353115a19fc4408011159200240198469000222d445988ad11020d4c00a801111a201f45b8802b1166002400088b500060d4c00a83470c962c6c5d18af1144a2d5432383d9006623445508017094229bc5628845154a22c450a83cf040a05945b88add181632140538c3500362ac401888b30012029c00d82c9065221dc20d8287049607cc218808c80632ee4473808113b617f41e3805115ae01143ee82b10e4a284a015c25315c6042c0e986550325005e4598009000222d436680ba802b0d4c58d8001174622cc004834715e228945aa864707b222d400e801f114222fc418803311a21b343258c85014e30d400a804110da2a3c39882a9134a27541378ac5108a12e426b8b71154a1c3450a8add00ae18641c9845d177208145de813f176e1d2439981eb0895005600088b5116622b444080090cfe01f423480330652005405288bb00222a3447881d30421005603e832911662d5c00088b5115a22040048469006600445714003800622cc4568353014608bc03e8469001200cc1948b5715c6004645983a11382094c37a80a880072c6c0008ba300062bc45128b550c8e0f6400a8c750022003c00488b50d9a192c64288b3014e30d401982c9008200ac01888af151e1e4c5b888d110620aa425d845115ba2a8443689d509e621c4552870d158a1cec49f8a15177229744738a13133204fc02f89cb056202c404740158012000445a882b045e1b345d088ad001b22cc2b38a4e80070b240b98408800322cc00480a705920004006800f0022000c35c40018002000e00488b300d2005401940019166000c00b88b11086051c00085ab117501a645980090006005c458816b115d000e03e84691166002400d803305920ca411f8245028e124c247830b000608fc1228147001200cc00a88b28007080c428835300060e7408080c71315017e51288ad0e4a0a143b640098012056445888ad09d215fc3824009915a0b2424b823d065222cc234807d06ca0adc37a8a03081622ec1d081770cfe126c2938949150e1dd405282c3001208b44be86ad0755005e164805f02b2125c1b1823d08ce230c00b83e280bf017c05380330592011c00a8890802f07e445b836f002e004424b849d04820784456821b0dea2d9202fc0a7003600cc03e846905920cb41018353008e2144448831b0206124c2478003073a0404063887f0072030a00ac497117624dc2318713093622bc2df8a4706da017a001c003092e22bc3fd87e9148e0f4423188bb0936017a001c3d1002a302c45d8b1b115e2dc456e8a8f061e0c34249848f092e006c19a807d05922144034834702d62a9454084f3158a2bc44388ac7116231d41e883f1014e30d4231864b09ae0974642841d093613bc48380470636040c53b85f9127e1a343c6872515ce000c5578bb90e2e1c844568b6516ea2ccc44f8124802b2e9400a88bb05920cd46058497115e2dc41a3816b154a22c463a8493091e006c03e885100d22bc456e8a8f07e2029c58d846309de241c02385af0636040c53b8c85061e0c3454084f3158a21c449f8205158e211461a80031662187202fc8bb115a19fc4fc878700be0e2a034c69500d222c200ac497048e) (ReplayFast.packedGroup 6 0x54578814f158a2eec09988b30bf206bc4858899006230d44ed85fd0d1a125c1b181e1009a093c0f4840d190a0cb41f682cd0e96055c47d82a1115a00d429e894f0182285402f81e7008a2b5c3f0820f0e6a1cb456a80c7076a0e6c10d82ab0246226a018c57f026500461b1849703c2013412788b311760044421803101fa24ac1458b23062e0ccc2ce8179115d00c633e854f09d222b2005c8ad16e200c402d82f7186a0ccc00188b3092e22ec01e83a1009e22d40248b1b00562a8c56e800b17460f6430381e905ea149c642802517ea00b43368c0b15e200544578a8f0d2a0c3c566814f10e22b14422848d14b60fac054869d17761bec52e8a150ac22d7c51185f9156a11b444c872501aa276c02285fd15ae1f841dd87350e5a28941a0405b800600c44598497117600f41d0804f00562a8c02681e90a4e32141278025005a302c5788015111627b43d387a30f421e944a6846d115e2a3c480830f04262b34336871717762fd458d8add0bc229bc5628ba314ba21c449f87b111322a3c457800b07b2211424685e7002a2ad445a88b3027a20f44208c351466276c5128a15052617f4592857918ea0354397872d141213bc37187350a020eea027c04d065a229c09c403d916622ec4ca80fd129200c402681e905ea149c001824f081a125c1b1802d005619f4027832d116a00f445988bb116a0bd436a8786807b012445d802d0cda302c58d80031166008c5dd802517ea2b74578802b144a2a444388aa3002a2d540a78ac5065a2e8c52e8b5f1132178406f848d006207a41338c3513b617f41988333092e01341278325132a03f429386d112920bd420683630cfa017401e8ba3116a2c6c094885d029a11b4103893f08ca13bc0b388e700aa020201ec4890a5215bc10d8513007a05b402d892b04560424213843500f2152c23a405d916a22ec4a4852711be1b1414184ed0d3a1252027c88b13da12244a68495028a21f409b84db039e1ac42848487086a04e40b04049906222ba018c8bb11660bd42938003049e125c016802b0cfa25844a68031092e0e8424f40318b4611ac474828304ce08840e681cf09b6051443e8137014a121c5cc86d2804b00b4001824f117622cc33e8497059222b429389610b46009426d80310592125c37a825880630bd4235828307420da2016c49711720b2401686f504b100b600188b9115a22ec45982f5092e093c29382c912c2009426d85a3065211a403e82e106d20e844a485350d8a1d8c031402b8006093c45d8497116600ac31d8002805722e416488ad0a4e258401285c500562e741b4402b892e0d8c5354025916619f42d280691415000e5b88add151e0c3c18688af116e000c0ac8c3506c622ec00088b90cda2fd45dc8c0b15e2005424b8b1b116622b4512855b00461f6c29f853d0552285437a826f10e209dc0f08ac5122212340f4890b147e226455a89db079617f402789371135008e45d88ad0ab60bd405489f8800722ec45b80011172000c082849700c2090c1968017004615fc18a81e9147e0172011c003020a0e84459867d072d005e052855a8007000c45d88b7000222e45e388b2800713bc63a8b71117622dc00088b90cda2fd46058bb9116a192c58d8add1546002c5d183d90f2a12346428af1002a2a3c187814f158a06c444c83f30f6e005c45d80011172000c45a4017986a276c22d8045155201cc473401591762c6c00a8b7115ba005c2f0802d115e2a3c1878acd09e62b1423288b7003e008c1e68c75190a0c643658af100550056232877b002a00b445783dd0062005c45888b3115a1a0c0248bf515462a3c1878acd12062c6c34a89d5144a2c945218ac507ea302c1ac801f00460f3463a8c35004a1d140978af1122a2b6450a85f70c9e1e34573848d1642272c44c89db010201144fd8ba307d207fc256408198ea2684642845a80d3029447281628093093c24b82c91416191405283428063012402580308093005c45884e9115900c600b8aa3115e2a3c1878acd12062c6c458869513aa28945928a43158a0fd457e8bbb005a0d6424b8015049e007c01183cd18ea30d40128745025e2dc42068add07ba2d8426f8165139632143db803117ea0b2411e836503e6265a018cbbb1816242c10c8bbb025e008c012801f08b6011455488e709a22e8a016c02d116a020416488b90d4e00c400b88b1000a22cc456868300d220ac0248015092e00c445b8c0b003e00943a2812f01020b245fa8bbb005a2e8c58d8017144a2a4455182af16e22b742798ac514ba2c8444c802312060f64500848d186a276c2fe88b5078e04ac40588cd142a2b944738c8500aa1edc56b8347041e2bc439a872d0eda0d02024c0af005a22d441588b3002e01a422488ad01020b2445c86a705a600c445b824f0046009400f8497081a08540ee829901fe0eb407e8049015a195a057c22d08920b2445c82d3116a22dc1278023004a007c24b840d03ba02bc0258189102a01241b086fa815b052c16f406980d22dc2046c27d115d01a61a38031116e0d8c00b840d005a22d4040882b042a0b2445c86a7077a22c4456852711661a0c16488b903d2007c00283b5075a1bd421a842701fa052446f86c5010a01a432a822d067206640e486491002174c43c89aa80d322c4456868300d1020624b8031116e22cc4568363081a)))) (q (q (ReplayFast.packedGroup 6 0x2a3c2fc80d4803b22bc58d8ba3008612941ec84a111622dc456e8aa50006045450a8b9b09e62b1442288b50db622cc08c81170016106c01988bb0cda302c353882b190a029c61a801b098e01641d088ad144a225c5dd8a5d005e097c4598119000622d436d88bb022e045444b8bbb0036002c41580330d4e010c458841b115a016c4fc8527144a01641d084cd10da131c3e58aa5142a2e6c5b880d30b2e1d04032801d089201241a285e5124622340eb404996362e8c25283d909422dc456e84f3158a21146058003006622ec3368bf5091a22cc12f8c850016029c61a81af0ae2112c1a3804515e2035200ec04311622dc402c83a1000622cc08c8117115a27e42cb8065116a20ac36d81150eb225043a08033099a21b4069881b0036097c02588bb112e2eec00586a70836016c2938a25098e1f2c5528a1517360074112854d0d6a28cc51c8849110a0d142108049069224bc32983470109007600188b5105622cc36d89550036007412f8117022a046445687590096002c01986a7008622c420d805b13f213344368aa5173601742fc8a8e80bb0124272892f04362dec0bd402f8b5e00bc03b821b042a228430a83450b22239c4cc889912aa112c0228aa917ea14e4234877116e6094a02dc8b5099a045408b86db02320a34451815b042a00ba024cb1b174612941ec84a116e22b742798ac5108a302c0018033117619b45fa848d035e23dc473804880b3046408b87871159012658d8043094222c45b88add09e62b145d18a5d000600cc45d866d181622cc642800b014e30d400d8bf516be2264225804500e22aa2021c8b51166010c08b8115023222bc1f588ac8087000c45988b50ace01b402188b30a7a22b2021c89b115d00f6091811d0b6d00c645689f90ab500b64598003014e30d4277844c80570fe45b88adc8047008c45940259166007c03640238bc6007c262400b915e002c45b8003002222ea00fc53f0a7a226a00acaf115ba284c02f400b9166000c2778353190a2dc42328c75068e2bc456e88b700662c6c5128b55061a002c00a801e8017094c37a8023154a2e6c0058a15079d007e5dc88b7116a192c58d834715e228945aa864717460f643ca800316e22b7418688ad190a31d40008bf51166029c61a80331176302c33687db091a22bc4e588d1011e276c44c81b1158a29bc53d808a802b22cc1a988b7000600cc06288ad16e222cc45d88b7000600cc3368c0b02ea05dc1a98b53065a2894232800117ea029c61a801b163600541a98b531166000c19683a108ca22dc249848f15c6074c541839b017e22bc02c816b116100565868035142a02fc4a78761003e033c4508553154a31d456e877d061a2a3c30184f3158a2b1c572878d091a272c642834709de1db40288ae70dc629b410c4011806624dc45681111165002e0018033117619b460588b700022fd45b88add1166029c61a8b1b04ee13cc2468ac513960e242084003868e000a004cbc71165000e00188b1004a22cc00488b7000e22ba004c025000622c445988bb0cda00045fa8b7118162c6c252800b17460f6456e8af112862b14422848d190a1a0445a864b0d9a0d8c00488fb005630d45528015092e18ec2778bb9036222bc547889911a220c44ed85fd0f6e00b44738aa9008a2b5c107845b0e6a31d439686a70562004455b8ab910c61a5c0ad85ef0e9a17cc11a86ad0e62146440286c6802317e456e88ad0d1a1f6c2938725002211b2016cb1b00ad002600188b1004a00ac61a8b1b094a002c5d183d9116a2dc456e8aa515e200245fa802d116e2ee43258943190a1e5456288bb0362302c33685051132276c2fe84ef0f6e00c400188b116e2005401688b7092e2c6c552800b004a00ac61a800917ea2ee464288b3117619b46058add15e2250c56281b11132276c2528ba307b222d432587950a0a17f44578a8f07060134423849d0086216c212847b01da01bc1b182d50fda295c2028b19124208bc27787b708ca0e4449b85651382285453180570216239c5138aa90eda0d04022834b15ae083a018cc7508b60114554805711cd00b600188b10c760092015c8b302b214b445740099166002445b8007115d00965b88497116622e419482c908d201f4456867f0056028c11e857f06560092015c8b9059200ac0fd8ab0805722e400488b7049e2dc403e846905920ca424b839f058215fc05080258b2e019a005c0031162009400188b1181622ec5b88add09422a945788015092e2c6c336800b116e0414000815900c223ec5fa8c85186a0d8c4568a25115e2a3c2938b5511522c9450a814f04ee21c41568591158a123402f83890fc622644ed85fd008a2b5c3f0820f0e6a1cb4008846d156a2e22012c8b905a20b2400488b70f9e2ac404c4011917628fc4be81e902bd002e4598007115d000e24b88bb0016000c1d086bc800700c461a88bb000600ac016800b0dea2dc40088bbb092e2a8c56e85e1190a00945fa866d18162bc400a8b1b115e2a3c34a830f0bf22a040a7868d035e037c562890b091a22644ed85fd007a2e8c06a804515ae1f8410787350e5a2a3c56e8af1163622b45128a1500be0f8454988ff025a0122027c8b30ce2198a024cab50af100f645d802d0cda00945fa8c0b163600ac5518b7115ba1784001800b0dea0044547830f115e1a5454080df091a) (q (ReplayFast.packedGroup 6 0x112445d803303a6165c571859f034214fc302814514be27042358489101d0016032818f0c4a08ac077809d000a07f40598b5b038100565b8800908d22c7419c80d0802722cc00180a70016003400488ad059e00442b98ae30002003c113823104762b6c22488bb00fa0b2419680330c0a1d0429f89f914be11ac0e785150f520b9a007c0110012003445988ad006a003c1d088af0ae62b8a007c353001a00244598003014e002c11d801115b6112445d8469059222b401981950dea149c4a688af001a00d41178011001222cc00188ad0ae62b8c30389c1039e297a000c00b001a00244598003014e08ec0088adb089222ec5b8800108d20b24456801b006605d41b581950dea149c4a6821b002a002423482c906d605d40ca86f5000600cc00688b3014e002c11d801115b6112445d88ad001e004c21b8527129a22bc119832d0036168c0a48a4f023a073c174881914f20ff447140159162106c07b83ad012610ac57c804a80230024006800b059e22cc45680a50146212c55888af0cfe278c1eb4009802200240528b711166000c005800d115a08ec1968465002a244c249848f143e011c0f788b1115e212c2cb80e513221594055815504e2159c0114015801a027c00540118012028c050835f08ca002c006823b1166000c00d804716a622c445d8017009a027c0f782ff10962ac4072819507361d841d383a510e90026457800917ea31d400180330016003445980a7117619b46058a2516aa2dc456e830d054a30d458d8a15190a0d1c5788a8f055200442798ac7003a05ac562878d154a123400a89cb15ce023c590805080232eec5b8834715e231d40018033117619b460588b3014e28945aa8add061a22b461a8b1b055213cc06f8871158a123448889cb121600ea004cbf50012009400f88af16362dc456e88b30006029c5128b55061a13cc5628c85006622ec3368c0b115a30d400885671776037c50a8023091a2a940158003115a159c0118aa5142a2c6c1e7834715e100ae4858043089601140f3834700290096005800d04760cb44598003014e244c18d8449003e000c019800b001a22cc05388bb0cda302c5d280d916362dc456e8a2516aa0c342798ac5108a123464282a5186a00ac50a8b1b16e22b745128b55061a13cc5628025115d00ae5e38bbb14ba2c84021844b008a2aa4473808c804b000c01988bb0cda302c0068ba501b221142468c851166029c00582a5186a2c6c0088bbb14ba2c84021844b008a2aa4473802b1166000c45d800b115a149c00d80330b46009408e8a5f039e253437a89ef0fb100ae55283cf068e2bc200fca2511510026005800d047622cc00180a717ea28945aa8b7115ba0c34152832d00662c6c192874b003e000c45988bb115a28945aa8b7115ba0c3458d805509e62b140048a151166000c4578a8f16e22b7458d8055144a006c572880b145a06bc0178b24801300ac5dd8009115e220402b863c8013000c00480328057000c4598c85014e002c0068033117619b46058bf5144a2d545b88add061a00ac1528c3516360b6c3c6848d088e00bc5b88347163600f200fcba500b2000c01988b3014e22ec49b8ba501b219b46058a2516aa2dc456e830d115a30d458d834715e2321402a84f310e222bc5478ac5108a28542468911119e010c016804513f60054552801f0ab501665dd805509e62b1452e8b2100860d1c5788871190a000c01988bb0cda302c005800d054a2e9406c8795091a22cc0538c350476006c58d802d008a2aa4473893f160a2c1c47f8601036a2dac4f2827280af22cc00180a700160034196823b062e0a2c01988bb126e0c0445689ed00360db43f585a1142206cc4fc86070a4a19fc11080cd0dea033c48d4055944a0aa4547403d942a0052017c00311660d1c1a9800d00160cb4019823b11760c0445689ed154a2a8c457802f1166106c45685270b46172c2e2803d08fa178c00f86f5166603345768b51113d00be4758567003d00365b888ad001a000c459834700aa2b74547830f061a285401988bb0cda302c58d8445158a00bc06f8af110e22eec2778c75190a2e8c0538c35144a2444064812f025a2ec455a809480ab28941548a8e80a3010c4ed403b8076010e0c188ba805f22ec1a38af1005d00ee4ed808e805f2c6c5d18a8f061e191c1ec800311660034019860313aa111456288450cda00045fa8c75190a029c61a8c0b091a272c04789db1132233c00ec8af00062c6c459816b16e22a9456e8056801b000c01988bb001a2eec49b88b3116a20ac3668ba1005e002c00188b3116a00cc45d800d177624dc00e882b0d9a2e84114846b0e321c7c387851505121ddc29088ac805f22b44fc81da801b00bc0e988b3001a181401d8662801b000c45a801d001a22b2017c04311622dc445988af005e002c20d805104661fac30285830af603f41aa807d08d20ca40058049109600fc0258065012e10c421d83ae80a3000c45a801d001a22b2025c00b1166000c00d822b042a0ef41d64049801622cc00180a7028e003c4cb402f97462c6c02184a116e22b740018033116a22ec5cd84f3158a297420c800b11662a943368c0b190a029c61a801b17ea1234277834715e221c45af889913b617f40288ad7008a00bc5d188b5156e2ae4451815b0bda22bc00280550be20792017cba3115e) (ReplayFast.packedGroup 5 0x11e40e9837b02ba16ea01ec07d0136130a002c017001e2dc402980dd115e22cc003816f117211bc037807d065222b4127805d00b6003c029824f115e22cc00388b916e205bc01d80dd109611644ec80410596249c00f800500ca22d441b846f00fa22b420a877b01f615d401e83a100ad00f600788b3007a1a241bb858480b7005c0078b7100a6037445788b3000e05bc425824f11720ca418b803b08de01bc03e80fb06a20c9c1f2838f06fe0e444b2805b0a8d01760a082e3090608041ba8387072a17a4345804f0b0a09fc0e38689021e0e8420085a702a1016e02781c7021d015e19c80708077005c1ef8b6d039500b6007800511662dc445c807d065200b4344847303a616140a187b5085a024422c803b045603d403a89ae80ab22cc456853d00b5014e45980531159002e00583e680a30174028404f940a003a023c48b017a00fc07586be803330d400bc05f1165003e457800f1159005656b8046801f01e403b8061116a01f4459801d0a7a14fc052805f0652014c33f800d009200642378073001e2d2407c804f106219a400f801500aa00fc447890d100e0b841118449040e01ac074822b00ae22dc366801710f501e6459801d00ee0ca403e853d0a7e00340248073001e007c00a87e480c322cc0068061117501de45c88bb001201ce459805d003901c62ba82b90b6901b64258acf074229c2034c8b904020ef44b280e107610196003833680bf15fc02f4063976a2b9c536850a8003000422940538002014a010c0010041018600081c480bf00041e2405d800201fa02dc001054d016600083b880af00040414055800206a2028c00102d1013600089d6809700044a840498002114a023c0010535011600084328087000433a403d800210a201dc00101cd00be00082ec805b0004209402b800209e2012c0010235008e0008312803f000450e401d80020a9a00dc00104f500660008274802f00041324015800216a2009c0010499004600081ac801f00044ad400d800212d2005c0010355002600089d0800b00040d24003834600064598003014e002c006823b115a002416780490926123c0088adb067e00041a9800503a6071c571887f0742298415e89e4800b22cc00180a7001600340048b7100020b3c02483530476004456d833f092601f4196801b12de00fc3128ab116060af40cb809d13c900064578009001a002c1678b710002003c00c84b3156222cc00180a70476004456d844900fa11a416488ad065a006c4168013007200541a380870cfe02240e180051166000c053800b001a22b433f8013008220b400482cf0002003c00c84b3044e08c411d801115b6))) (q (q (ReplayFast.packedGroup 4 0x340248021006622e4009824300720094119800312f600bc00d4025916622b42938025116600cc006840f0059009645885a30085004e00288b3115a22bc45a888100262dc40078005115e01140118aa5106e22b45128a8f004a160c2dc8a150c32054c56c40138026012a011c0051166008c0184021916622b401086831162003c05180a1006605bc1ad402196e224a445c807d02de01b200dc8b3001e2dc445c807d065a2b3c344857303a600d40a1845900cd004656e8b70800f00045dc4005916e00064598005000222ec456803300120082002c8ad001e1dec00288b9065201f423788b3000222c434188bb115e00ac039801f00220b8400d81d30cce011a002c8bb000222cc45888ad00120142000c00f00a6037445788b3000e22e40028459045e007c01d83a100aa0004026403b801e2dc402988af1166001c0b788b9000a0b2c0e5824f01ba212c22c89d90082249c03288b508de01f4418877b0aea015a002c017001e014c1a888af1166001c45c80dd02de212c1278891065201f4171800508de22b401d83d3149600f41d081710d12249c0e98a5300d601ea01ec017001e014c45788b3000e22e45b880dd02de212c127889107a6019445a883106a20ca4241833f0282001409a846f00de01f401e80ef070a17a4345806704fe) (ReplayFast.packedGroup 3 0x445980191172302c006802100fa0ca45fb867f169200fc02780eb01ca1d144e3801705621cb464287350029005e01088b900fa25bc5a7401388de22e2001c8bb0026001445687db11660034456867f169200140078b71006622bc01088b900fa0ca405c8003006a00a401388b5008a008c255819f033611bc0c9401396e2003c45c8a8f08de0ca40198a2506a2004c4588aa501f6103c03480171142285430c4017801e2dc4075819d01e5004e0028b71116600cc1a888ad117222bc237800d004201f41948553031a1d0c447803f017a013c350856301de03ac1fe85b914fa227a001c8b3002e0104456867f115e)) (q (ReplayFast.packedGroup 2 0xd4407d840f003e01a435f82e280032dc44598005001a22e403e800108de22bc003867d031a013c07288ad002e11c400580591169000600880031176004c5cd81af0001001e5478aa50bf100060088001000e00640028bf70fc6302c60a8aaf151e0c3c18684f304ee2b144858063006e276c2fe88ad16e2) (ReplayFast.packedGroup 1 0x45d88ad0002002403940019636000445788ad1166003c45f88a300661a5445888b9001a0124010807d065219fc00e800b0a7e1a240e980bd009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000000000080040010000000000000a0084000000420100060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000000000080040010000000000000a0084000000420100060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000000000080040010000000000000a0084000000420100060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 44, 53, 58, 86, 91, 101, 103, 156, 170, 183, 230, 235, 250] 0x4000840000000000080040010000000000000a0084000000420100060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
