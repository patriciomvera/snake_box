import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x144858))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe05b924c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be35c4f897)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x110e1a432)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4e89b) (leaf 0x150870))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfadee25c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc4d82302)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12ce52278)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeb5cf252)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb4561234)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1388c0)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4b81f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105e04406)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x123896)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x13a66d280)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da394668ad)) (.fork (leaf 0x14224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x109145) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13683c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1005f93f0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x121812)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13466127c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12c828)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbd5732e4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x125643274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x20238440861)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1338b6)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdb5af24a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1428d4)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe2dbe37a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2dc578a7)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x113e2026a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14620c11803)) (.fork (leaf 0x1b62744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12f82e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc8589310)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xeedd63aa)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb8569236)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12163b272)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b81f) (leaf 0x63e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10960b414)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x124898)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141852)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe7dc8250)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728e3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1035ff260)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x122894)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13766727e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x5b036)) (.fork (leaf 0x1b22644a889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc157b2f4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128e4a276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17a2b44e88d)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdd5b3364)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x1438d6)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12781e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f636c5d89b)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae15429813) (leaf 0xfbdf03de)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc6d8623e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13d8ca)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xed5d3254)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb6565234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11f637270)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be2844f81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x132834)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd5da4246)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x102a03) (leaf 0x13b66f280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a228448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c668cb)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11762744c)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1025fd260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xce595242)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13f8ce)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x4e01c)) (.fork (leaf 0x1722644b889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbf57723a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x126e46274)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023c440871)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10d613266)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdc5b1360)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x15623445883) (leaf 0x14267d284)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 8 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17a2ec568ab)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x114e2226a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xff5f725e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xca58d240)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x13365f27c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x12363f272)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xde1ac2784b)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10a60d418)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd95ab248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13ee76282)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe95cb252)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb255d2b8)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11b62f26e)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x131832)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd1d9c336)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x13866927e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x72064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f86e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf8dea25a)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f23c)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13c848)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d44e895)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10fe18268)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdf5b724c)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x145e84286)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe0dba24c)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x14227c4e89b)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11161b434)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11f88e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12de54278)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a8a4)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb5563234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11e635270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4781f) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x106e06262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd4da2246)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13ae6e280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224446889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x116e2626c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1308b0)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xcd593242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x134e6227c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d80a)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x125e44274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xea1cc32863)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ce12266)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdbdb035e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x141e7c284)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11462126a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfedf625e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x120890)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x13e84c)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb956b236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12263d272)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbe15c27847)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x109e0c416)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd85a9248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13de74282)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb214424809) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb155b2b4)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x103e00260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd159b244)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x137e6827e)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x6704e)) (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf7de825a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x11e88c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x129e4c276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3345688d)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12689c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e2444788b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da394568a5)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1358ba)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc758730c)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12fe5827a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee5d5254)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x139842)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x108e0a264)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd65a5348)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13be70280)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x114a27)) (.fork (leaf 0x340580a012223846010) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe75c7250)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2844e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x102dfe260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xcf597242)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a175) (leaf 0x136e6627e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x5602c)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf5de4258)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13b8c6)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023f44087d)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdcdb2362)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x142e7e284)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe45c1380)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11562326a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d81b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xffdf825e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xcb58f240)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x133e6027c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbc5712e0)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13a8c4)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xee1cc2b853)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12581a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f6774ec)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea5cd252)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11c63126e)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xda19416825)) (.fork (leaf 0x14227c4d897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x105603262)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x140850)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x7506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12e82c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc3d802fe)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12be50278)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3545a895)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x110619430)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xdfdb824c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x146685286)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c5b897)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11f80e)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d653278)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14a864))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12a824)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb4d62234)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11de34270)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be2844f88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x106605262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd45a1246)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13a66d4d8)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0x16224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668c5)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1368bc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x130830)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x121892)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1346614c0)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x85)) (.fork (leaf 0x16e27c4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12c8a8)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbdd742e6)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x125643484)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xda1ac32863)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10c611266)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdbdb024a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c578a7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x113e2043e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x120810)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb8d6a236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x121e3c272)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xba15426845)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x109e0c264)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd7da8248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1418d2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1378be)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd0d9a244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1376674cc)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x5d03a)) (.fork (leaf 0x1722844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf75e725a)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x11e80c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12964b276)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e88d)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615428)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12681c)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x144e82286)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12789e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17a2d4568a5)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13583a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc758723e)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12f65727a)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2744a815) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeddd4254)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb6d66234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11fe38270)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2bb))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1328b4)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xd5da4346)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe6dc638a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2844e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1025fd3f8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xced96242)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13666527e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x4f01e)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf55e3258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13b846)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023e440879)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdcdb224a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114e22442)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xff5f73ec)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcad8e240)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbbd702de)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x13a844)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb215c2a853)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd9dac248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13f677282)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 22 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe9dcc252)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb2d5e2ba)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11be3026e)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1318b2)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd259d338)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1386694d0)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x73066)) (.fork (leaf 0x13e2744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc357f2fc)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13c8c8)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3544e895)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x110619268)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x145e84506)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe0dba372)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be36c4f89b)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x111e1c268)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfbdf025c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc658523e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13d84a)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xecdd2254)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb5d64234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ee36270)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f81f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x107607262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd55a3246)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e23bc738af)) (.fork (leaf 0x16228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe65c5388)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11762726c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x101dfc260)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xcdd94242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x134e624c2)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x87)) (.fork (leaf 0x1422644b889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf45e1258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x126645274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xde1ac33863)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12422)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 8 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe3dc024e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1622bc568ab)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114621440)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d88b) (leaf 0x153876))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfedf63ea)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc9d8c240)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x132e5e27c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb9d6c236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x122e3e272)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde19c27847)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10a60d264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd8daa248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13e675282)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13a2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1298a2)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb1d5c2b6)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e003fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd1d9c244)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x137e684ce)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x6a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf85e925a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12a64d276)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2bc4f88f)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1348b8)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdedb624c)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x145683504)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe2dbe24e)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3945a8a5)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11361f26a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x152874))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc7d8830e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee5d53a8)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb7d68236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1398c2)) (leaf 0x1ee35c69857)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2bf))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10960b264)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x124818)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13be704de)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x12e25449883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe75c738c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b8d3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x102dfe3fa)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x5a034)) (.fork (leaf 0x1722644a889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12d82a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x128649276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023fc4087f)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdd5b324a)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x142e7e4fa)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x115623444)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x154878))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xffdf83ee)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcbd9031e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbcd722e2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x124e42274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b23542c855)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x133836)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12589a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x15226444809) (leaf 0x142854)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeadce252)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11a804)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x138840)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4b88f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x105e04262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x123816)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1408d0)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x79072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4581300)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12c651278)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc4f897)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdfdb836e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x146685508)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9e5de8283177d002e0a3814900da01e403f8a5100fa02a4051800b004e01dc02c8a31143e28cc4ee80890052277c4ee8a21143e26bc4d880d5094a21a2014c9b7139600a44ef8a21138212f2014c9d9138e275c4f68a010052285a051c0a313ce02b403589fc815302b403580a9140228640058a32829301cc53d4147951a29f205fc07314f101fe05f8147014e286403f80a91405051e51780a7142628245168a211176287a053c07f13fe27f4044808380e2278a03fc071014627a2038c0a7028e052403f8083028a01c20a4c08d1369051e09c89c4828b26142098982800f2cfc0038b4082872de40028b7a823b2e1c08e8b888203309c0808c288283050443c8c73104631c20a0cc7101e231ca098c87f192204c464740ab9962019c65940099972002465d40a9814627b4055813900ee2722051c0a90282023405141418272271a046c9af10de26c4046808110d104ee0dc8870827326fc04289c0826f180c437413590f21f9449287e6826717ec4374131874a04ac43c412f873e21fa096c56f10d904ae420886e8253138c0274127896e21a2091c0b9017a0122090c35506a6012208fc7110e2e013a08ec87d049e21d207ac7e110f103ce62e880f18bd03c61bd887c81df173c2e6888a807f1b6c025403d992e0f0464c403990da00f401c8869007e000c028887f01e603d407880ef10dd046e5548abe823321cc2a8865c822f0d1c43e411583b221ca089c5150a1d044643e88e306e1018e64080631905043e60082e518050436143839e81df1ec422180ee81e703cc43e410997b62fb2030cc3100c230ca082cc9b0209041e30e887080cb0194652410580ca328a081c809100e222a080c33310e903be21e80ee81fb087407e40ff8c46187207ec6bb10f103c643487b101ea03c207dc5db0a1d03e642680f880cb327c0328ca081f314cc30940f181e221a207bc873033603aa07ac67110dd03ce410834110f103c62588905095d03be43680ed0a261464025804f0db61a9438040ed90da15b448b856a81d321a433580e881d7075c43940e990d21ec424684b081030204226887681cf0b8c16f804c81cb12d443440e38f7e1f0c44540e1908a1b0440887fc81bf16c448985aa81bb3304668409b81362d6206dc09b16ad036604d8b5481af026c5a9406d80da29b2069c06d14d503460368a68819f01b453340cd80da299203cc07914bd032e03c8a5c819301e452d40c780f22962061c07914ad01f603e8a40817f01f451f40bb80fa28f205ac07d147502ce03e8a38815b002c51840ab80b22762054c05913ad029e02c89d4814b01644e940a3804e26da03fc07f134d028603f89a48107020c4cc40878106265a038c989010e01c44bd409f810e25da04ecb6b16da08a443a409b969a00045a7409994861484522408d935e26c4045c44b10dd0216231809b10e101f651a8057146d01e65298a550a6d01ce5378a7100df1554436406d94c2016c531406b9442287c4f988b913e900a650480fc8017002c50d8a0900d2002c03b8059143600a44e489d913d6002c02c8027143600a450e8a01140627cc4fa89e713ae022c4e3406993ba22dc4ef4029941226fc45589c080170234014805913b601dc4e68085137a01fc4d6806d00d601bc039807900d2002c6678ccd1279002e005894a80d301a44ac407980f2258a039c07312e101be037898080d701ac4c8406d80fa267a014c05900ee009c03f808313de27c44ef89d91392272c4e089b9134e266404c807100da25e44bd897512d200a44b3409993122614265408d80b201dc0138a05140e27cc4fa808913d627644e5808b936e26bc45289b0811327d44f989dd1166277a043c08712ca01444b3408780da25a202cc9cf00b2274203bc027010a26ea013c087011201dc038806d131626344c2897912f625d44b4802712cd0226041899a810f01fc4d44085810a020c03e899c810b01fc4d540839326000c4ca407f934201544d1407d80d601dc4c7406b80de01ac4bf406f80e601bc4b7407380f201cc4b0407980f201f46668ccb127501f6005894880f301a44ab407780d601c44be406b80de01ac4b6406f80e601bc4af407380e601dc6658cc9127101de005894680e701a44aa407180d601b44b5406b80de01ac4ae406f80de01c46648cc7126d01c6005894480df01a44a9406d80d6256c036806f198a330c499406f80162502036c069129d01ae035806d198e331449a406d8016250a035c95100d321944a6400b90c224fa004c00911de002a033c00911da002a032c00911d6002a031c00911d2002a030c00911c2002a003c00911a2002a002c0051136001a02dc0051132001a02cc005112e001a001c005112a001a000c0011126000a02bc0011122000a02ac001111e000a028c001111a000a027c86710c6221a026c86510c22212025c86310ce220a024c86110ca2202023c6d1000d01162a5800680831514003403b88de001a01ac427000d00ce211800680631084003402f883a001a016c419000d00ae1f6800280530f9c001402787ca000a012c00707c60012011c00707c20012010c00707be001200fc00707b6001200ec00707b2001200dc00307a6000200cc00307a2000200bc003079e000200ac1470009004e0028023000d0046002801d000d003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x6ba0d6c1db035903260d980c880c306cc60d806082cb076c61f40fd8d7203f443b416382c60594024416d82da05bc02441f181462b2456941ef8c6a18cc027412d90da0634486812c8103020443741ed944213a450f418f90e6059c0fc815081ab03545d88b95173902260c7891d011107ae2ec886e8017026453e81eb0015076e43e80af18750266436809910dd01f603e887c83b307640ed88768367307c60e81b30f7a21a20f5c07f00d1014e0f480ab02a900e60298039006d079e24a845b09b904965108125143d079618482fc83c7125424c804a83bf00bc01a84d4824f21a42718401024e23e40c24127824e21a209bc86f0c46147409b40f1904603c2076c86d1042147c07640f181e221e20ebc27d0099074e43981f903a502362d9804e80e3021409d406b80e201ac04640ab83ae21ba043c0ab0106021a0eecacb15a5076e5ad80fd16b906ce60e81b3183d07665ad86b916b9064e43886230325075e28f886c8083010409b41d597f230220e9c16701d50746018802d09a903de0fd80f68067056c019815c839f315463041cd80c6033c032811d013e041400441cb8c4a013a0e4c4470e6d049e20084e3024d071e20288210e01071643c86b70a3e02da095c843025621da01dc155007604da0ddc879036a06ea083c10710e1070e3328118838321e40b481b5006200d40af41938a56064a0dfc6650aa2197a0dec5590aae012a02cc3fd00b1044e2ab811281ff21c429580fe837721e40ac81690d661474027404782d2011c07a41b98f4a1ebc08141b78fa61f54025419182ce21b4332806f0175041e22a8625020e24540c841b590162034027408b811621a2095c12b075221e20d9c31d0f7221da0ccc8730aa219940ab413197322eb2050cb991765026e050809a82032bec58840fb95f62c5a06ecacf15c9036e5678aea817f02fc55f40d995062a6a06bca8315290346066810115f9033606180dd15cd030e06180db15a1030e05f80d9158102fe03980cd155501ce03980c3152d01ce0598073150901d602a80b900f6066403a40578aba1f5402b852f0a2e03ea038c071017d02360388a0f011a035c51340b380e202cc0688a1080c7018c09841b198b231920d7cc41189906b66208c4a8357306403041a997fe30320d3cbfd1819067e5ed8bee82932eec5e74145813a2e92003cb1d000d050e58f800682832bcc58340d395e22c1a065caf31611002e0058ab6817f283c0594071817e01c44f240bf93c227ea004cca70011027e6538cac80d301a454f400b80d2002c550407f813e2a1a034c141017e034c065806900fe293a0a0c09f151504e604f8a88801332ac0044065993a0192098cc8d02610476645814880c731b403140cf98d6033a030cc2500c1032661180c8813b2da404e40c796ce031a054cb650151026e5b0809a800f2cbc00340b5965a02d2052cb2b0149028659380a082032b8c06ecacd01b72af406ccaa7019b2a4c061c073150102ce512808c80e7035c03980cd0186291c51180b280e701cc53940d7941a03464f089f6810f25d404340ab92e6021a004c0d1001202ac65b4009801232fa068c0dd01a202ac65a40d1801232f2031c06318fe050463b406380c6321a067c0cf18fa050463a40cf80c63212030c061020230ba030c061187103260648101185903260308c36813b0324067809d16ed033e0a18b84819304745c940c7818e032404e8b748193050c5c140c7823a2e42054c0a9018e02745b940c782862e02054c11d171d026e04d80a9013a2dc2054c14316fd026e08e8b8c800f026c00380a91679001e0038b4a816b036c05a80a9167502d60038b48814b036405280a9167102960038b468143035c05080a9166d02860038b44813f027c06880691496032204fc07314ed023604680cf018e02d4524408d80e629d2043c0a5027202340508087013e0512057c3450fae21e203ecc7900fa31ea048c055015e024403a4197868221fa089c057022506564398115118a07720c9c61b10e1064630c8870831f1854438418d8aea21b20c5c2c310ed000600086a283131f8c43c4187896221a20c2c4b310d10606160887682ff0b1443b417d858e21da0bdc2c910ed05e602d854c82ef015403a403780a200da002c005046d05d61b8887c82e7015c2874171837a21c20b5c7e510f105a63f3887882c315c4436415f8ad621b20aec57310d9056e2b6886c82b31fa443c406780ce21720abc65b10e505562fe886e82a71f7c43c415183be21ca0a3c055086902ee32e8872816f21e4410812b01e9020e205886c80d302ec0348a291456288450f806b010601a45148a1f144213a2041c869024a282450789f90106029e4ee849f13bd01a60a380a7141201a40538a0902a2051c05b808313f627840528139011a02840438145013e25cc44f897482a3029c504814710d227d44fc80b7010501a64f989f900d2020a05bc9dd016e277a0a7c247049a01220a6c79512521e6a0a5caa30b762a920a2c145130d029e0538a12826304c464a41498262324a0a3c0a71429023604689b2827304e44e140d5977a09ec5df40ad95ea18a457b40a9966601e459840a396062c1457a8af715d2233c57040898c2621c203ec39110e901e6345887303fe21c434a4077834a068c024406d868221e202cc05107e900a617082dd1111)) (q (ReplayFast.packedGroup 6 0x8640024229868e21fa0c4c04b007e06220b5c6b3009d05660ac890f02d5082628f857681472b2405141f190fa0d0443f40879592021c11241eb90da199407641c98a3e056a0b1c91902bd0396436840501d9037e00b803f00b1022620785b701bd010e0b180e50111003e05e8043001d070e0cd886f159207220c4c151000101662ac805882b721b40de815a8307082402f81828267008c0108188817f01a403f8a7c814b0e6409940a3814621ba043c08700bb02fc052400f801e0172000c7d3000105c61aa887c81230a44048403190d219ac018409380f6024a099c86f02560e54099863502e1024603d809082270d04089887880031ab4000412790d21ec4093416390e21a14044404180760104027405d82c601720bfc87703d605fa061cad303e22bbc0e140a58166026454c81d915aa030c052886e828f17740a34227870e05d2051c0cd0145076e57081da844b052c436412d880604b20d7c86f10fe0d040ccc1af10f102c624d8198806f02c401b41998d0a0662110c8790d6a04920fec109034d0576332851f02b904d643c851b101a04d20d7c83f10f220840d741ad8e3206b2067cc69019d071e01f81c681eb04ac07a41fb95fe02d2080c101015a21ba0e4cad303f9028e05181fb010d06861038bb4804f009c08f4091834202420d6c765039101962e981ad0c0d00260328008843f07f40b941899442062450f41cb80d6035a0a2cbc9042502765fd8c08800f001c04e41438286051204fc00702890196032809e833f072c0cf421383962fa2034c069042502d658d80b484232abc108421d909e0f044384217824221fa086c10d10fd05563ea8154831b063443941138bc21f5429881128137087404d40f990e2178c22f868301f1076e0ed809a8333174c32f40a5842e0662043c087014900ae438808909a614c4015804a8237069c5fc80d1181203246278879188603cc01e40db8236036a10ecac903b5086e438884d08c21a3c2998088842b2f1c10a421783f62bfa0c9c1070326013a013c05b004d07ee0568ae0830f066c08641558baa0552018c031030d07de58c80b483b32ab4108400584e600120bcc52b101a14743118178839f046c56a40dd823603720b9cb150149025e08d8ad515d1005604b8014807b06c40fb81cf007905562988172823b17542eb804a820b1ad43f540e580f203aa053c86f107e147c0aa40318062039203ec11d020900f601e807c810f029c0fd8086833f07640cf410983b20422066c0a703f603320edc0a703f6076a05fc0a703f602fa039c0a700e501ae053806a823707ec08d40c383f6029c061400b83f6002c5638adc80cb00f40324105807a041210ac1d917ad084e0fd8ac4842307ec56141cb83b22f620d6c623039503ee0e981ac814703ec052403d807a325c4278c98807b00f4438404595de028a020c045008107ee55c80f7157507c64388ae115da07c20f6c1f718a906761a0887e8203040404d4075812a0a2403a412590f2202c04540f181e205d2059c0a7016604920cccad515d2066207bc19d01ee21ca086c3b9021907761028bb483af2c343268b0a83a7176c2ee804a816702cc0f64165814a2bfc58a40a582ca029204dc165013502d60b280b4828705940a1400782ca001a0e1cb03014602b40ee40af815e21f20c7c873031e22c40e9419996022b2406e418d8ba621cc34181991212070a013cbbd177e009c0eb413b831a23d40ae40e38b6a16e4071401590e207ec0b880150275083e22e84d2823f2ef408f8bbe841b146431185b302f1014e436883f00a5059659181ff164101a60b2806904162a62034c0691561082e5518aa511922a420eccbd317a20a2c3918876835f21e428f86b702a7054c49880f4831313bc27a804e828321e40c4892302d103de2ef886e819703dc43940c790da16cc28d815c815305040658af515ee2bb457088cf15bd018603080c6814b0294054416580d22aca063c165035d027606381d9013a2e9a103c0c7174508160638ba083ff21b4339886e83d307a4055815a835b070c43940eb81d621ca06cc09901b10226044887081933054064405d80ba00da0b9c51702e5055643781ff02a9014e43786730a3e07fc02940d181a206b2046c5b7011900fe36e803e825704ac43741ff923a04ca0fec87115be02b45748afe824b21a44fa812481f303e443841518e4a1c9c02540a3960a028c56f8ae881d7054445880ea818b21a433880c4830b01240918036818b21a43d884050309024e062809283df2bd40f78af68127024c0bb41f782ca3122033c669103e019a0fac085039907ae469817c83cb128c250804a839b0b5446a82d28117073443c40818102022a0e6c189121a0562000c6c3000106660cc8872836715440ae40e990d2101407441998d0606620cec1eb033a21c2060c28501820c9c0f2412989c204a20d5c4d711fe136a0c5c34110fd049603580b3024a28220c0c8790d5a02da09cc8770302236c0c5407d80fa0732068c1b30355026604c81388137076404d40a983b202a2043c099010e034458b40c783b2031a0a2c1d9028901fe04c807e80d3026403440cd8132021c06641db810e02640688b10817f026404380be80e7026404380728167026404380b280d70264043806a8187026404380c315d5018e03e8062819f01f406741af83b6) (ReplayFast.packedGroup 6 0x29c0828081038200b40bb810b010a241c01f402990ee0c64014807b02f605f407e80f4809b21f41b98226809700144398875001a07ea024c07f14f900f653e80a2805700f40f1802a808f21cc0cd818e807f077c0e8815e807b20840f4815507fa0622002c00510f2009443e403980d629f201bc1a703aa034401e40358166034a005c00b01a500ce00580a8806332240314027991201f2012c34110fd005e00b81c8803302ec439400f849a0762006c00d001d004e06a8874802306040e9400590da199428f8003000a154409d858910da199428f815b00ae00040e981e5037d001643e886d0cca147c0ad88210006242443f80ed0aa20374041813b0b76162443a80570002012c0e980fb00aa03e40c8800510fa0e3c02f8183027e053c1a98184800b1f14107400390fa000c1a3887e8007004c01f800310fa21fc1a08879002221c40fc816703360d4c1aa812303c202ac0ff83b9015e0a1c03a810d042604840288004802721dc43e887f10da0d040cc400590da21e44108181024a06840e9803b046d000e43e886d000a00fc0f8887d10fe0d0443c886d015e00fc0b5801110e2066c1dc8287042601640868869091a000c43a4005835e21da001c87d068221e401f887103360ee414382130a3e199c0fc816702d60d4c1aa80af047a2084047804702d220344078129000a000c43881f9002604f43438070800701340018039036a012422180950149004643f886d0032126c342802510ea00fc43e835306aa048c1a088790a3e19940b580af035e2084108887700ea0a6c0d28093002201ec10a808509ba07040958027042500960128874804f0b340bf402590da006443e887f007e059c1a08879104202bc012823d071e03a40ba402590d2123443c851f0cca20fc11087ad089200c4032401990ea21fc436887d068221e401f816b0226009c53e807f016631a40cc8be110ee02bc4108b950a3e199464480c11822006443e8341033221dc43c803f06a60d54332816700ee017c1268037010603b200cca0900d6036405480250936006434288791042147c2018101006a06ac3e387c110f2019c410851f0cca00cc201864f020200d42e680ef03ce040c41b808a804b03145d48685050e174c0cd822d02b208540a1820503ba009408d40c590fe0a1c2e98879028204dc086405990d212340138821080a08c406281bb0aae00d40dc403f893621fc4368059033221dc143811f0772199401f80de80b3065c43e403f90f2208428f866501ee176c2ee812f007e04ac0a986ad03a606f402c83fd0b1a15da08fc86d031a21c2033c85500cd046e084811a81d3174c43c851f10d2123433380e904ae09640938081026e04e2013c869091a03a43d88019087a08cc0e34025803e009408f8027032603fc171821d03e9023e04782e30399082610a811e803f007400f811e804b008c012811e823705146218bf1021e046a103c0f1022202bc00a41fb90fa069409040678f5e019a073c08501cd051e2298439028d039e14380e7039900f60648c89007906e63328821041105ae43686651042147c06e41378256054c09b803b02d5040e0dc80670205050643882150ba61a140d940418282011c02041b38376005410c8212826304c45f241a1803e00840dd40c795c2031a05ac0b5015a07ea06ec86d0b1a06ca05ac1cf15c22ba406e80b481ab068406a412d844a05ca06dcb9d0259031e0e780c6805f073c06d402d805e00b40af412d844608d206ecac901b903560a280d5040d031e5748172811b21b441080c7011a04b4027423982c62b2c06141db973a076a11bc86d011a013c201810081432e7c05040999522026211ac20717522ec2108c00f0091082e1a0887e822b07fc332811483b305bc01c406d8a3e01b2051c0a303b2084410580d6819b04cc0664173959221bc0b28173015a2b8406e4213825604ba082c04f036a0412092c8790d6604920e4c86d104207220aec15d10d9039633880e483930ff40e4406b80d60764108820b0395026604c8a99042208bc53f81ca800f02cc06c80a902c6001a103cbcb0425067e5e5819e8293081c0a44223840e2eda102c2050291076e1028bb6816b2c0405a4173960205ca05fc0bf15ad046605f8ad8801702fc005406980d22b5a06cc06915b102ce034800a814702cc06c406b80d6036202ec05d0145022e045814081f703ec43940df823221ca060c2490181019e41d8066801f08fc00740198032037a049c2890125042e03c808502161372002c2230009000636d87250001072643686650391001e0fb8006813301ac04c416390e22b7c056822a8203058c43640cd819a040209dc13b10d9040608081da8233126c08c4157868e21fa05dc157121202ea053c86f088e029a10ac8710ba61a140834131842a2ea4098416382c60582045c8790a2a022c119c6ad009508c6434844301d1056e436801b002e20841fe815a845f2a440a581c280ef0a1c0248077012505260a48ba9176908b656480c281af02cc06b401590f21acc405801483872a640ec415983ee02d40e18b0a802b056443c4013802a21c2008c07b02ed001600980110009054e0a98878823321cc343811884572bb4581420d8a4e0832038c07109b907c643e81f1017a02e4090887e83e307c4434886d0cd621e4072886e843308740c9400581ce))) (q (q (ReplayFast.packedGroup 5 0x16cc012887102f1000e01c80251822011c001887f068221f2001cc43000600fc43b8be1000200d2001c0251822012c5f88c43004600740f7813310fe066c43e851f02962e540c3815700ea043c057835306aa04840958181189e2b240e2816d0246014407980bf00622f8408a803b0c9a075c08e80cb013e2b8453e800f141208ac4fa8003006d012e43b819880930544024403590fa21fc0cd815701e6313c011801d03de04cc28f8b95000a2a440c3807506a60d54090812b159205b40918051017e00c408a803b0c9a075c08e80cb013e2b8453e800f141208ac4fa808703ee052401a4049828e0622023c039008e009201ac14b172a2a4453e800f006a072c4fa812d0136076c06d800c808f21f402188770332011643f834110f9010e43f819b1042061c0ce80af06a60d5409581bb0246100c2db8042807300e410d40439042147c076816100de045201fc83f0f521adc0d6403d868221fa01cc03d10ee2f8401c8bf1004a3044002810f188600fc43f834710f900fe6278871175203cc54880ad15be002c0a58b9514fa003c03f89f5045e00bc06b8239012e02d40a181dd040a07f443880ad001200a40ea8165028a0824586403d833200e643e834110fd009643c802510f900de0fb8029840a00a201ac099152221b453e814b0396025a002c00510fd00a60fe80db0069003601480a10019009e406820c801b00340138008806b07540044033805e00ca018c0bf006500be01e8118805b00bc0b9402b959200ba014c0a10261000e0398039018e017458680031521009e08780288013032403081b1005600240f6802718c2033a015cc69006100a60cf81a88037073c02240178036005a00fc87f10fa0d04437886910f2003e072886c801b043c04e400590da21f4002834103310016002887310fa059c00780eb0402282403c887510ee03046088287021e2f84024804715be21c40568035161a00345ca809f18d2062c11488791886313c079851f104205c41a9812314fa2b240ca811500d601a40618ad303ee087c10280db021200dc5f887c508c22134000803f008600a429885d70055003e43a800510e621f443b80c11822043c5f0838f0092011c56f8871015a00d4586800d172a027c0b38c6901ee068c0d2814f022e2b24088820703f6313c1cd806910f2310c05e800f02c603cc34781f7040a0424016801f175207740a2803704362fc2016c10710e2064c027884d00b6039c07f4029820e02bc0d9400d800a21f4023887110e6059c02580eb00f2080410181f310ea00341a0838f047a048443c80f102ea013405780b90536147c1be8195022a00a441f813500a6) (ReplayFast.packedGroup 4 0x21e4000805703ca019c43680170aa21994410815103a601240ae801b029a06fc04680e30b06038200dc86d002e057433281d30b0e197a006c00d007a21f2006c87910fe21f401280f318863044436819917c2003405c80bd0241003653e80051522003c4fa80d700fe21b40a581c3161a0034564802c801b00145488b9514fa21b40a5800f13ea2c34019809f00fe070c01780d7003607dc1028023189e076c06d800d005221fc04880cb02de0482014ca09000a003c4fa886d029629f4548804315920332012c00b043500760ce887c8017002c43c819d10f9002e43f8287001621f4057819b0772084c0ce80f317e22e546088005152221b453e800f0296066428f882100fe27d40e18be102a600bc01980d70d5a006c0a188210a3e052c621821310fa01d40878b9502ae085c021802b189e014405e816f003a02d408a8041005204740e98b0d018d008e1a3887e801721c44368003001619942a880b080170014436814b152229f403f81c315be009400789f501ae025c43880ad161a059408c8239016a21f45ca800b0286043c5f88c1101e6062c1148c430332313c011402590fa065c43c4009989e03cc0044003800621b2011cbe10051008643e834110fd000e0118003004221f401288210a3e010c43b883f0d6e01140a940238006)) (q (ReplayFast.packedGroup 3 0xd040cc400190da000c43f8001000e21f40368005001600240c380af03d61bd405b400590da000c002800910e2085400586870aa20224013804f015e208400a400b90f2002643f834110f9001e436887d10ee082c0cc400390fa21b40018877000e00040ce887910fe066c0368075030e02bc1a9835502da02dc09181150dea03b2003c003000e0d0443f400790fe0d1c43c8c4317c221dc10d810f000a21c40568adf02962c346088a9117e229f4007807f13ea08bc01780d70472001c04b81f702ca05240fe800903aa2ea4009400390da06641a0887e8003000443b886d00420662000c87d003a008c005800d0006) (ReplayFast.packedGroup 2 0x43f886f003e00040018871031a21b2001c87d000221cc001855110d9000e1a08003033221b2001c877050e0ee4001800110e621b4332801901ee17740ce812f10f2005c28f81b70021000e00088730d0d00064368875000221f4060887710fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4048008006000000080008000000004000008008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4048008006000000080008000000004000008008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4048008006000000080008000000004000008008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 99, 122, 159, 175, 205, 206, 219, 231, 234, 242] 0x4048008006000000080008000000004000008008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
