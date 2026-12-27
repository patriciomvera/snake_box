import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1161ed)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd65a5348)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11b806)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xee5d53a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x18622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc758730c)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f82e)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3b472865)) (.fork (leaf 0x10317b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc05792f0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12d82a)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x10215d) (leaf 0xe75c738c)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1035ff260)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239434865)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12581a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf25dd256)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac678cb)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722644a889) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128820)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1005f93f0)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437851) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc3d802fe)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfadee25c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x1478de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeadce252)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2a4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd85a9248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb956b236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xf05d9256)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a473869)) (.fork (leaf 0x13224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120890)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4e899) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xff5f725e)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdedb624c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f88f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb155b2b4)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1298a2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd159b244)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x131832)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646b899)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4778b1)) (.fork (leaf 0x16626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11d80a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21d439865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe65c5388)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d638c6586b)) (.fork (leaf 0x15623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1025fd260)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11f88e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x139842))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xecdd2254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd4da2246)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1328b4)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d639c71863)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb8569236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5)) (.fork (leaf 0x1ba2744d895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31853) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x110197) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf24e)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18624c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1541a815)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfedf625e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856))) (.fork (.fork (leaf 0x101153) (leaf 0xdd5b3364)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39452865)) (.fork (leaf 0x1021f43d86d) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc32835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc838e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122894)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdb5af24a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbd5732e4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe5dc4250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x11e23445883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x102169) (leaf 0x1308b0)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1942a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb4561234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x123896)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x107607262)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac738af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x125643274))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xba56d236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x4f01e)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf15db256)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668cb)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xca58d240)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xffdf825e)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10616f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a815) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdf5b736c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1322240c809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf95eb25a)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb255d2b8)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x151872))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x105e04262)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748b1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c728e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc638a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x102dfe260)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc6d8623e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb6565234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeddd4254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xde19c27847)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1181ed)) (.fork (leaf 0x11018f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb7d68236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744d81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeedd63aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe37a)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d239c72869)) (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc7d8830e)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xfe5f525e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde19c2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xdd5b324a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da39462865)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x12d8aa)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de3ac738e3)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe7dc8250)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122814)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844e821) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1035ff3fc)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12589a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6b056)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1288a0)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1922a444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x130830)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc4581300)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfb5ef25c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11a804)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x123816)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x106e06262)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb9d6c236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x87)) (.fork (leaf 0x1ba2844e895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda19431825) (leaf 0xf0dda256)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba36c668cb)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc9d8c240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xff5f73ec)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10416f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d877) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x12222408809)) (.fork (leaf 0x14227c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf8dea25a)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432855) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xd1d9c244)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a62cc49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11d88a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d632c5586b)) (.fork (leaf 0x19623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda19416825)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1025fd3f8)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043e879) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc658523e)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10613f) (leaf 0xb5d64234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xed5d3254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd55a3246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd7da8248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x106a0b) (leaf 0x13a844))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb8d6a236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x85)) (.fork (leaf 0x13a26c4a81d) (leaf 0x149862))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c678c7)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf37c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x120810)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfedf63ea)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12681c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021f43d85d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf7de825a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb0d5a2b2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x129822)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15629c51883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x103e003fe)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c678af)) (.fork (leaf 0x16625c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13b846))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744681d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5250)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x101dfc260)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11f80e)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfbdf025c)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4d62234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd45a1246)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10760740c)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1da1b42682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16228448889) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd9dac248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da39471865)) (.fork (leaf 0x1021e42c839) (leaf 0x125643484))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbbd702de)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5b036)) (.fork (leaf 0x17a2844e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xf1ddc256)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1be36c678cb)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xffdf83ee)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd259d338)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x105e04406)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a899)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102139) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x102a03) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf5de4258)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da3ac728e3)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xe75c7250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1962ac45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xced96242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x14622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc758723e)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf23e2)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb6d66234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee5d5254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15e27c4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xa213c2684b)) (.fork (leaf 0x1171a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b6a7ffcfbd15b13efe7df8acc9f673efc5654fc9957a3f247d98aae9ffb3f245554ffb930e1d727fcc9870bf93fde4c585429feb262c2804ff3931204fa7f8c98501153fbe4148a4f10593fb63b788ac9fd71f0c7f4c853104d3f9e30386749fcb174c2ea89a09fc71d6445f87849fc33e3c29287b90a393f7e079898c9fbb325c64c8fdb8ee2264a7eccc791f2631ea7ebc98d008a0bfc73680f29fab263c13a86110da5397e4c680ef1cbe03d27e9c07b00e13f46445888d1f0d39a616e8e6905c93ebe5718ae51f5314b404489909f5714fc4c94fb996ce3e445b44fb5970a184c5c34fb196ea27745bb4fad974205ac5d14fbb97263e645ca4fcd96a62d444ea8b269f8f2cec06b8b3c9f9f3f3c5a68b3b167a3f047e78fc51f6e2d347e38afd161a2c7c7e78fb71f862d347e38b4f16662cd45938b1b16163f3457d4fc19622274c5894fc7967a2cec57989c915e93f3e7e78fc71f6e2c3c7e28b011f822bc47de8ae11f763eb47d88fb51f723eac7d48e391c6e29c27d4cfa914fd3eae7d58a8c9f733ee454b4fb59f6a2a927d8cfb115693eb67d68ac49f773eec5694fc79f6e3f147e18fbd1f7e2c8c5928b1116262c3457e8aff15e62bd45768adb159a3f1c7d98faf155a2abc5548a9d1e162a6a7e3cabd156e2ae406f8fc69f9f3edc7e28fc3166e2ce45938fcb163e2c3457f8fcd95d62b8c4e18ae49f972c9c58889cf16253f267e48a991f1a2a6a7e4cfaf15393f1e2d8898c9f6f2c0c7cb8b049f8b3f0c7e08aee9f873f0c7e28fb71f663ebc55f8ac115722ab45578aa9153a3c2454d4fc59f7e2b3a7e1cfbd15b93f067e08fbf1f762b427e0cfbd15bd3efe5638f9515913ef656a8f8f15ad3eee7d68fb715853eb67d88fad15653ec67da8fb115453ed67dc8fb515293ee67dc8fbb1c6e38d45374fbb9f5229f27dccfab15153ede7d68fb315613eb67d88fad15413ec67da8fb115253ed67da8fb71c6a38cc5364fb79f5229ea7dacfab15113ece7d68faf153d3eb67d88fad15213ec67d88fb31c6638c45354fb39f5229e27d8cfab150d3ebe7d68a8f1f5e3ec47178e2d14cd3ec67d48a749f5f3eac5414fad9f5a3ebc7188e2f14d13ebe7d48a769f5b2a147d5c98915013ea64c28a729f4f002450c800a9f4b002450b800a9f47002450a800a9f430024509800a9f3f0024502800a9f3b00244fa800a9f3700144d880069f3300144d780069f2f00144d680069f2b00144d580069f2700044d480029f2300044d380029f1f00044d280029f1b00044d180029f17262c4c3899c9f1326244c2899a9f0f261c4c589989f0b26144c489969f0725fc0054f8192fa002a7bfc97b00153df64ba800a9ef725cc0054f7992e2002a7bbc91d00153dd648d800a9ee724640054f7190d2002a7b7c783000d3db63c080069ed71dfc0034f698efa001a7b3c77b000d3d963bc80069ec71ddc0034f618eea001a7afc773000d3d763a780029eb71d340014f598e96000a7abc74900053d563a2800a9ea71d0c0054f518e82002a7a7c621000d3d3630f80069e9718740034f498c36001a7a3c619000d3d1630b80069e8718540034f418bd6000a79fc5e900053cf62f380029e77155c0034f398aaa001a79bc553000d3cd62a880069e67153c0034f318a9a001a797c54b000d3cb62a480069e57151c0034f298a36000a793c51900053c9628b80029e4714540014f218a26000a78fc50f000d3c7628680069e37142c0034f198a12001a78bc507000d3c5628280069e27137c0014f1189ba000a787c4db00053c3626c80029e17135c0014f0989aa000a783c00709a60012782c00709a20012781c007099e0012780c007099a001277fc0070996001277ec0070992001277dc003098e000277cc003098a000277bc0030986000277ac00309820002779c003097e0002778c003097a0002777c0090976002a776c4b700113bae25a80089dd312cc0044ee789620022772c4af00113b8e25680089dc312ac0044edf894e002276ec4a500113b6e24780089db312340044ed78916002276ac48900113b4e21980089da310c40044ecf885e0022766c36900113b2e15f80049d930af40024ec785760012762c2b900093b0e15b80049d830ad40024ebf8566001275ec2b100093aee15780049d730ab40024eb7851a000275ac28b00013ace14480009d630a1c0004eaf850a0002756c28300113aae14080089d5309fc0044ea784fa0022752c15700093a8e0aa80049d43054c0024e9f82a2001274ec14f00093a6e0a680049d33052c0024e978292001274ac14700093a4e0a280049d2304540004e8f82260002746c0a900093a2e05380049d1302940024e8781460012742c0a100093a0e04f80049d0302740024e7f8136001273ec099000939ee04b80049cf301bc0004e7780da000273ac06b000139ce03480009ce3019c0004e6f80c60012736c061000939ae02f80049cd301740024e6780b60012732c0590009398e02b80049cc301540024e5f80a6001272ec0510009396e01580009cb300a40004e57804e000272ac0250001394e0028023000d39460028021000d393e002801f000d3936002801d000d392e002801b000d39260028019000d391e00080170005391600080150005390e0008013000539060008011000538fe000800f000538f6000800d0005) (ReplayFast.packedGroup 6 0x2ada8e8cab7009e2ae28e7cc6b1f3a31b28e6cca51f36329a8e5ccb30f4232d2890cd71224235ba8e4cdcf0816374285ad0b51bf6119c6fc50b5a16a2652800ce1b1f4a38728e3ce231f4e3892804d007164240248dc8fc515f9401e80391c71f5e40028e3d1b915f5471610181d9010620f44c851c383e6263a8e0c98f0c221c9c36c51bf9846086c61251bd932a428c8ddd07f124946e6579907715e946de5a88b530bc2176c7c55081931e18443939080a36b2654495892d0f9e428a8d9cf971f1146c64ca87b722f946be3038672a35b239452888dea35736cc1e38db4a35323d447151a78ab6139427051a58f7e148c28e51a38c2641dc36781f2a34341847c3519f9322467452b87e6a33b1f7c4c84f438cda3d0c338519b863a0c5c7c451998392064a8cbc98f03f207cc74b8ff2a32b26544928a571255464e0fe898ea3233e3c8c8807500e1464673d8e7f03ad463e46f8a3b11cd46362298994a3171cb42dd5189a05e3e248c3c04520f946164ca895f10fe24928c1c16907fe065a8c0c87710f23e1a8afc98d0b7e457c8bfc5cb1f1545b60ff8201040a3e24189916d133d45ee1728e69073a0e54764917aa2fb24f4437892ca2f73a7c7c451799d763e228bbc3f507fa267a8bac76f100945ce4e281daa2e3080409081dca2df410c7c4803901a545b61fa831505c945ae3ca879b1f0d45a61fd83750729459e1de83bf1f11459605a80b71f09458e1c283831f093b6617e83011376433c4c64edb9f363b6c76c82c0a2c326443f28a450fcd457e4c685bf1e5a16ea8aed02f05bd456e3f08990a2b308040fd515783e607e474b915584063e228a9c8fb11fa0a8416e51518bba177c4d0514f918222f445d88bf1f16175c2ec89a0a29b36cc4618db4a29740bc17f5149910a23728a3c8f30f16237a8a2c1d7137e076a8a1c123211145061df8123073144fe1df8123073544f64c88f670fc20a8c7fd513b84e244e60ae8244a26f19440cc89e7032544d64c7844303e544ce2f185e5134144c6291859ca0ff1f4483f512f8f123e1a896c98f21fe18444b09057115944ae3e78789105144a62af8832a24f15943e88828a16b37e46fd90b512862642892c6ed0dd22682891c675143e19ca890c8591325447e3e18992a23b207440b8f8aa2371e2c44588dea23311d419b5117918a232c4d051158ffe264a889c88311023e1a888cbd917d9443e6118207184944363b6910b900a289c3ff510981ee2632883c363133d44163f48990a2070dcc8435101900a28a440150ff931e1ccc29b86ab215143f623681daa1f70f344cf50f9931a09c407c50f78bee17b287ac60d115943ce6f18fa11bc943c6134823ca1df36cc6da88cf11a23e2a846c71104d24232876c27701f143ae07c898ca1d3264c42b905aa1cf1ccc39b8fdea1cb26344e380f29f5718ac4715077a0ee3eac4c650e39a1a3482870cd7b1f3e35f2869ce0521a5437e2328450a1bb263413880f2a1b7280c22a50d98db6263a86bc373089d435620e82faa16742cc70750d3a1663832868c8bd11762682867c865132541a6312860d20d142fe1b690bea19b43342e050c78b0a162c86390cd943e170a865c95b0e62260a864c63111c9431e2c2858b0b8142a6854898ea18b156428e50c388d2114a860c6990bd942fe4ca8483210d429e4b590a6a17b15ac41650bb8cfa19d285cc67d0d02268285bcdb3078236d285acdf908ee37ea859ce091f46382a858c61111594296420855f10be4292857c8410f0e424a856c6af0d5a3e1a855d057124942a64b090a78c221b42852c78d1055425e3e59096a1471aac3548f86a1433f4446f509f8c62239284ec5650b39426e43f88e6a13318ac47450978f923e1a84ac98f0db6290c36950938abe216c41550918d56415a847c59d1456166a846c71d04893ce679c8f8aa11725544ae89a0a1130e644fd839aa10f421c4ca504da09a2642843c46508a942163e886ab0aca1472841c7c310a620c2840c98f0d4e2584368507f8f9e3e1a83ec2ff13fa0bea83dc78d11c141e63538994a0ef02544c78541132541d61388244a0e711444ca5071858e0b0c7c2506f872a0e7474f83bd1f1141261659048a0db1fec7b18800a0d7263c4b186d0a0d33e4434f85f50bd9419e4ca869f1282249a832c98f025e07f2831c24f04814186306866ca0bf3e442fa862f0bd941764c9876d0ff5416e4018a49100141664c9895f0f5e1fea82bc88711123e1a82ac95f1329414e426885513414146242896f131d412e405904aa09f20ec41a89a0a09b3d9c3f2904b901e3e2a824c2c91f09411e30688890bd9411633b8a350ce1410e07d80fd1f1141064f886c4a07f25444a08454a07b257c4c9503b8f5a1ec47c35039931e07f44f181f8a06f024c4c7896313253d9e4c887e11ece1f9281ac321063e3e127f4c7ab1fd140ce1b390318f5620b2817c30306123e22816ce2b1c753f667ec8c84a0573f6464150299fb23202813cfd918fd40967ec8c7c9f773eec5cf50239f762e72810cfbb1735407e7dd8b98a03b3eec5cb4fb59f6a2e4280dcfb5171d40667da8b8ca02f3ed45c550159f6a2e227dccfb916e5404e7dc8b70a0233ee45b7500f9f722db2806cfb916d5402e7e78b62a0133edc58650079f6e2c2a802cfb71611400e7db8b06a0033f0c5754fbd9f7a)) (q (ReplayFast.packedGroup 6 0x40765ab91b89f5b47247d6901d202a2de45aa900c9f5b3eb45d251c9967e400658a8b28a0072aa480151c7954e400a816d02d238e400471051c7a38e38a2816d02d2392400470f51c9a38e389a879d0f31bc247246eb50f3a1e637aa8e8d1d11bbe47246ea51d1a1e637a27fecffd1bba47246e94ffda1e6379a7d9cfb3224235e27d9d0e11b093ffe7ff91211aed3ffe8708d829f5f3ebc8908d729f5f43846bf500fa01e3ebc7ee8ca29f5f4734658500fa39632fa80bd017201e3f74650500fa39a32ba80bd1cb1979406680c90171fba327a80bd1cd195940668e58cbaa043408480c8fdd193940668e68caaa043472c65c4fd99fb240848fe8c68a043473c63b502ba05640848fe8c66a043473c63a5029a05240848fe8c64a043473c6395027a04e40848fe8c62a043473c638501fa03e40848088b7d2031407e7d68ba8a37346e480f9017201e2dea8dccfad174d400e80191b91f5e3ffc7d98ffd23a14b3643e85f90d3e498a965cd651ac64b2c6b183591ac94b2e41f8990a19f433c1b3898ca2db080c8b651799f260b947349179051d4796232847908ea47928abd157131d4b267c7809300e14b1e126812703b54b167c987930ed61d42961c16923ad46be33d91aea5833e441b8811d022d453e7c780ad012601c28f7c93f23dd46967c791a4a2e70804090917322e1469e7c691a6a33300ec8cc50f79f2243da8a1c3bf228545f68be8994a2b3263c0979158a2a322ec45e9151229d4afe7c9829706de0a3a95ecf9102de04dc08b51318ac644c2865cf8f218942167c790849f4f3e9c86550c7a18e263295dc98f076a0edc0f94fd584d63f5295cd1d904f14ade12782449fc73e6c7f150479f22411a95ac57d0d363f82959c98d1cd6398407c52b18b3e288c2d252af905228c441852ad847e27a412052ab832e27640cc52a988a22652872d0e5221141b68368992a0d3222483452a79f2e02aa952c45513294a8e2268994a5431b644c7529f8daa263a94ec6d7131d4a6e369898ea5333e743a35297866e264294acf930ea13e867d0891e9f473e8c4bb52939f361e127d2cfa509514a463f38990a51f200c4c9528d8ffa264a945c80513254a263f189909fef41dc7fb4ff38c263fca943c613131204f2942cf93051d4a0e3f28990a5033e54288527f9f3e21aa93ecf91022d49ee19a8990a4f30ce44c852778676264293ac33f132149ce19e8990a4e33e64311526f9f1e01c2936cf8d005949ae7cd82c0a4d33e640ac52679f4210d2932cf9500c9498e7c885eca4c307dc4c7525f83f2263a92ec1f5131d496e0fd898ea4b33e944c052579002264a92ac7fb1325494e4958994a4a33e9c4c1524f924a2652926c92d1329492e4948994a493249c4ca524781e22632922c0ef1319490e2278994a48317044c6505ba0b6264a91fcf8f0a3948f62e2898ca47716ec4c652398b8626327e0c5bd131947562df898ca4373e9c25c5011a022486c5ad8fcd16a22d4c5ae85d1131a2cf45a08b2b23aa2c4405f8b129f7b2c442bd8b12a437486c7de8b3d16763f047de8b3b243648e48ea8b2d162a400c8dc8faf1ffe3ecc8e88ffd154e26dc5544fc1964e2cac7e091d4a4732c440598b12a46f09ac123511d9a76447469e5235907a15ac7f75233859a0b3c7c25231932a25843539194a45f1c3429585a0a45b209c525882c9fe33ea47f8522b97a61a0c5ea522987f2102c48690c8a44f0ddc7c2522581ea26327f3c67b1fcd3d0e8228f430cfe3e2a911ce6d1f114886486921f91ca293446e51d1a3a22aea7decfbd168942d685a8dfea43b42d46fe521b9f7a2d1a7d7cfaf15cd46e68dc8af6a43324144725217807639bc16f5215840608047c4829d22da0b92909c1d913be0772908c4210826267a907cdd9121e376a906c1251d4a076a905cce9061633aa904cc230dce3092903cd3b102234f2902c841225620a43c78f869eb320a47ac915aa4070b7476082dea4031a340e48f8b23ff3e6c7c451fd98be476462e51fb986230cc6118c25182e27cc60751f98da2263a8fbc2e5136a0b828fac13923e71c9c4c751f1927624d44d051ef928225144c882a10729413e827882ca3db0a8423a8394a3d7203440489a0a3d30a741de8398a3cf0a842318394a3cb24a48f1c7af132147860b4824d0485477e4c7853d20d5477620e816107e1476e31786331f0d47661378275131e1cec4c651d784a608fa7e4c253047d402e29e85ba9f8f18443364fcb82d208fa7dbc90d20c13f16094825f03293f0e1a4881113213f3e32186451f0d401e1b983f9072940267c684e09f7318fc31b8f869f6b1ee43da8f869f7733a41888cea9f6320ac52a8826a3a7474c7d88fbb1f6a404c5c18fb92012401c7e78fc31f8a3edc5b18b5116ca2c447e58fc716262d4c2c08ae49f8f2bac57f8fc716262c445a98b5115e62bd406a85a713193f1e5868afb16162c845998fc71691401e8038b1b20163f345975009a0163f348048b3316963f3c5b24fb19f5a2eb28e9cbbf177a474c7d88baea3a7404c5bf901b20463efe7d68baaa027404c7df8fbd1696474c8048b349f7f2d847de8b4516762cf45af8b5313ae2d427ded1d316622cbc7e591d5a00a2c5a8e9d005200e2c72802d00523a647547de8fbf23a23f228eacfaf15d1474e8dc8af8a3a347444c68ab909fe) (ReplayFast.packedGroup 6 0x50c64c685c90a6249029ffc8f327fd432e29b90caa85f23ec84c542d8ede22e2a15c2a9250950a61ac88491321509e1a78f88a84b3d94456542388b2115aa10cea31f11507e4af9408a83b0c3c7c4541b8906115a9e4c2692791506633d8f8aa82f264c4b1853d24a950566d6931b2772504e6dd8dbd216e368c6d35411810a4fca8dccc230dde30927e6c40708de3e92809d0131f9a46e2a07ccf3281b332466e540b97a606ec5ea54099326412c885905b0ece14cc7c554078c0e22d47a68674a217442c4c95405901e14cc92b54039b2e369aa00c6f31f154ffe20593e6a7fb408c80853db9f8e18449ed53fb97a61a345ea53f997f230027a5c98f0c0a19d47a590d8a7ef263c30292a11e9619d29facf2f1f154fce09381d4a7e3119422b53eba7d643629f7d1db27c14fb661186f318494fae7988f2b25054fa679d8f3525054f9e093839a9e8b4a747a291f8a7cb024495353e397a61a245ea53b587764ed29f0c5ef24c54f7e4b1853d23be3d1494e53dd8c2224347e393db9e3219d29e8c6df27a14f6627e898ca7af498c7c353d3a7a626329eac1bf24cd4f4e1389244a7a31b944d053cf9a6635229e6c07324dd4f2e64382a319114f260ba823ca78f0aac94253c5a096495a9e1c26b04794f0647788f913414efe4868fc6a77b36ac6dd53bb9f863e229dcd2e5224242cc973902321a640429dbc91124a14ed61dc899ea767094c89d53b18dc63e2a9d7c26b13194eb647d862b121a23829d5c6250c523e1a9d4cc01182d4e9e292923ea51f3dbc9474f399326263429e925720da3ce492053a58a4248fa9d1c23d13ce09029d0cf4f1e8e4a829cfc98d0b9214cc920539d932a4e6e2349242a7330fec8ee53978a7248fa9cac41107e14e4e29587170b394e4632091d6a71f263c308853d12d647e29c2c71127094e362e485270b414e2e93089e124bd4e2630492a0a70f1c2c9c2c6270e054d962319364a707065c4ed819ca703480c9a68196a6ff0ffc093937f02da06529bfc3ff024e0a5c9bc8194a6fb139c804537b8c7218d47c3537982ca3e129bbc269048d4dd61b8836f1f094dce9b78f84a6e3046c09b927ca6df046c0ad927ca6db0b7c4fc82e29e6f3cbc79b9240a1ef18b487b536b8e164da63188702a58b21c49625367917e23047c552ab836e00ec955536588ee4922962c7572589489e1ba9226a6c7049c20482a123da281c1c95325a64a24029b0c29525094d7e091819aa6bb2654234918ca6b72644234807d252d430e8618994a6b300d49a4535785324a129aac2971f0a04741bd9353826a49f29a8c38106fe3e129a7c409024e064c4f28194a69b06cc0db8f88a697021494b53498542102416e534786f64d162318456a68709a4129815d048d4d062b7923ea67f21ec43e8f86a67b1da494a533b8f3e209a99cc11b03a94cde41f835913213d767ad8f5d11594cd66ca8da8a66736546d24faf9b16359c7d753319a82354a997cd151a614cb668a8d2aa65733bc68252d1998a33628e6ccc519bd473e8e791cca5b330a461e50259852310a810d2cf1825409e5fe8c129fbb2ff460c500da01a2fb27d6cfad179547f65d98bcaa5b73eb45e252dd97662f12971d2e125c63552970d2df25c2350a96fd1cb25be34b28e5d1cb25ba345a8e5d1cb25b6341a8e5d1cb23fa33c28e5d1cb1fba336a8e5d1cb204e40848128c8ea397472c6635027a5ae409c96c8c54a5af4b5496b8c3ea5ab4b4c96a8c2aa5a74b3c9698c14a59f4b3c9688bfea59f40349678beea01b40548068bdaa02b3eb480a8bc69fa73e3c72190351fa53eb680e8fad17694ca671f8e3d1f1a0124838802ca4031a240e19200a18318d44398f910c1a17e486050c58f9614847c786a10a724312993c73f0bfd4c964338760a64725e42a2532192f2140a98fc48702854c76251842aa16b127c1ea5001893e0d828e4c49f043d401624f808ca027404c80251b9a0262d048dc91c916b14076809901d20022d0a879d0f321694ba687992e8a5cb4b94974531b9b62370298ccdaf1b814c5e6d88dbea62b36bc6df53139b223682988cd911b3d4c3e6af8fb2a61b34e46a7530b9a6e353a984cd391a994c1e69b8d4ca60b3434691530399ca33ea980cce719f54bfe6738cfca5fb403c6684fd998923f6297dcc4b1fb14be66108c34a5ef307c61a52f5984230da979cbf518114bc65fb8c0aa3a7474c5f352efa3a62f92802cb412039404e80990051631404e58a8b2ca05b384c81650119c2240b280dce131c2d408e7088e16a5db4bb45e74fbfa5da2f328e9d2ed23a62f4280fd01f176d4bb69768fbf2046406c808901317014bb680f8bbaa5d7407c5dc502d9c2a40b2859ce07216542d66fb90b4a5d337d485a521d9be64872973cdf1243943ce6e690f2a5cb372c87951d19b924742890cdc723a13ff66e28ffc9f6735b47d94fff9ad63ffa870cd6921c244846ba50e1a1c23602971cd3f25c334a496fcd1325bb340c96dcced23fb335c7eed1cb1985403e64a900ea02f324c80b5019992240628e6cc8d2041472e81291cb239a322c7ee8c9aa39b473465451cba39632da7eccc5b1fb140ae62c902aa053315c81451cf98a6409a812d2d9204a473c62891fd18c1473e8e78c6ea5b330ec96bcc2725ab3044969cbfb25a32fac967cbd7201b2f0c80acfad1761))) (q (q (ReplayFast.packedGroup 6 0x4a764c785350de64a74519929eab2718dc486888311c95646ab28f870f3a209aac7c6950a764e92ac6c56d1626404c59e8b3b290e02c4593901cab17263413592249fdb242c7f655898aca148434a9560ab0f058c0b38f84ab0b2434ac1cfb911b9560681d93a6aaff3b1c7c4557d83aa3a140ed557b931e30349049579982e30b2987cdab261d55de6dd9120a9e715b4a794feb9fd628bc8415575806e55ce0db819eaae30a749a6556f906228bc4135435928250d2ab6d435132155ae7e8879d25294f9682193e4a2ab08048aa5569920e24448f55567931e4a3c7a28f38a14f429c4c7506b931e14ec355906aaacb1f043e28f86aac71e743e08828aac31f1429d923eaabf0c7c14a82c32855557601982dca3f730cc8fd8c0d182d556e12189cd047955669b388b4aaaf1f0c42b922ca19b43344c6517d92be45f2aaad0cf223e48b2aa9c0bd24d951c63db9470aaa30a54173554f89f6553631484e52011552e8dc93ed1f1555263db9547907a20a2aa2c629234d43ee6d98db5235643eaaa1c253032d550617089f705bd54fe86782faa9cb415ca72553d87f2457290ac3f9242954ee0e281c7133d54e605680af1f09540e1e78f89119e540a90bc353133d480e90192171f1154de99b882caa6b52c46cd553393ee49daa98c5291f1554be1e78f88aa5b15fc2be8f86aa5749144e59246aa5341dc92a552790a64952a92c6a72a47258c49755218a461d5c7c3551f932249d44e09278aa3b0a7c7c4551b8e5247e2a8cc04d21a951de867885728ee2632a8bc8b7146a22c2a8ac04521c9544e386852b0b3954461ff9508a42b4db401c9214aa1f0bec17f841f1fb622b2a86c82d1fde3b62a85c69d128224baa84c03d03294576162915caa0f01148845505823e0752a81cf951f155406150917aa9ff1db494a54fd927e24ba930c98f24b6271c93054fb809a2632a7cc11b29ef097c0ea54f58ad653ce4208828a9e3047c1ca54eb904e4ceca7554ef921a50baa76c79f29d71e74856542f8f1a50ba8bac85322e953a67c390570eda1e2494a54e790de53964af892ea9c7048c1df839e9cfb3f7c73e9244a72f15c49cb54e192c2493a9cac3f32729537e5e98bd5038607247c4517f8b9245faa6ec2a107f20b72a6dc1951d36065a8dac99512c246d2a6cc98d23aa289491c54d7908220aaa6ac1d51d3a0762a69c29b05c9534607f8101133d533e7658f88a99b1cb49c354cb8f2e52da86bc99508c6435aa64c3f923d9531e1de94c5853a0e4aa61c127298300d40b38194a15726544b090aaa6bb119480354bf932a52fc1c2935ca97f265423492a4a6bb40d49ae54bd839e072c1ca54bb88ca506aa5cc469252d52de42d8577104d3ebe99b90cf10614c3e6dd912125cd50564c88941286d44164c891052511483e9079414a773483c9dc52cba5964c3aa2ed45d25963eba7fed20f1ff9438696590e0a5d7400c97551cfa796473a80cd3cb20314b5680191c725aa310a80bd3cb202d4bf69e592fc9f7f400c7df501fa006407a7d6d1c720063eb2976d00325d9472e8e393cb2006472c6955021a006471c81052d3a006471c96952dfa38e4f2c80192dea5b7471c80192daa5af400c8e392d6a96b471c80192d51879403680191c72019405680191c72029407680191c72039404e80191c720254b3e80191c7259e3062979d2ef25e54bc697792f0a5cb483c97250f3a41e43ca974d20f25d1474690791d0a243483c8905313a8ba4c4a988d45d26213ffe9658ffe9f674b2c6b08fb2a96751746c654b1a8ba363aa57c5630ace3e1aa56c84b24b152ae09c927ca95309ac95b54a78ae21f4441354a58e1a526a733c1951cce066aa51c16f02e63e12a50c17902f63e12847c409032a00f401f908ea93f443c618549d91d623c44d0515f931a3c04279915e9ebb1a8c35287270c223d747c3937b1e1e3f1aa4dc72d0c761c0aa4cc7bd0f7e3e1aa4bc03d04be4d3aa1ac83d28695256019936ca927308c10c8c24a9230c2401c82e2a91f2644042847524f552364ca86a712c6493aa45c24f255952264c789610c224a82a43cb530ba22d42a42c175290709a41214f2d9326203c7969256a90309ac0588240a8ff20f42b48828a8fb21d4926547b860a0c1c4cf547990a620caa3bc20304024624a3ad02f054e0c02a39c085010e456aa38c83910515016a028992a8df01fc10181dca8db049ca36541188ea5042a36c03d0812067aa35c6970d3a263ca34c2690489519e9058cf6a8cb482c6795463a41e36b4a09931b25d24484a30d0b325ce434ca2d545f88ca45127bbd29b147a47e27b9cf731eee22d28e9c8f311cd4bbe80192ef23a6502c5e051d39f7e474aa2ecd87110a3622801cb7502522dda8e3d1c7007e400aa2dce19205951662b88537247d515e0588167287d51560b4945388320fc2a28d22b175d513e30286890ce93c260b38f08a89b0104017926ca6bf06cc9af53b381624ecaa25c96110fe24baa24cf871f72511e2ba84f720115096a1288b4a88b02e441454438ae215d47c34f6b9ed63d8494654419f0e444c307905ea87f0124784543d90ea24ba784c03124d93f0678c8f1f1f813c2e7858f0924754a3e9208f1724753d967b2928ea87728842cf54398b9a173c4d0543793220a8ca1ac52b22b544165119104a86726347c584f522bd) (ReplayFast.packedGroup 6 0x213489a92bb0c82184c75788e50cda19cc45a88f11ea24342b69c2ff219e58449d156d19c8e39042af95da9d27263c13583030612455c8aa809124c240bc749824d03b55b3e41e898f10524abcb24898d04d64e8ab66c04d271645648a556cba07e5aec49756ab8f3e5aaab64c78d10724abab63c79f21595b16320824d2ca55b0e4c7820102664982b60c30113760bf2b5dc69f0d423e1ab5bc31f1322264cb5b89630f8e5aec3cf9659125e58fc7e856bb863e2644b5d9548ad7f108c02682f6ad7b47643939062ad7715a47c989930f8e258cb5b831f1322428c497963f1fa15ae62b48fd0ad6f10e418f8991127a3abab5ac35d242d5aceabe920d1f115ac63079262a8e31e34a384eaf9d5e3adc093840907295abe2be8fcea75f4ebc9d156ad8d2e512a841c79721055aae2ba965ead5324341eb88e49fd31e5c7f456a7840601fcaf756a5932a59ac92752f5932a21d497a56a382ce4ca2976cc4f04c63132989d31325da5a845e452eda5da2f82b50cbd317aa27bc5e0569f9b66540c6da537d8ace4df2b4ed33f27ad4d76093935c9d57075475581d69e4f3c9c7a08f86ad37107c20c88b4ad3314f4947569787f20a5c16e56958f1a21b448688f311d14e6e4ca9035273550fe0b6943ea207440c4ca56938ade15cc7c35691837206d44cf568f8a4648fab46c99324aa294c946568b9f124554b44c083254f572cae68e7b254d5a1e4738a3911b95a169a3927cad072ebc8fe8bdd17be502c5e092dcaa8f3ed4aa3568192ce4942b3fc93f287959f609081c303354da6394855d26d159ee2ae8702acf3093c8b2823eacef2434a0c862b0cf159d60ed957d1d4240bab39c4ff009e2632b38c611121a22b2b37c03f201159b604281d4acd71f344c956698eb64412b33c99320963e2c3b3928aacbb3bd4b2e5499a93256c2b32c7331f8d598e0ed9661938a077297ac7b725e9597e3e18857104d59768ed91a6acb7308c10a8c24a4e7264493989c524e959663ce879f2145595e47a9655921a4262b29c23f13a2090a97ac93d20314be697c92f51846309460d8c0f13e63032b28d34708c64aa2b27c79f11bd3cce2cf8f330b39403e1278246a03326549248a43249951a60ba9468a57b047c95e54b1931a2cec7de9012ab831e34ae0547790a651da965d2cb29613ece7d994b0a6233ecc9885029a05240627dfcfbf17c14c4e9768be2a96352c498952e3a9623672a2ed45d2796471c80192e2a02f405c9e5900f19a5593680b8ccea967405c66650e1a1c252ca7ffcd5d1ffd592e05f85611319592605f857b1319543e05f8579131941f683e950eac2f4604b0b542b9c8a50aaad8cef92b61591e77a8ef10f3e5612ac0cef72b0152962ae94a4abf73be4afd55f18f5e57c29a5c99108ea4d2aa3ed47d1329457e77f915ea8db097ca36543f815e50fa9efd3df131d4e4631d9390ac8b0a8c44e812708f20e529a0c69b0a4a4d029b8c15b26e13f4e71e8fd2a8833beca20555f86fe557aaa2c4f72a894e5e3e29396aa070f44a814f09816e3c227e6c3551f99590e34c85f50c5a498a962c7b525893fee1518ffaa3fb4bac8fe5641a3b21ca4122563f8a46421629d9084ac7b20f42af882ca44b26340489224ac1b102cb06563b8f1a58acae056399f223e12af4c6952bd157e6afc898eac6f43448a887150b4158d68ec826b1eef3ddc4c756338c2618448c9826b131d58c63cf879d1f0d58be3d58885268e26544a0962d92be4932884c98d2212274492355a1931a09c4ad0562b880e10044cf562992c6492ab13c0bb24dd58964ca849b2485588e2b587270d4e4e12880d101132558866ad8ffea0cf26544469066ac3f13f4336561d910a21fc921526d809649b2b0dc40d1f4958661288249133d585e7c38fb90c161a4cb025615932a1e7cb09cfd1249d584605f9030a8574d44a15560f880658361dc839cac174d5c7c2560989d613b416e56078f5e2652b02c5f924c5580e43f8994ac03263c1348135232557fe45f8767116157f6a128f8aabf73bd43d6876d2b6157e61359038abef253492c55f59e3e3c5c33b55f38ece4f747c555f1928257b2af7c24f03b157b634b9522abd751047c3534786f20dec7c25345a68a4d1c1bc8f84abd31494ab055e7849a0762a20cef71de61a4ca205031907a40c2af2c0bb017a3e12af1d2cb2621578680a900d2222502c5e055bbab76264c9038990abbf046c81a55dd907a2642aedd5a9206a264c4c888572bb320f441655d7931a48944dd90ea9cf739ec73f81d8abab3514ae9d4b31aae43829c5ce511c92263c8aa8091271557465e981c117a9573e08385d1131943764c6804d21b957367438e8d03b1572e7418e8903b157267288e49131e09ac8ab55c78b42286c2d154198cfe5062ae2c6310e2256f438155c38e521c0aae0c7a128f60b92adfd337107a2644150927aab7b1a943518f86a7cb39447278e4922aa4f92addcd3b069e34f2adccb5316a2041ca43898cab6f56a44138857132556d64a49258ab671e5cab755b1a3021d5c94a55af99d228046755331a6625172ad6c24d03b556ae41395a98f8e264aad3c79d1f9d44be3c7912eab4b45346d395a39b26365aad0c04d248d567e45383d2ab3b15fc2be9112a477263442d923aab37190c44188dcab33216cacbc83d106556560ce89b90335)) (q (ReplayFast.packedGroup 6 0xb6abbdc1272ddd452e46e8797229556bead78cd4aef3264c700896d1c055dde67f95a91a014bc65f48bf325e147ee60e91faaeeb265443f9252a6cb118c4ca847926ca299492557738b4228742d25771843208547c45755823a4d4ab9ac9910f5620f4941549f931e303c60d949eae532654b9492a2ae970e744ef8398a8b72fe4979910f25ee3f6497e930321c64c1c975931317e6301460d8c31188a40aca598ce119ee342c68e8d331a9258847d9931525ca42cca2d90d325ce44846dd8dab2a6a4b8c6c995d311ea3514b418d2f17e23464ba597351a114c8e03f9212aea700ec18495409e5300ec8ae4f3f85424d1c72a82dcaed33d8cbb48f3f1e514676a9a8daaaebb1e4c3cc8f869e7f3cfc48694249e533ca4b9b975d132a3d8c8ce8f292eba26547828f0107f20dccba9975d121a50943088f630a564c8aba9c99113261d9ca8b9367119e5d7a8ced19d2ea6545c3b38992aea73c147809367119e0fe4ba94ff7807e0b72991c6b10d664c8c78289930ece1eac7fb4f299ec63ca4bb49754aabb0d5caae4f29921a2374b9b8f63121a509479f863f13261d9c79492949f5723ec7d5576f8c764882bb6c26b2bca0902babc3572ead4de60b69378aed745cc7b6575d88125d72bb4c9930ece3ca2bb3c83d0fd55d9696c91ceaec73d8c4c987672a2e4a2c4269116aebb5d74a8b8767132554f67c480392a795d76bae924d08ca3c147809367119e5d8c150812707255d8ebae8f632e6e4412bafc2a12ebd5d8613595e527455d7e231839caebb1f0c4c9575b807e1672bacc2a105c95d5e01c82e6aa9f15a43cc954eaeab2434b188f3f28493db68aa8f89010607727b0cf611eda545aba9c46305420dcc1ce575185420e4aba7cfbd29be56e4af0574d9c924552ba5cbf9221e3004abc574988ca076aba3c26b02d2094c058849b048d51be093946e9edf0dcc23293e69ec73d8c7b79516a8df097ca37574593261d9ca8b8f6f22155d0e42e93b6a51b264c88a8a5925194a567c3956525293fde8858ff722295d06b1888dcae7f449cac2573d9f7a263459d948720295cee8aa9192a03b40747decb1116263ef405f898cae73300c60b96e6ae6f3d7c7b49516ae6b3104679902928195cce41c8fb5255d5cc63d58992ae5f52cc670572d8f8e435a9f3c3fb27cd3ca67948f2522295cae3c587911f0d5ca6505918cae4f1a6434d8f86a51340bc107947aa33b26448ce8a552511407680e9013290e2cf2b92c47507f6049cb7b922707355c8e0ba9376aa432644882952122c15c86486886d11c55c7e13186f92ca55c763219262ae3722cc52488b49f8326342798fb7208a3e1c29c8fc0a71f263c399938e9f9709347e5543585460a84a1a5719853a47a44ef839cae2f03ec08395c6ae2b168c2d095c7007e098c0ca571385424d2417582daa33733a48cd8cea9cc340a46168c409cd739ac7309246ae230934122570f86da479a801c83d20054b8630888b8a38f093409392c71cce066cabe8ea122ce53147c45435a86a26429e5c11d07293a1e94b8e8724e9400e29587eaae1326442959708a58304e496050e1a5da438480193cb238e4b846ac5029a5da40a2a2ed2ed28b9473e97691cea0574bb481552fba5da4bea7ecd2ed1fb15c3623a81270726281c1ca570b88c60db41ce5709932225048ad5707926250e2accc55f2b315c1623c924cae0718ec3968670ae03489c1fc83f0a41f368c9718dab241e4c6c6cb93b91b2645346dd56ff932641447f656b99082449cb5c8828adfb093cb2956fb88be3e92a42c49b2909560e4899582aa471f0ca9156f999c6519a9e9c98d009a4f4ab7bc127049a01f40ea56f5932a1f0c92756f38aba1c34381560590f25812b78c125077e0e6a9fccc3123f648249fc56ef88ea0752b76c40b111e22141ca56eba66e0d5c41496e98f6e2642b46c99312d614ecb4653c98c0e1a1433a5485a90a27349e44f4b931e3d2c51493f6adcf443c61656e5915a29744574f2b9326203c7959256a7fb4bb46d18fdd185a31048148cc919ba33cc6848d191a5e3514ae992e31b564c6c81392d9239e4b44995932d266236646d393fca83b1ccc30886dca7fb36f489090f321664ff4869921d1ffa4cce6db8db9229a364c999569f9b6636d4468969e9f7733a46758fbb28395b8e49e94e6adc302c4a408241131e47643088674aa6354c44c856df8cfa1a0482956dd9f363e2ab6dc69d29995b6603f80d2adaf263c135925f1d2e470ab6ac9932096599c29a905aa00f401c1fc96d2ad9b08040ed56d39d3e0e72a98d53120994f9603f93e4accb13dcb3256699322202cb344e93a6ce1d9c45b569d9de63bdc31285f70c165a72b65c24d2af95b3e744925eab930244ae44eb38c26498275bc20503fe267ab5bc9932d6e1e5c7f54eaf8122575ab5bc99312be21fc21c87c7063e26447c996d1131a5adc2b595490f3e42b4497893d1d5d5adeb5b898f04d63e4c75b831f1322264c3e38449088621fc4af8eb31d6210e4b67879f2d963a4cb6096d32d9a06bc867961127855b4e7598eb11d6e0c7c4c987c70872110cb5b89911f26112443f895f2d9e1e7cb658e93131e09acb698eb31d623adc18f89930f8e10e422196b713223e4c224887f12be5b3c3cf96cb1d265b04486898f04d659cc9d191e1049a584406f965310aa) (q (ReplayFast.packedGroup 6 0x49ae181926ab12b3afc7c45893b07e36d2c48c1d713b20762c47c11b30e162368888c02addb5bb4470588b914622848ad5889a222409ac43cf5d11b96216abd8c2d2222524ca6f5883824e11941c95231a4622652c40d21d21a561fea4e88e4b0fb50e42d151a19f724682c3dcfa9242561e68139764b0ef33ccbe58d18b0eb3b3c769819aa8cb5194be55873a7b657f2c38c24d02ba5652c37d2872a973e6caa5586d90524abc4c6964b227561ae5e98bd529be3e5cbf45869af3a4d1ac25cc41309555ee601957aaf3b0934a61557b981a55ec60b979cb0cf365cc32cd2f2ba9618e4b0965930c324f4497585f988240a2c2ed1111806305ac2dc07524dd61668aa81deb0af00ec18482e0b0ab5524957964b20ea2632c29c99510fe2584b2c9194b0a3102c472584f8222267a86fc88510fe437ac26c46d040a4b1a8e9c86d23a5612e8149849a81e5f2ac23c2e513720b8ac22c8f1293a43444ac88b4b08711940938409268e0e5296bd2d7239d57f6a0395fcb083221443693b988125ea29ded3152a6a4ef49dc53b792ce4edac1fc3cf07a23e22c1ec25d032d5a4eb498f8709f24022b56c9412d594ca60199328b077214c3cb8830a2e3097c17982f5205e43940659170b07302c41279236ac871834b2154f188ca53c2c1bc8390f1a20cac1ac94d128e2682c06c99309e616dc2dc980ca68314e49a0550b90fe257ca85583388b64a929f5c6e327d54cae968932ab0631d4ca7f4f5f8eda3ee2c17d82f131d3da67b48f5f116560be8538535305b25acaf99670b0571a4c34a8f86b0533bf44c9904b0a6643a2a95d52b1319609e3c688e8b04b183482f580f8ece603ac11c72f24a160867cd917eb03f02447c4581d8c26464ac0dc11f24f96066b189548b02f42b4a4d53698d4e4da2c0ac60b24c5604e0489115101e540a7a1cfe71f1613cc7a1581193421c84bd2580f919e22bac06d04b20b5442e3b3910aafef1a94bfb580b8c0e2344b8d58098e4e1c0ac03c7230e6a4f02c02cf912c614a4e4679292b00758c43fb968ea78715ac2af93c313195fce5e097f2b0033c6c2d057ff8d4e093411f57fda04e4b62bfdceb724c1503e66a8cc12416503ab02c6370c165812bfcc83d0b394cf68b5933cafef14ecb4757f3a5b65fcabfad04b0a52458299ec75710ee4cf29fac757267951868e89460adc71ebcb7151c1a7ee4704a1293f523f15fce88894511f79519666a8ccb19ba5192bf8c86324a151e63d59478afdf434445b5433a86250ca865c52321955fb693e81e103b559a6b349530afd71d5c8ad57e98d121a347c557e784c61c44bd0528798465dc461252b9a5724a1c98f827aa47b45fc8af84f3144e48f2bf2d63110ae20cabf1c96b1fd93c76bf085a31e2a3c7433857e19e2e3c7c33857b1826649a2be1c1272f8556663cb9598aee75dccbd885a0afbf1c6c38a89a0a84711f4a1157dd8496099412157db9e2e166abecc8c9119a26829aed35d1f0d563e2b2958eafaf346c69757d585e60bd48178f971cfa4764af957d38eae55b2be8c8cf1f1559be27d966ea667368c6d39332af5b09341f297ad07d2594c4c6963d13255f3e97390d2af9b20f43d59776a397265422c847d2549578622c845d133d516e23c894f07295dde2af8857105d58f63d588572c795eb62b597acaf8711e449e8394af5b5eb4be187af13255de6bbc977717d2516aba7cbe92e9d483ebbc920ea7fb5de4bbb93fc9f7b2fa47de95e0a1c35ddc5f48fbd21c15176bbb8fbd17d25172a31d77928c54ee6bbc93b8a6575ddc99552d59f7a2fa496a5305aeee4c12871d77721c53eb67de8faca5db5ddc7de8be925da472a810cfbd17d24082969cfbd17d24b4a96fd77717d23ef497692dea5b73ef496d52d79f7a2fa496b54b59f7a2fa4a5a500d9f7a2fa480650159f7a4052809cfbd202544465f49110a59f2fa47de92cea5e72fa497952ef97d24bbc5fa8c0aa1675de485950d3aef2434abe5d7771a115f265f48bf2af8f2fa45f857c5aeee342abe1d7ad024e0f8c1eb95490f3a1e7c46c90ad2f8242b41ca96e313255f0623c846524915efe1728e691d924552badc03f0cb20652828d0512eb60b92828c84509de1672a3cc79728f14ac60938465073d5ece295870d2f663c6c2ce57b38e1a48bcbd992b0af5b5eb43d58992a6bb444c30788acaf5b5eb41f183d707ce0fa41f2890d13265ee441e856b0f3e23643c6882d28a62654881812708ca5ea49ae905124860e7c3f78a112d36184c306927d1f0e148c8b0903506564d62badd4292eb55ef63038f4f2e355eee30388c12e355eb6bd697b8a7631b849d857b9907a15ac41457b7806a4ca2bdac091248d5ece01f97b1a8520b72bd7c11d24f95eb677c8efb2c615eae4b59670a6bb2654881812708ca4d744b6839f118622dabd4c12708ca0e52bd3c12d24f951e641e856b28f15e962b587029daf0e5476b8398a8c35de49749460af47443c60657a18242565475081daaf3f3e744cf579d985e2fe48135509881623d4a84579b90b65e663cb882aaf2f08444cf579590fe4882812d02520515e4e309866caf2300f4bc5523190fe48c2bc7c40b11bd5e364ff82daaf170474bc4c40903295bbe08f96eeaf0f23cc43a88deaf0b3b2c7528f88af071ca4348936aaf033a2c736957eaeff40bc9b6577d8812) (ReplayFast.packedGroup 6 0x330461c8baf203e4c4c97897c9164e4074b4197c7180e4be47ec92fd1fda3354905930317824b744ca963d167a62bc60191fb188a40aca598ce119ee5f149829307121a22b43b68fdb1aa21244771883d2e3664a49078def1b46370c414903120661e8442688550fee64ccb1a8d931fae578c94f993b13262434a1288ad0eda1fdc41e884d2e3614ac42a993308124a7c3f787a1325a563c39186c92c623ee4931959302523d247ba8f6908c60e4c1e888cd2faa414c170871b20a164b6ac796311f721a4c9ee992cb277303cb9c8c412052503cbe58d1f1a663524b1095351b564c6c97290b3203640b486992e7224236ec6d983d1079e3e249128105020643eac53c24d261e10242328127298655f41c99843241a0f3c7c78f89314e5612c9fd939131e25ac4ca9939131e64fcc9c898f115a1db4ac78fb932764e8ac9fc24d047e090432091d927ba57f429a8fd50de662da801c94f200564f641698e92add64ee45691d92c6a4f74a0385350fee599ac9cc26b274564deac79616b25f214c3cb956eb0d72c9c6d192071b86503cbe58d1f1a663524b108fb330d614ac41e992f112e2024ac988e731d264cac35cd932a6a518c6d58d972636574c9728d45216634bc80d8d1b205a4cac86991cf25ce44846dd8db330160f3c46791b730d664d2c74c5652c614c3eb23889711ca62c43208f8f2f6e64aac9ad021221e4b62c33cd1b30cd4a7e4c7958f2c623ee4349929f0d7e498a907ccc118722ebc80f931325e25f24593901d2d065f1c60392f91fb24bf45e092dd1bde26546d192071b86592c05e80bb1aa258f441e8b3d105a62bc4298c0319aa47ec9058c45260640aca598ce119ee5f1498293073262184c3068611131e303cb9c8c412052503cbe58d1f1a663524b108fb3241e08d4c9a882912da22a43f896311b6a148c98a92e52166406c81690d325ce44846dd8dab2a6a364cc759161063e5942c9ad2071a3e34cc6a48d512c423eccb25883d105a214c05d80bd1bde30e46d18dc3046a20a4b188523326a2fe4c95910f204e36d496c9315239e4b9499590b31a364c3a907c83d105a214c6a88def1872481c6e1920f2ba635146978d1b2656473cbfe92071aa2370c6f7920f2ba635146978d191a1e2654b178463248640d40b198e8b26b20f4b2588290f4220b405d80bd1bde26546d18dc3325636d445b93150fde4b94859901b205a434c97391211b7636aca9a8d932c5e63ac8b0831f278d64ceb1b88f10e3657dabfecbf9221e5ff2c98d71b017602f4c95592f8a56253c44d9766b25b4ec436e592b932a610c4619347314564a64c9963d1319649e4c6855f324e14e4bf25927931a215c87490cd101645fac92c8390f1a20c2c91c939249944a63c688572251648642b94431059647e3c698c328fe3fec2b28fb9222660c2bf2c83d0abe5f92c8ecf851d6a40bc8fb591ba24263f2c8cd9112145645e43f963f32225614c3184092f51645603c9346a0032434c4e82e11da23b34213835f200210a2c89c79d2bf54c967dc8409007a3fec3d0879f2c620b74889959306ae3da6b8d8f75081220f42959735252225347b4932511fd64464b5876d110259c2c87c98f12d614f439986111eed64360cd89b30331642eb4197c6b21333d4be559079b2e4b8ca3155e1a76a5782c82d587246d5e4612981632f21640e2be9630b01318ecc045901b1de30b2a56c8f70e3652b28f4d4df02fa47a2af0d5e131ed63fe5a9810d16a14c3e697901b1a8a40b4ae990d325c64c3ac7ed0f31ffa42cc90e901b21a640b2c7dd02f23ed63e63cf879d2c2d626677b9898b1ef0e744ed8396af6f02f4bdb58f5906a213c418515b88f2118c8ad58f384e2091ac78c1b724c9613e5a8810f309d3c5eb478f86a383263c31d87270c22470278fcf1f1e2e19bac77d209181d63b627d9112b1a7634c8e751b39b6636d487783d1079e46cac75c0bb017a5794c74c11d2d09639eac3823eb1cb00ecbbe58e3a2be3e2ac70c15b2ea9637e13b9244b1bb00d417056e7adce263ac6dc3cf073963663cb98b2b07b06d4c1e58d7a5c636aac6ac03f0b39634ec4492d89ff720f446e882928fe1594889574f8732282c1c958af964e2ebcc5791111f365d3a995ccc119aa482c99554d989ea53627b4cf691ff56006c00859cb1a32344a8154a9816252a2c67d4b1203a4ecc59351d7a2ca475ac66ccdd3141619ec339462b19709acb8858c984ce091ac63d57b221e30b2c62c43703a9630e41c878d10515e2601e9788b183102cba558bf9f72487ac5ec409298162ee622902ab1730db48b392b0b16f049cba44e6f9cde55fac5acbdd2f8d6276c4e82dcb167238452f88dca26f070c89b58b1a3023ee447258af964e2ebc8888fbd27c646dac56c163258162ae18194d2b15311e41c958a78f42615aa55c11b2955629620491c6a40348045ea58a388124ac2c50ccf32f95627e01e95429ddf01fc81751c98de64a6a98ec99510fe487c32091d71d535924a38509b9dc6265443f825f121a5b24a38878d131a59248e9909b11ba102c32081271cce066c122907529523b4c7548427131e10a498e90192d5a258430891c9094211e445a849d258e0e4cabe920d079e3bbcbb8821cb13b0ba416d4fe59fca4d9ac4dc3131d6d485ea3d9216b1331594aa35217a42e611ac4bc0b12951))))) (q (q (q (ReplayFast.packedGroup 6 0x300c8fd8fdd318e311c81594b3188240a466496f92f8a4c14983940f2f96347c6998d491aa258847d9898d049a21fc6e193fd2be234944c99207121a5b84c8f883d2106482c61c8baf203e4c4c97897c917f2301497c8fd919824bf466a9303164e4074b4197c717824b74b1e8b3d315e300c8fd8fdd318e311c81594b3188240a466496f92f8a4c14983940f2f96347c6998d491aa258847d9824d10fe591c4af8da31b863b8c2238491322e4ee44c78c0f127a4534bdd943d221e409c98a976925b246dc8e7932b1a3634bc6a295d325c636ac6dd912121e642cc80d902d21a648747fe8db71b4e36649988127081262dcc51984d265a4bb4c6281ff1186343c5ea83312e3622dc330865f2b821db489391a0a7fb594c3208167081223743d0985727fa093443f895f0c22618cb2c99172e36610c8f2844b024e62dc05d919107263a94a9753fd931e303c88793fd1a1e45cc234968b0606611c170833103060752bebcded236246546c999192a6a263c6079463221e409c6cb92d92ba6473c6a2932b2fad57c6b70887f2c8e264c4af890d128257c4926892f0d421a7cb5d96310eda57ec45688b70c0e184c4c7895f3032649cb24993904d610fc22384372346470cc0998f6a41f3ee4122853b2c695b86b708993121a647aa54c463206a58729f9c46527e5472629a91c89e471e34c1880b104a6630c91096472b0a19047938f23295209148ec90a6ae575cacc188f86a9a34d1cbd4593d901e4a42c94d1111fb95b864ca9841132a5b84308898f0c1a184cc94803d04a6264c486993d016252041358ee309220914320840911ba1e843ce82e105ba3b4417982f5107e648473e8fdf205e534423e820b24b55b8648689932e3664a401e8253327a02c4b709929327a02c4907803d121a6034bf1826b2952190420488dd0f420b8416e82f305ea39f48b857e3998230e45d7901f26265f249078bf9180a64a4c9e980d167a404cb4197c7180247ec622902b29662f0496e8d5125e24be47ec92fd121a264cb8d803d1bde34949038dc3131e3034bf18c1719aa482c9818ce119ee5f149829307320e64a401e80b12d46264c4c7896b2ce264444ca964704a619047dc82451f1e14ec8ec826730863f5485388bd11763c9c79093b709223b8c01e8993121a1fbc78f989d08163b3c47387a11046485c8b0845b04360214af753b7a76e413c375812728bd641e472840911ba62743d0835705c2343c1819907310a612ab70d48127224e8c4c788e52dc247644b5840b1eea3d349ed982d2daa627429a883f06ae3f549f48f7d1eaa3dfc8294f1f907e0d5c8b0580dac8e00f44c9890d10ae6034a5486410812627441f882d0b6a16cc336580db052215c4c7938f12d66444399853d253643a4bde904b305a603478f8f270b8d483e4868993325200f4907896b131e64f405894a90c82237420487a105c20b7417982f5327d483e4868993325200f490780b12b1e52a432088dd08121e84c4e82e105e60bd4c9f558fb252483c058898f13262434456876d2c8e00f4ac79937264a561420487f50f4247dcc4e8f7705e60bd406690e6b27b264cb1e898cb20f347c6998d49320d60a67819828b27f58f406690e4a41f264cb1e898cb20f588468c8fb31a5e225c6a28d932ba6641ac94ccc11bde34945e08c391b46264c9038baf203e4c4cbe492f1121a370c593901d2d064b74be38c0725f23f6497e9929241e64fc3068611131e303ca4f826b188a3544b1e992f205620f459e8cd5296662bc9058ce12e724c0c67b8c412f8a40a4982940f260e5f2c68f8d331a9258847d9993d2ef21fc44548db5262a4b94859901b205a434c97391211b7636aca9a92e31b26574c6a28d2f1a364cac8e797fd114623943209710affb400cbfe5779a40e35449058cd52c7a2cf43088c0f131e1834593901d198237bc4ca8c391b46370cbbc8855240e503cbe58d1f1a663524b108fb30c22303c4c78c391b46370c295986b1b6a22dc98a87ef25ca42cc80d902d21a64b9c8908dbb1b5654d46c9894f2ece228c47286412e215de6b88864102c6059c4728ffb0f4258c47c7992b2b0e36d445b97791fb6343c81a9347250964fe48689931a4a64a4907993f121a264cb8d8d253252483c4ca98a712da25ac4c7826b2e2219040b38ffb081264ac3d0879d0126615c9879157079e620ac53c99513262434b8d9929115a1db4c538d251326481c6608c39175e407c98992f12f922c9c80e96832f8e301c97c8fd925fa3fb466a920b26062f0496e89952c7a2cf4c578c0323f6311481594b319c233dcbe29305260e2434456876d284a3544b23971b325237bc6d18dc31fae15947dc958511ca10243d0882530ae408498d8f871f72585c349926302523d24b6a8efd049a4ee4be094c3088a0e4cc219503012601d4b13531b981e5ce46209029281e5f2c68f8d331a9258847d988971b2654d4a318dab1b2e4c6cae992e51a8a42cc697901b1a3640b499590d3239e4b9c8908dbb1b6646ccc0593fb236e64d2810cf871f723494660901f26264bc4be48c0725f23f6497e8cd524164c0c60191fb188a40aca598ce119ee5f1498293071b86263c606957b2412585c3498c411b26498c81495e31e92503cb6a91b72f964fec68f90211a664b646a491cf2c424caca9a98669faf14ac6928993240e) (ReplayFast.packedGroup 6 0x4b2603e92c8a74f14ec9d3585b811e616ac9fc15f02b63e12a5ad4b5239d621e1e583c91f11624ec498db2b13b211cafb55cf931a573cbda52638fee498aa76c79711b93cce79981a9024e61c292dd1c31cfe496ac11c96530453cce9558993121a18ec799899512be21fc8ca94ed11b93cce955856b30823ccc204803d313a20fc414890d13264aac799803d313a621c41f882d10ae1e8417082f5131a433c058993eb10f263c4b598869e674aac31d8993121a3ccc4ca895f10fe465446e86ad0d5e58c2828d05105c15ce66169024b2036404b9c52638ff222dac4dd89b22a947066928d2ea05342b4b714f33a55615acc208f32a47b2634780923ca5ab4b548144f33a55618ec4c9890d2f7223943ce879f20623ccc4b6895f0fe21fe48e0816302ce089411c92632e4e049cb948465210e075473a9346a4c75a3c7c3860d2e36498c09488952e5240d47b4984308ca600a8e0d2ab132658f48e0890d2f721e743cf8f3312be25b44c6826b081220f481987a12f6e64bc37e86f9049a3b8c11d80bb268e421a771c2471dc61244c26803f22623e1c8d0860d2ce65c6c9228093325564be4c9963d131a4aacbdb90311e661fe44b6890d2f721e743cf992f0c7623948e0968f1f0e3e44306971b24c604a444a824d30ea02ecc21587584d6243412398751dc6109c2169843263e465ac01ce7503a9465e04991969e674aac4c9963d23822434bdc879d0f3e40c44c6826b0c7620f481988e51e66059c112823730061bf4b9397e1112e049c23288a3114222dc0ea87ef1f525d9abf0d8431f1e024cbf091a0b0071e8431d840930ae20f44c690330f3e1e744869803310600fc170830305ea39f49228f8920ee024cb478f870c1a498c094889503263a8c9a383989e673ccc95589932c7a470448697b90f3a1e7c818863b131a2394bdb8e89215a093491b80bb308664acb8d88b7024e4d1c45188a10c261fbc93e908322093a26126890d13264aacbdc879d0f3e40c4c9787a10c761024c2b91c12c7a2634135883d20662394c41803f05c2536c18182f5205e024492395cf1d123a0c91795e724be64cc2308ee720015f86b3992449e6747044c9963d131a09ac955863b081220f481990312f721e7c3ce87a1121a23947718239045608ec248984d007e620c37e86f91e6644c42cf8f872fc21834afe5883907a544c3cf879d0c76600c7ba98830b3a44c47d48f870c1a498c094846503a9620e42a884d0e261c248689053119a620ac01d71b116e1834c01584da0025504a6d82f51cfa40bac97c63b12d61c9c30896712b7a19d4a0395f30fee1c0c36e8f730e261c243789052a38324344c992ab0c76263c39393dd12d65ee42b58f5d0f3e5fdc88991c0b10f18ec4c7872727ba621c8e0537390724e2e42b882ca107118c81a9242b0db11e4c7b56e188ca4d1c92152aba5565b843c68845049a61b2978c98d0a7a25aca189241251e4d9cb8d88b70c1264c63b3917ea5574aac01e82532dc264c4134815d13264ecc122898d2c92215c416933708126272c99d17308d25a2a955d6e1326209a40ae89932c7a20f44c692ab132658f44c6883d2dc264c4134815d121a64cc4af887f25e2420c4de97b7049a5c44af8986d2c9202ec21f84470f4240cc8ac938b205e0bfc7ed88ad116e184c8d18f47222a4dcc8258f952c5d64cec209931132658f44c6883d2dc209a40ae9933049a5c44af880bd017658447718491325e61b486787a1137a62dcc268409268e080410181ff28f6615cc4a92b0a55726544af887f210646c49268479128226f420492c7255608041019155049a5c44093902f30aa59241c987a12066618e75f82feb12b625417f5933adc264c4134815d32665c42baac5650ad23e1ac99c9932c7a263405d96e102ba5edcc999842ac5f40bc7c482a505fd64ce4c9883d2c9220a43d0963d131a584442a884d01765b840ae97b70a5664c448699332e36184cb17975531d6618c45b896d0fe2458481a9650b0c71fbc9e3903522c164c6b708993131e64c4978c24d02ba58f441e898d2f6e4bc441e824d10fe61b489d98630176610a978d85330a93c367868f86ab67214cad95931932a61044c789932c7a2634b70890d3262093489d55f1849a090ac98d63d131a1844c98583790ae60dac16d40730594b3630692ccadc35b8443f899312be2434b2395f1049a4bc4c8e92f12dc221fc4c9991f2d923c8c4c6591fa5e20934b70887f1326257c486991f01624e44978991f007a57c4b70887f2c8e264c4af890d1dc6111c21b8491277224f4a1e9919131e625c20496a70c8223743d091f705ba3b44766902f1d6e0484ad65391a9024e44831898f11ba4764b2c9407305d64768d89195249a646423c8127258e263c0ea957d040201e4c8e909b263964762049791317a64741ca591f932658f44c652f198722ebc80f931325e25f24af88bf9180a4be47ec96e110fe591c6a8899312be34945e09207121a370c593991f107a58f480e8cc121062cf4b4192dd25fa3354c5797c724164c0c6018fdd318e47ec6238c41205640a4a59940f19925f2cb7c97c5260a347c9838d331a9258847d997d71a4a264c903890d2dc2647c41e9083241630e45d7901f26264bc4be495f117f2301497c8fd919824bf466a9303164e4074b4197c717824b74b1e8b3d315e)) (q (ReplayFast.packedGroup 6 0x3aec821595d823e4512cadc839225e4abacacc17506e6107424d83f907e1655e75f96c0aa3326348218f89011e575ab69d6d307293aee75d95189d473a8c74c81b0b2ab415cb58595385f63aee75d82f6b2a3257c4c9594f86c64392777c1251ddd5e0e2bb9782b29b215c79c594ba1c64c1aca4c5232b8d651e1fa830723ed650e4c7847d328565168678fb0b287081492f57fd86060c24bfe4f39a51e3ce2ca0c96528715f561b18eb6b25b4d340d8593ba87e3e12944d6b728555ff6bfe9288a53f3f6c76c57cb90e25f2a885c9932096442c7c5551b931e56f4a8d5867854e3e228bbd47b22ee0b92953d155254e3e22a81c1e703b5530e4af9194acf71c44b3d5629932a1a9cb1450218402408298dc04705f54086101953c9faf433c85e517d932a1ebc8be4fed933e3adc12d81d8ad0b04640959684a61f42dc6db58a790b65d747d855e98afa57a2c35c8570aee48b27a6c1771e995ff610b82131f113a264c682ed1d1240ba973c13103615de629e904b0ece25ac4034f4f9d723b0417e52a780fe4a9a7a3cf471e9e4a6a873c53924a93f9645d88bd1fc94c967ed876f05f964de09d91c2ab1f04947c45579980255e4c2f4f7f87fe47727aad1fd245662d27bed05729fd5bfe24d80b12dfd3abe4c680fb1d5d612e100984aa7d3215cb334f4d82e23e12c25c12522895bfe0ba8271201d3c9e79396feb10b492c5329248aee330b481556dd8dde5b74bb8588796a62d440869886a09f221446e5887ab72621cc274ecf916e28dc459592b931e25acc954f1f9f9e63629dbd5cd1f113c864ca86a712c25dd27eaccf72f894aaebd692aaad47404c8498b3ca6bf092c9af5813849a604ab76d6ed11b9641e24d87b7132945c643f90a8afc7097ca8858ed8f2e63b4ac153a1931e18449ed91f927424a82c06d1b10f56264aa44c0bb274542a64c789610c2242a4a4493db27433cbc9d05813824e066ac93d3ed2d07524c90058dd858e6372aa5d3f92a964fecc5a554b9862552cb4155fb8a7a495ac66ccd524166332a97c7270c764bb2928c85512d21cd492853a1916a50949d08f8aa4770934b2953d9a7b248eac57c98d167a62ba816c3fb024e11d41cf568398624fe4a499682a16742cc81651918f1a2382ae0d257148e4452976c70d2f4960de2bb9836b09f613c5a9521da3b24782c77d02531de4b5291eceff24793ffe6a28ffeb1e702c4c7950d3ac9a338296ccd471ffd46c6bd691b0aed359cc822591786a63ada9ebc61127b660bc4ac95fc9f8f1c9c31c84f71f8d4dee9bd93d6a1b328a486c53fd8c0a4a82c9ec529327960be30893db0cea60bc7c558af981a263c5fc8bc1175e2c9c80e92dd315d46e612681d4b15f62bc81391b8afaf05a47e589d12be15be6a6d8f88af971d5ca7f50818e5a263c840861127b6258429895fca63b093498e50118c225092811d023202140063089000a81f181c4575683a9be62d298ed5e5246d426e4c697bb10ae5c6c91e939f26cd4bc64c6885725e160be342868713415cae5069242a3735d948dc94932e562d4c5a891b7021a3e6c94353f590ee4fd2c79c25302ba63caad6d01325b93b3667b97c89da3349499656a7812649baa41c15d290564668099391ac7a2cf2791c469010a0762c19c47b3065647e43c86a30be61804b8e591d82ba57c2c2ac3e5236162566cc8da71b7a448487990b3205a62047fe90b71b6d40064b5876f2dc951cea3981d49dcf011493258c797f230047ee98c6abcf097c0e99510a45f34d46a458fd9b6e63f2a5acbf925a65d94bd194b49d130244a95588390ae15dc416589b9d6e0c64c4d5289a5120834a3d533d8c864cf47e757979e063bf4a9857f78ac65fda8dfcc23184a46fcbcb576786da4ee2b95cbaf2eca52d49f69201a4022f4aa55c163295561b6ac38244a60b258ca1e57e997a65fa45ea5523acb2548a80bd5e52c7a2632b42ce432d09526677a8efb29314da63889368aad73bd477c956ab1333bc4c4c569d9df61aa4b4e52bd86e24af297dd2fb202d3f667ec9016a5fb4bec97e501b9fb24bf2859d0b32035408e8599022af8b5f14982557baf8a347abe4d7c51a393efe7df97c8a6274c4cbe4502b988e40aabe3cbdf2f8d4fae9f5898eb0eb02c4c3a4f339e662652841d08313295946b288994a89358c4a245923b2462652accc7b72b314fd63d693f4a78759249e1575b881e5d6ab7fc4832dfd53ee42990cf10ae53ec17d56db8aee5b6ab2ecef12cb956c677a95b0ab033bc4ac0542b9c8250aac4ec71b313963861bd98e0ac0b1a4cb025329815e4ca2ba6ce512e995d0e39e9742ad53102cb5450f78d4621cc30790f69feb59cc7fa4ff982523fe2c80d9012af53c9e77b8ef322255e1674697849e233c4479351b193264aac1d683a1314626544af887f249a46c4c3657b782ce5eda799c469206a4aa2955c993121a4aac799972b2ecd473e01b80fd036e010c9325935b26a473ab95c78d2b3a15fc2be959b2e555d9ec618f32afc31c9c9df5197a68e420a98fc98f0d4a14ec39390a6aa2b263407e9514b0eb094cc8251d589e64752c95c60f2a3544c603c81d4b09b01e48a7582d92d660b2becd7d91b693b8e022810d1fbd546e4c7853d2a354346301971b1e925c728a8d15124fe4342c97c4652485600e7c28f69854a4a12993d3271205) (ReplayFast.packedGroup 6 0x912768d5d31da2351a785c53d1e156856b2487010489631ec6389eb312d61864b19860a7eb1e549fa572b932a5cac8c658618f5e21d4c3059cf9f12459cce75a138c7665fad08c62b32fd683e06080c5252d6836b7288af119a0e6ad05c24d048d440e7989102b4133b0c7658392b40f09dc02681b0b40b4e947c35a03807e1692d00c25f2821643609181b3321967fe4ca90972309671623a99c4b2cf5bc44fc9966b3fb1a9cc04592fb25e2652798c96d13253cee79d8f31253567ee88793ed131d4a8e23292c69efb26342af88572199479623291e513293fde1628ff6b39766ccce54fbf9f7e2f4c989901f175e27b45ea52cf9322264c3d98322a223102c47f5177858a45dac22ca5f30894b4e9699110b30f3bcccc34e8985e23a22bf2c7ab2fc9632612498c8ad273f3cb4953ef9dee4fba806d00d259d49b6720926cb2ab3bcccaa57e78e1a5f9acced00d33395b86b7089949df33be47be53058f864c12c8dc69d29494df6778937c9f570dcc442890d1f55669e43899a6b30305a4cc05947858a651acb1c55d32c55a1671f96849eff0b147bf53a78f624e9ac19d833132964f6c9e8990aa5f1a44a975823922a608ac4ad89532355e5e7829796b0631eb4c18550b8f5e542a86dc99521b64a8a929c99524a6296c92459f9925a26528a7c321229d518e3d09462a57f0b0c95f599f8c6a667a9e6c0ad279951663e89458a1b3263c86c92a0adbb1bccb6e543f859e50faa56c93b29595fde3d897f6a6831ec49a0556b8f9e55aa9ddd3bb1a753d567aa990aac5b58b44ca59f79c9a3924a6f59f59ca6393ca6f51a98c5646a2cf9c7d127495d4623c894123de264450397509f4f21744848fa6b3e3102ccc15421873650840cd56b3824e0934b5959ef932a25848de59eda6ce3e2ccf5c7672a2d67a609399e8b3bf00eccef596f8a3e65bacf4c40923d9679e23293f1049a540acf1d9e3132967961fc8e68b3c7428c85559c7b38e2642cf0d5cf307d65aecb58994afdb088411697ecb3bf0c249b659dd9f324472b83c9372e0d676e48688e4b3af675c4c859d991ea65fa945c2ff137a0c02c42d885132940f681e928aa23326441509118b3af11a44c88085252e49dca6a8ec3254d67569e390f4b3a704a42fc81daa8c336dc6f69460b3a3126c1b993989e1b01f40ea4f3d9e7a3c32ce7c29f31ed49a610081b324d167361b58f8922ce0a7c81653bb9a7a56ec9dd4e939e0a3c044868e92a47326348bf8f8b0a6648e2ce5c24d2ea65a2a8c5c98d09ee15cc8c554219cce50829a5c99105424d2ace4d5cd22dd671e14a9296a7df18049f759c58106075a9bec7911f9e4df2ce1c299072d60de3d59836b3833adc0ed59bf90fe66d2cdec57710b63ec2cddc90b2b3a53b2cc1d98311c158a6b148994b30b108c02699852d7d627e1ff989eae775cec4c7548d932a1f0cb14d62914c252328a7c07b229d518e7ed87a705ed5d661fc9758ab4737b4971917d2b46518a95fc2a9257d66e681797fd3123020cc4859b78f8a56cacdac90b0f2e5a1acd9c24d22e53b668678ed9137a0bfacd8c16f023e4d4a88fd0cf223e55bacd7c8f3231d66b6c5a922b321559b612784692cd966ae23494d4a1eb220c48690f4a53f495c94f9114b353204c40d89a0b2ff21b4cbf58e586126392cd3c75529fd51663559458b34b4cdc42082e4b3471dbc4c959a1921a21fca17599f8d5a411a837cf89053a41bacced2cf30bd43ae4c9885322014c3ec40991b266a4c3c7fe5529aa5243aaa7ec69d29f9666eb6082fb008a01247c48e5d854a3e12803c2a1200d45d68ba89929ccb399472e9246a0bb215c82e5051a3ee4142c4dc2010406626c18a831b1f116666b6199979f1240bc15396c0aa67020ca9998909e530ffc7248e4b1e5166560c19540a4670214a7c9232a37304a48dc599384be59b2cc8ce852a6553a63e194e8b27754ec9325233a46664ea9e6c08f2799663e1fd93caa67f24fc99f892ea2f73a1c8bd598d927e539e3e194e6b3171c8439791eab31309640ed59878c1a4dea8b4c12722d1646e6d18d991b4e4ccc6de991aad8f5b1c4ca598593fe0be283dd07b3307298c46f59818c8265fe48688e4a273094c89c597d910a2434b43597b8d266052936d4a324d954ce4c88e8d2a6649e29fccc01293e30749fc54d78f1a535ac36c25330d965e630986112385400648b9000b2ef14ac41e85a0a4f33a347429278b2eb264441e87ab2e6a1fbc416538b8abe4e2ac80c2a106815ec68b38f8922aa5ec2b49d16b2d254b3e80e92eb179262d460192cf32024442cb9c69b247d65c647a88deb1df2654232836d24854b4e96998eeafb35f646d958df931a024cc6f54f780f253da9f3c36b22ce4f9acb7c52f247d65b671e903500fa49baafdc99310ae57ea92ecea51d324972a70c9950d4e5382cb5c6a7249d409634e9890af4726543e19184a25321043e19128adeb26544af96f4a5ab265424d939cb18f093ca4055b5907656d2888d01d25d62f24c5a92dd2222631c5fc92d325aa5e8c812596987fe51529e2c9931e8a4f12cacc2c532b15b1e2419072b2b3264ccac856b132a55243db89950f3a5b1c8c25967824a0efc1cb5965b0964a9acb1c72d270965860928ea3072553de09394f6a987265482b94c2b2bf1eac4c9550d8f76543275dc98d1fbe))) (q (q (ReplayFast.packedGroup 6 0x10241508f91023a5ebc9e595652b2a0e7c30996752fce53f4b9392ed23ea6974436890d116945e67c290351f26490c7439179215a5404cc697a0a9fb21dc30994fd21b60e8cd2e96a4afcf3cc44af92a4ad4b1db4458591baf66264411d82372a1e08a4c8d899508c6490c4c995a93106215cc3588270f3a1e7ca0896a51322264c7c88f87272e3ea429096eead4b08ecbd989913236265423192432b52264cc41986b266e0c7c73c93591f0950467e682a1266e265423190db2e4e56f44c78481238a540c9cd8e5505ba4db42008305205e0494ce05503b036047ca815a3186ae00f49a4591baf662644c8d8475346208dca87822928225dec0938fa901060a8420496a52fce680ab52cfa90542102481799a52e29423e1fc841d07e15dd63e1938aa8432644235834b24f55dce9c589929f4f0b94a148fa6b407680cbb94fa785c200fc8fb859eb46368c420597b3132208ec11b82291f4e646cbbd8475024e3ea473992c728425dd415099e90df21a9c1cf88f5211e263ca1497beaeeb21fcbba977b0106049c23a840b05325a947b48395073e23cc90697531f115dd623a92c72ef6020c7d4812708165d4c15099e9073e23d4450920d2f3a5dd4497902f1f123e14b3598471f365ebca14917f33ce423c37b9388a843020c23a840b11f623cca10829f29795a96b5b96a49f4f68c4bd98991024e102c2e785cd12b6254ca4e91eca25759d4c235a318c7608a411d97b31322543c11b9a3122563f347d3887f2c9e1024150887f1efe4e541f8890d0836646c8408475205a4b1c9be97beac9f660c90c964f0f3a42b4cf4970729ce264a9bec3511d6d44aea6b88410f1a16b42d4912b224e4df47c38fcf1f6e4e64cc15a31b462605ca6b88410f1a16a4895912726fa3f3c8505817b46210244c882a130ae18ecc0b88752e19605ea89870d302d544e20482a12ef611d4093808334db459c1cf581791be593c3ce9816b4cf18c443f890d11d15ecebd9812734ce08a4232957d03aa076c7d4823734ce08a4d36898d0476544cd32898f34c220f405d80bd2a1e18ec8e59595301a63ac0d18f85131e1c9c232883d1f22606c30997492f16102401d803f2e2a1674afa971f2dba4a84798896125495eced32952f131d543688996b0b01b102414b98a3301a399c7c48ebf1d92543494251cb8e4e4e1435197498e4e20f438893850b3a1a9427296312a8d544ed32898f046e699c1149513023249f474b952f2e91544ed36898d34ca263cd3380bd01763e1414b82292a5e119490698a2a10f0fe4bd683f0b4cb264cd32950f34ce08cc1149a6d131a08ec3d598c3081258448678fe9017a69848438e47052e420ca89898d0f56630c204829730ae391c8e5883d0e1a14accbb97b320a211941818307254a6924241890d256268344c68e991fe65b8c7c44ff38c263a64c078f891fe63e5c0a08f8b216a602cacf940eb41b54bcd068f990246516c8265a0d9f120244b9d5513a5461194093992f040608040ea8eb1205e3ea4b6090510e2246c2843d50f046e08a43d584092f721e7c41e95632c2208ec80b98eb1f224b0408e86131f0e18ec48690872a265c9c95a975b25da1fe43fb8465313a1c844579a0d2dca0e6c4649052adc70134ae75087a546079c8435a65aa1e08dcd339a6d131a1eac204883d34ca049cb7182372582405cb5b92beadc7542c43f96e325464ee4cf4846504060a8c14b839b327a63acc688613121a5c6ad39c2931ed169c67988963254969be3d787b3325d4e264c786ef27116086c108f88b4db58f44c95a65b4ca5522c12c69911066092ab9c03b2ae569ae4ca887f2c5969a6abe9420b4cf26543db950f2a9269948c28992b4cb1abc3569630b4c369843d58992b4c71a6cb185a618162263441e98831325697e3048f38b37b1e5ccde57a782325e9ad2ec46323ce0a84461839ea0131e7c8045a5b86fa68c29ecc98d0e5a15dc9ec5a5987fe0b14ba9508988c660fcc6d908902463e22c6dc29f31b5695e15098e4af0f1e34bc35a55a7566052a5bc7a1296d45a614b9168b4a7047c232957cab7f04a42fa9788afaf126cbeb51e39ca2394c162902f054e1064b604f2fa5423cbc8fc55319e0a3bf4781847908ca11d4a9891e313293a0e1b693b507353a2e7458e83020e56fc2cf5a5189e619fc822540f91a2503ad27c881306169363c69a3eb497476413893dcb4933cc49525a478a6a203c4035a45a6263efc97598cf1781690e315990ab4831c2cace9808a4db02dc019926cb47f18c4cc1505d932614f44b5905cb47768f48ed9a3b0f3e660ad1ec8810f3a239ad1dd1db22262392d1cc9950902265424b92a4b46f263429e88570e5215dc92055c38d4e570ad1ac87f121a2392d19c62b121a23927d2c2571f49494e43a9252ab8357044c94f4ba23a3e549dd59258f566492875c99320961d943d590eab4630ffcd1850a7931e429c29a896b0c223d2c9ed8f8b26ce1d9c45c5a31858a514ad17c98f12d64e82d16c0853355494e49f9252b39f01dc047926ea287450cce75a2b849a091ad14c90d1159689e0d98123033d3f0e14f8fc324f568964ca846306da5b1aab3c993131e428c4b19566a8eb51d47c45a23921a3f9a878d4a321e1688620583f93305687e151993cb43b44949385a1b92162372d0cc95f2c5a29049275a17849e) (ReplayFast.packedGroup 6 0x4849a69870b3e306dcc3854ed9f9e53b2976c40b007a0b72ce3c991010a11a4ce34e9991e21c4c421893724b1506e48388eb11c93eee66a8fbb260544664ca86ad2de93ad6b1e938b13224cdcba98469326666cc75a59ff932a1abcbd154e1912a5c6a75ad78b29a547164c685cf10a24902c66ccc9319939e64158a5910513f36396923caa1f5594ad956398f2e58c4b1796389cb70a6cc2357f192ca1cc448497f0a4a7494c4ca58cdb19a3462bd9d7b31326396c4ca837906f657944c6963d2a1e52947e650658402419279fc9910542282c79f8e791ce64a5a7e6c991132a658cc34550faf66396c4ca837906f657944c689932c7a2644a87885729ae0a84114823b1f9a282c8e295a90f825ca475a942906a220ac3d0879f29c25c9cade898f090267fcbc582e11caa5bdc9a34eb593220a841bd8a0b1d0e4a5c73993471d6a3cfc7c68e5507165c9cade936d03b6263c100902ea38b58f44c8950f10ae535c1508a0b2716209ca9b87a10f3a1e7ca7097272b7a263c8e2902f26da0b9472a838b223144aecd48d3caf170c0c184968ab3ff282c1c584013381446678693469cb7264ca878e5b1cf239cc05d898d0f86215cb1e882d266e4462d33c90d2f75396e4c997b30f86396c4c987c32f66543c42b965f30d620b499b96ab29d6699c7c8837b33fd699ebd989930f861e84d3390171f0a4d644c84e5b931a02f49a38e5b2309699e1bc9184a193049c7334e5b8d5e1ab4bd980bd244e58c472d54e18f3a1e7cb9395bd131e5b3609296cca9db242ca764e5b910a59d2c34c40914165bdcc344eb59d6a396c7c25789824e5e22b3ac63b325f243446e57b3aa1e08ecbd987a1325e2644cf482c50c762434c59592f907a552441487bb325d646e4409686aeef11e42329884b49b23ecd26572dab563ec486b8990af9b5f3442089912e5a5ddabb1cfd111b95ecebd9899108ea5ecc4c8950f04525d8cc8d967529c2264a845d08b2782241c864545387f2514aa70c9950f865e8c43f94e10d3a1ab4357898f2c6220a4d339337238a102c47a9500aceb543ca6b951314b2264ac8dd7b313220a84c8d898d2f66264411b82292cea57944c997af0c260474204978b27960e7c43688c3121a5c6ab3ad763132a5ecc4c882372a1e08a44c987c32cea5e8c34e86ad0d5e5dec9028127065244acaca5675932a264c3e18f692f4621fca70869d0d5a1abc4c792050812672aa89c78d29e55e2ebc592c10076263ca979512aec7543cbb194d70f1a53cc52c8992aec7646c4c680b1017602f4bd98991047608dc119950f04520a847e69763045208ecbd989911f9a0a84c8d898d017602f405882370466543c99b863b2cea1e7ca0d991b131a08a4119823704765ecc05e80bb266e18ecb3a879f13220a8474c869d25da67c48f9899105423a1c2218727131e024474251f3a05e47cc81a89930f861024b3f4e99b2362634114823704765ecc05e80bb266e18ecb3a879f1d31506e86d9243206a56aca0d90cf0f3e263492391f30f3e0a84cf8902f1fee21b4d1093ca9fef1e7ccf890cf05421c344c696472a5e10241f88ff7131e0bd474597b4a48f4bb4348898f2f4e11f424099f1205e51ec04881030412568492391932ce62434bc9541bb4a6606c08f81db1d2e40bcc235763aec61c3431d952f131e264ca0d95a9206a601441685210d364e94cb798010b3a4bb43fb87f9007e498c83b898f088644d48d191f5121a21fc4565263a1b668e4241890d24c621b4c0d86131d1e0e5ca078f50a4c724349d287f90fee41dc150966b115a0b84c4d9632a837558ca97898f2486115ca0d869d0f863cc49768829105a2434b0e998d0e421cbc3cf884d125e59ac1ca839d23e204a4464999f24c66812bf3d5a92b66264a7a8d80f1f156016ad49035300a20a2bb1c63b13225d8c7a892432fce1e7c41487c313255f9e4c88f5124865f9c414879d215a2644bf39537219e0d4415084571e62264cb528f912dde540ca7e9630ad4b3e14a1593c71ed25a9443f899308ae3cc485689911f9a0a848bc942309023a340f7987b2ac13a3674682a11f5248fc83b9a29313607fcb154e8da426626c0ff81eb2c5545e698f8992ad4b43d4b185763aec61e7cb528991054240d44c996ef34a6606c08f91791f52076c3888e971d1a1672b52d2430f3e1e74856899105424a5c7438fa9132645e438896a50e0616748f9803f2efd5d8e414882b14b2264a7a8d03506525bbab15d1552c5639941705a29a326184cd1454fd9f5255844c757e7ab52490c3e189929d1b40bc01f82e29d0b497c7428e8d24f547cebd391f2b3e30a84172975933e13a664c8887f121a3f34150966b11ba0b941f8841b2ffa4b1ab3ac993266e2644150950f22f25a947c8967510864cdc204899105420b74b048e991f2e53c47c895650e220a842fd88f5031e5ebc32d839f2fce53f4b93870323ea3d44436872f2ec559d6b779a533036047c7d481db1d2e40bc1729759081668fc3ce96312cea42b4a085675aac2263ca819675254959ae20583f911c95d8ebb194189d330a84172902f02325ebc74c839eacff264492184571d0e1a74798967f2a015a964c882a11f0a40d47c9924308ae3a1c43f87c3215a3cc449782a12692611c204818f205e0e7c8f7920caceb21fc914517993220a84c23840922f2)) (q (ReplayFast.packedGroup 6 0x234cba9999501ce039405d95e527121834b8d8f7530fa2654b1e89910abe215cbdb8e7927161f14cca80bb271268a47c895e5052a038c3d095a92e9a3cc47db90f4b0fb550417f803f1fb60a9487a993312ae2594510987c9f6f0de49e3574d931e09acb6b925f2e9a40baccac995131e58f44c8855f1cf21e8442b94d708165d4c4698f8311aa4e2c3e087c51f72675cbdb9a292b5209ac131913b32720914cca8fb70b4600fcaa0830332661c54bb9860d2e3666444c7963d13224e2c3e2855f1cf2215ca6b97b72ee61e84aa0830b32725d4cd1495a9012649bcce796d71e6210ec87a974321121fb48a85991ab0e0a54b2899d59e6210eccea57738f42263c241938901265b5c9375995aea6098c7d48a21326611a4181999503a93ede2d785ab1f6d5e4e4ca924308d25e4c4c959d7931e1664ceb984d2b525dcacebc98f132a02c413599d70e1a61b44c996d12c7a68b44c859d7931e26542cc8263132602c4b1e938b132256a4ceb5a2d86ae671aac6c0b113265b44b1e899133af0d5cceb535384c669f45d7871726a669ec975901d164e1664ac69775132556364ca8993203a2c9c8098b3b2b1a64649c589912b5268b4234808533223c8a9a9da7d175e192c5ea98b50e22195ca4382631326215c9a98995319e4bac7b69a7d175e1c449a98995319e264c32b82632906126cb1e96629edb263c29e8f6d2fae44ecb0896639322690cb009a32a6a74d4cd3e8baf0cae191cd1a535393261f0c42b9a7d175e1c440ae855f0c962f54c5a9487083a4d4c9759663266e21042cc858d107a2c9c4c88fad16760134d43882722da14f4a0b873328c63d6c2e380e709ee199c84690a323bd45b65d7815d0e2e098c4c7908d01c645b2d43c15d2475598e2af899310ae1f0c4164f6d96763df47d6858f164d4d4e80e8b270b3220b2b00c88533d145b6249849907fe09c44c7906502ba45b408d960126a655cc7b6989b07d6534a8b6c3ff01765794824829505ba39a4c23818f22da598acebc99133ae021407e97c3806e034ac06c4fd0e6660328cfc991233e4a0c15197c2b50b057483a4f7182ba05fc5e08bd31ee15b6607d96d8a88f18fc3cf9446b4fb69f44c95a83aba62642a9cd53901a56a0624d92c2b4ff40745938357010a404c59d80b1345a45bad3ecf55203a2c9c2cc963d1322162442b882b29ae1e84d18599193220d5ccc89297053645bad3dcbc124563dc2d3cd3f9317569dec839234b4eb15acbfc52bf8f16669ac73c24d31cd46363d587c7132211a48c6526f864255049378077205d46368c68a0f20e553b677a8ef129d9449e4209126a377258434b887f288246eaacfc6a32e393a760908e9d03b542d623c84691e415b8e7248e512d155fcebf990269fe73cc49d05a0db4b218ecc2891d52ea54a86384871313415b7631d890d11d15c7e197832d03a9609e31b9826abeb18ecb4a59d98eda4a52ceed9dd277544ae8958d3aaa4f264c3b79526b487642cd2199d8adf70954248840d2df54d6e4c8832126b54dc61c09370ae932654921888506e6686a980c46506da4a9297fd2ff260256bc670542ba8564f1c4c9886d2f554b7680e92dcb4c36984948580d8a7a21842e351cb85464a42d30c2a328b56146486863b30a169967da91b09ef706ec33c56e7adce617aacbc7ab2b2d3dc65e498b4b29320f42b299489f033e047b88f7b13415c36809855f1679428636486cb0cd9605e3ce99872c614e66b1891132ce9539e1649284ae0f22141be95169d830b2caae5781af02410c760927aa6fb5504a69803b326540b643f976ea103257c3d7892ea72b263c393863b22e13dfe132826d133d5c66b8c9154ac9f22c453188aea97b244c3cb88e0a71358c47c8955f1f09514e1629452a0071fbc8014f0b9dea2634399944910ae3c2acf3c8431cf15046838953726b1636648998d8a50319fc940577f983630c2b15d8ff30dd68a673c882d0f8a58c2c3dd64b2a262964a6b4e8d8f1a39e2cd7c78d335d508e3e08fb8af1b23ccbc65879afe661e2805c98d0e66402a8bccbd317aa1a2c34789a0b3a721b448688b4ac3f244cb0f566182525984ce954fd8e3e1c0a96bcbf9221e4b5aa81d34d311d63361ab8991266e1edc41655d38f6e57627fecfb1107a1e7c7da882ca5c324349705a63acea52948609a62a3a71e348e9509f91ea427ac40c837105947563d082c531653f964c693671fca4752a19c8bf118250cacd4c7ab335226427f1c7671ec63d847f1578d807a102cbc64e9d9d3a3a840cd5a19b4322652a33ccd52c9a338497f946721c65f24699930d2bc64c546a496212a6a36ac6dd912121e6408cc408ffd1b6e369c6cb95d31a8a633469756a588160ffc4724f2987fe3ca4c558f88b3531f0c3e3939caf3f34ec69e83452f3e66a2d02da632f715726ae4898ead7f0aa4b5f4f518e2244d2ca6c98d0e5214f4ca651a38a7a215c83651358c625e92931cf8b276265be29a86dc9e8b263c394853d1e894e9641e97f7300b58c473c52ed9e462642bc6d78d25d9439e3e290e6af2758f44c85193932a120c86d561b88e6586abdad5bd30114dbe09a936e9ed30a447b44e8b9a760d1469e4ff78cd6199cb8d5247a15a5bd2bc7c88507b25e3a98dd02f08464c6ca3a567fa05e0a9c17e55cb9cf6572cad04e858e5257128f9ce531c9e) (q (ReplayFast.packedGroup 6 0x613497595a920265c344138b3d10ae264a937cb3b20264bacd3d815d04d209148b2997d26dd5b465d796d125d64c4c977926f211268fc1ff91dd24de68fc01e8baf2f6665644c8871106ae10741ff856b33fa263c134946b0ad62ebc318949b22921abcb18965f132551ae4c68ee5009a5d1ca3599b31d7655548ae51dd932a126c1b991dca11369ec60392f925fa527c9fc8bf90d222ebc385872722695d0e607898f25de443c97b52178c624c4c97590132e1a469c7428b3c9e9f3ec4aa385b92cb946ee83b85d11ef95bae8098b3b167a1e84c8c8857132255bc8a795651f2241c2a1ac7a1081227fc01e9435340226443db97b8a86b264c3e1856b2fb650d4b7582daaaeb301cd21949f25f9690e9778c0725f168fe9378baf347e690c9379a3f175e5b44975931325de55d48dd926f28d668faabacbf9221e301497c92fd1862306cb118c0eb487588c4c7546b82ba094cbd9946b2f46264ad13c409344d68fe93796d125d64c4c4ca91bb131e3034ba692fd02ba4bac9898baf2a5e2fe46028c1b1862524cb2d902f347e1c445d75a3fb47e102c47d957123ed68fe5d78727226a1a8c3529631347d55c6ab8946ca37749bcb6892eb26264bbca2b91bb04d25ecc0ae8253048e124424b8baf34866934cc88409024e51b423280792aea06a40d381b9036a077c10291551e9e485a8ddcc0725f24bf49fc949f2a5e2fe28b4c56b274949beb6892eb26264bbc1298baf28ae30e480d974d25f230146038bf934f6443c0ae826925ee520c1228c0f016a49bc0ae825304d2091405a96492906521424c8493132a1a5c913936f22ca45a49298992a2d345a4cf4946d052e11b44c881b9036a51c490b526fa4de4bac5d79a7b2376111c9b79165348639128ddd1bb175d49be4ca9a4333234d54c2151bba71246eab68d0132e1a2cf44c999192da268c44c84e85b2c63a14351879d2b6e551c9a557738d461a949cc4f0998723c2480d59ad89e659da784c0b12e9a09ac95b51a7a0262cf427b879f234d3ede3569818a8af0b1ca2b8fb728ae4bac98992ef058e38f461c926d1e125edc5e09673131a2f242bb99ad180e4be497e949f3286264a7dbd01b25d64c4c9778e3d25f2301cc85926d34f5515e163901328ae2ceaba6cc0d131e4bbc97b92f924122fe4602587d88f21194cfc538990fe591a9cbd63111d139aec14910a9ccb39947358192a9c31ebc4c94f199cc63e22bedc8410ad639e2cb6ce4332d93c5678a97daa0c3418430686751e3257f2795cf2b2521605e7cb98929d6b021423494f8af872254a1655299fbe433ca9454f186f653c2c6fc98d009a637acc9d99304be04847c490432f8564ee4779218a3ff56e4c7f91ff236d3a967529144aff760fc1cd530f9b26365ca09912121e64c3c85957d59ca23924127915500fe484a772c98d016209ac757539d932a40d49ce5261a942556a968c98d01625452886c9930f5a443277ccefb212e3be2ccad9951329439629e885724a953f6348870529f939b618683009cc7398c73690e4b0771eacc1d5909b1426424ad792d09dbf43049cc521b86ca108490d5a2db45a26429a5c99106ae4d2a8b8c90d22e15bce31a96f2a3bf263c399860b23bd650e4c688572015391672282973085432e35590cab1032134c4059d5868e0d0cb484f27858a05d484752c1a5823e128a4c6ad0e5a59eaa65c96326fb428c927543ba876168a964c0bb25914636798895f21b541167898f0f20895e4e3778207131d396672c9793231a66f44c8518d9cb2264c51696d1131e3964bc98913132646349be87a1299666dc3e08f1f1f9e4524cf4537d881239645169793131e1c34b49899504c611a48b9978b26f95806c59960111b95a4ea14979aa31b2654516979b299666dc2ca918d0f825a4c3068f26af27263c72c870d1326265451682632f2658f442b899108d245ccb71978b33aa120c9b196d1328656a43e087c52d8e3f3c76f8885131e1034202978f2d521e84b6082a7076246249308ee52fa93b7e76f890d23a93b7e4c7848308d245ccbc596e326fa5d4c1a88edf333210841d584132ff5650e4c7846922e65e2cb7188272a6e1e84c23937d053610344dc9189326603ac77280e901ba03b41b199433275675672c89932f262654b1e8991131e1c3451682630df61be424d96d133aa2434cbf886d23aa62cc20596471d6a1f14ab298170c1a5382cead9d533d15e4e4c789951cb21c3413189932c7a26448b984692f16215c51696d12f261f1cad595370f4210249be5793931e396438689932c7a26541318991145a5b44bc999d5a2e611a4bc5812708120a841bc837b1e1a63747c256d190ae535accac37d23253e0e66a920b2605675e14e8f88afdf3f6cbf74e59932a098c72c81690936594a72cc993081226544c7963d132209ac1318e59132a675c7c185952c7a26442af99952da2675272cd9392912594c72c8163232d67567208e45132a511caaf965108763cc47238e4510ae41c4cea93c721ce5642ccac995131e58f44c8855f04d6098ccca99d70b2a26544c794471082164c42b855f04c63e44ac89565272e55bc3d086b91d696656af2824502ce561caed92c89f0758f41508990b3af157c42b9a292b2626544c7855f2f36215ca6b97b734523e4473c87a127161f14b1e899133ae098c46a8f830816) (ReplayFast.packedGroup 6 0x4bfac53d4b319c540ae617902ab0bf30bcc2f4fbf9f7e301294fcfbf180d4bbe7df92eea6274c4c60252d3a626301a7eed31325dd3ef67de8fdca04f3ef481351fd9f7a300a80ed01d23f94bae80e92eaa027404c8fe5a6390da698aca6d94d132569063489a40ade71a64b7951498c5a4522a65d4cb13294b06ac392c0b04f2234c13508f858a423a7e1cfc31321403680692d2ab83570494f59879df6661ad3bc6270e421c1c38150e5a1ca264aaa5c7b72d5959862fc9660adc7393cb715301a6022652832d065131d468e8d18992af5f0decbd750eb9e0e43aad24c95f349149b6163926ca7df3bec9f754bb86da52eacaac6a932a93be677a8ef89c8b390472256fb86aa5bea873c99310ae439ad27c78b349d5f2e3d697caad0b05bcb4253a78d2a4e9ac79c7890f82669aa2bd4570ad63304420878d1cf2264ad3ec78d108241fc957590b8f4a463ad3cd2f934f1690ec5d8fd8b4f369e47ec57438c5666f647d878d11bd515ea2b99bd175e407c9899743337a2ebc80f931328ae690c80d92fd1872642cd21901b2a5e30e2c85cbf9180a4fe4c859013167a2cecd3e855d09fa244c12998f304725e22c79c63b175e407cc798bc11792552c60d8c0d21426022ba1c98f2e86406c97e9a77293e30e45d7901f2626301cc859013167a1574c538baf203e4c4c603990b20262cf43969a7d1676094c01e816907fe460cbf195e72e8e60e4a6d81cd03a2265481290aeb14f244c31d94a518721a6c34c98a722d658044c85a7797f23014bbf50af87fe404c59e855d167602c4129803d215e69dc38189910c7218d41ab907f2db252dc901574d8c766362d21d9bd175e407c98992ef28ae690cba692f9321630148098bf9167657747849013167a1ccc3208b3b0162097caee9a852c3e1b3c27e855f10b61e5c2e38591212557768098b3d0d225292cded9bd2bba515a97bc98f181e443c97b55dda6264bac80995dd26264bac8098b3d1f7e157c59d8bc102ba625c4c7979b0b2260344c959bda8ae4bbccde945726a62fe4bc1901b2a5e30e29a9c98f2e86406c97e8c392efe301c9a989952da21e5c31889132c022644caf9234b37b301497c901b25fa66f49fc565d8f365972cdecc392efe66f4bbf8c3932325b446068c1b18623094b2d901325d65bfc39393d90ad61b1c9c259198f2e30e4318977f32321e5c318952f297a404cb518b3b0b323d3aa5ed2eb34f652f4c6c997d02ba102cbd497d52ae164666068c1b1862524cb2d901325d669eca5e98d932fa057420595712f5166f6b118994acb7596ca4987971872093c59e8b3b337a15dc42d979b01622644ad59337010a11a4c8c916eada35b44a584e6fa0264baaaeec797167a66f42bb885b2b564d2a9a9c9930f2e3faab68c175049e126cbd99376a96369ecba394b125d55e0e5fc945734865d34bc196d126a618ac3cb93b334f6244c97596a32c0257729a9c24f131a2cec80992eb34f613f4134815d048a5924ca18992acbb13e4b2e56d1849e631c4c68b3b20264bacd3d84fd28d25924ca18992af074824bc18b3d20264bac98992ef25f24bdc6028c0f2a5e2fe2bbfc98f181e443cbbf5457a8ae5b4480f931326a6515cb68901f262639bca2b96d1203e4c4c9778f7117f2301497c92fd27f23d54809970d167a69f49b49013167a5c349898bf9180a093cae18c1b181a3d3cac6949b0d461a94b189a452b0e5e22ae1d013167a1ca4b868c312926570c89a86a30d4a58c4d3f55c3aa962f24a4b8bc0a6d326549b489952b86093c31e97889cdf263c6079743221e4bf46188c1b180a301c5fc8f5520265c347378b3ca6a72cec8098f553486301c97e93f9293e54bc5fc4e85931e3034904977ea0cf03ec04080d29cdf529434d86992c62264c42b8e792b224bb62cb94469e9f404c59e87292e1a093c89a86a30d4a58c4d3f8f4f04064bb2d3fd013167a093c7a795b713220d5c0429a7f08d2646614d9296adff5bfc5e08bc92a965d1c6068c1aaaa314f44b5941ca1971a4477b862d0bea65527b8d52f28ad50d614e91f6a8af5b4480f931325de515c61c901b34865d34ba192f91eaa30148098bf9167a2cec12780b11e1250d4d4281631ee22f045e498b517a667d4b8690cb2bb65544c8c8992aaa300f412780b113220d5cb6c984d2b0e0a54aa88e6f24e5432e01e80b1049e2654865899106ae5b6490195571325432e4ca87b72196419cc0c557590ae264aa1ad01316762cf43d082c32e1a561cadb984cb48b6134ad4882710ae264ab68cbaf04a65b443d082c5058669145d79435132a55d45d79435132a0b143d08e85175e18c49a992eb1326469cb755353858a1e84129803d34f665f49a9856b2f6646ec4c9914f2bba39e28ddc98d237658f44c951bb93220d5c7e9807b01a646ec4c95353a6de41c2742c98f181a3a14bd987a104a600f4809970d167a2cec394978326a656dc89a86a31e9e26441ab8eb5010a41c4b1380db01a53a16975931334f654bcba68bf925fa301460d8c310e4e18c4bd987110ad644d43518e852a9a2434b00554d93226514aa38f4f2a9a437427880fd30dd3a164c695451d0955d6aba9217180e690c97e93f92a5e2fe2abac98f2aea18c498992eb234e5bac4c95a459872406cd229a432e9a49bc61c901b2e9a690c1298baf01623c24d42958734f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5574d53950124f627fc16d80c1019259d47ef959d1ea96a9e150835708c66a9ad55da931322693415083570c62265423189930d2251049a58321063e6aac20599830f425584a488fa92da249ec1bd968535516aae4c89a9306ae118caae950123ce047c8385aa99f123b2cc7b5aa7aaba533c01c830905b55576150837b268e41c4aae5561b2065584b185aa5b54a49ea7d6d40b1f596a9674090f8b547365cd5153bda60e4f3caf193bca61f6a7c98753179b2e4b8c9c0941325ca4c5ad51cd932702504c8908edf204643ce8799aa1a63254d485b8da2b53f365c9c052f9a61634bcaf192f9353b4c54b1092e5233a6a6e8598dbb21c16a66af19621352f4c548ce92e51b764c5e81190e1a2425f3a96fd2df1a8e4382be3cbc92f8d4b8e9719316b52b4b8c6d65535aa6a4c5a9c0d5351b5955c669a8d4aa61734cc98552f99a66352a7eecfdd25f14bbe97792f8a5cb37b497252e99bda4ba2be7cded2f9d3ff66f792e49fc337bc9744edf9bde5f3a91fcfa9247d450e8a189909d93062c76459d9b3b23e1ab58d1132d614df69be8994b44f0574d13546ba8d62642b86c3732e1967ce2b299f2a97352e44c856f38e5a5bcab53c0bb2d4d3c2e7788ef31e15695677b8efb34a9514e1b59452aea324fcba859879dee661aabdc4932af55136167944c9f7b47f47de57af82c65eba875cf0121d549b671e926cb2ab3bdccaa51fda03a47f27d1d8351f4562d67ca906eb0b31194c2c4fad9f5a62d2929c90d0c762392a10c2952f19643601e990cb07b438c984590d88126434c1e9420a6d310249b4534389364d0ad49da932fb6264aa10c99106ae0a84173902f28f60204a105a93b526494c2bf857d1dbd494ed49952f1326494c4c8963d352654bc9298991131e263413b804d10da4304b2393990d363f8483b952b219e3ff2929da6306ae00f431d898f1326494c4c68277229e21b4cbf957130a223d4bc68295327e094c9c097b31d5d6a4e4c98f6d132a126c4c98f6d132a05847a75a918aee215c32188db0c8a6a3eab288269d830a847605a8da04e5ce2abdc3f708de0d6c7d252f7a5de4bda8a3c877228d56be97f95af2af56a2e5a985e116a1473e18491ceb513220446e508d88ca505c83754b1a05e52c47c458f58f2e63d27adc46532cd505e23296f0b44f094c01e9a26a2db3e3cb185a87984a5e4c6115253932a1a7492953bdac4237bc9de55b58e1e23c4ada5663807a0d5c1509a312efb27fcbbe552792d614eca934eb99d7246c2c96d25b32593cbe7978f8ab25364a4ac65909b2123462a88cbc92a214d0ebd99342b48b303cd22898e9edb1a74cc658cfb11a60e293ad9fd24e945466888ecca2bb6284abd57db8f1a5f6a8a1ce87228555563cb8fea9d770ea4b854f1fab6666dc3e08f1ea8d70a842318e86b3fb10244c884630542639474394cea52f26441ab807b252d47768699134b47f1e84b3a557f9a760d3469e508999924222cf2c991054261bcbac99e51d0e55fad22d88d34894cf61a494dea077190cbfb903b267942268c197c8a4df242cacd5217807a00fcd3a53cb86f64f2ac37c9910542118c93a529793220a842319296aa9b5ecc61c5627a68e0e728ddd8571ee26392b75d50f132564de4c78277326d5a868b396a09e3339f478c58d3931e303c88798d2a34f1194cb25a7fab7a263a89ad20b1d9955e68879578b48b305cac6d10f1cc15b3e4c6898f01225b3aae1c47f08f6267a9b4c2a105cd5c3644296f4a61b332c66a946519ba3464abd8d35261a4c446a48d4b240e349c69754b9810a52e27aac7a1219e209a7b8c7a1266e20a2a58c1b7008e4992ab8c90d23a965f6bd990dcb14f3324c5354b7ace652da7a7c373211d5ac67c38fcf2d615b3eb6795d6ad47157caab54bd999647329c2c3fb2f5142c64b090b0a7b3263442b85770e525a62b40c9092d015bfe81398892b724802b2dc24513d60902c0fc98f303e5ceac8ccfd52b5e5f12d3dd01d34f62ebac48c2033121579e5e095e6af933b34be495afab5e3372a4cc7ef29314ade13480b5256d43b64c68093009a410c05690eca46b15dcb2f56d1a4da3e12864c24d219163561fc97592a824cdcc6a5435860650d2bc1c169049a091a9a9d47b05c16036181829d05c1424e7b19737252151360bd944ca42b126c1b983f0aa1b1e7ca869630b137626c90a57198406459cb8c56a186d65d2a764d34d03120a7c7648392afa322bca0797d0a03b4074c5a97c72d424b72b0fd13f20dd6756cea934c9e873cc424188b6a80b50147a14f0988fa1204a3d537d92c24df2812d9291cc2617c8879024abbb39bc9758b3b164e097cd425203931a2ceca4392daaa23502cc5a4e9b921a1074472589fb13e3a6ca8854b7809a19b2b00d7b3048d4a364c9904b251942be969949e9f473e8c40c88151f15549e4c987c52a4d40966069888a3f3263c39391f8a38741dc29c853b131a263c13591c2a1fb267c75b90fca9b70e6c4fc8396a99f5d7cb6994ceb073263c607910f182e5dc2809d013316a5f1cb5095acabcf39bc5e497c734f62ebcad65a79a3fa62349158baea5e74bccd3c5a439fba4b4c97c8e8534855f8e7ee92d325f2527cd2156398f4258e27d6ce6f1f595f2667c97c8aaf733e4abd57c599f25f1297fccf72af55936b2692fea307593467154b3a966) (ReplayFast.packedGroup 6 0x5bfaa28d88928a247427c0cbf9164e69ec6008c0d182e2f047c0502b97f22c9cd3d8c01182e4bac98993f92ee240acb1597f29e5f5ecc1269904a7ef4fdc7975191931a2ceca4397f2b53b2cf4812958d16a62d44adc85db240148a6ac391c6b3830ee49da82593381557699795712c42264c90393092baa5572971cd9725c55576af195a29f03649c96d8e612c576a2cb1556a187f256e4c7f99d72d414c5e6c989931a4a481c98393cf1a5e578cb1095d5262d40366d9969f070e671610199c4b21b6434cf45a8d863e0c84a5059fb9fa2532a8e8cb2723a26222a30cdbb28c1512ebb8949328955bfe5fc8b2734f6300460b96ff1e063c14cfd9a8cadff2fe4d3d8c01182e2f0496e92012dfe4032d46d1b735194036806962b2e71512ebb8902b27da4804c44551d931e443c6078bf9164e634cbb291d1a7c6409cb7f8f05236d5a0e5fc8bc12e725a0c8065929b11267ecbb259cd82d2093423a83fb1d3a6732d4dc163232d67360b4824d024e4324abe99cca5c76a549719a9aab1b649cac6992928a23ef2a89c8f50c56239283fd07f2a254cce8db9026a093264415083f929e20dcc23a8e792b5650a48bd935b20914ba6974932d21664cc499991d0ab1b5634c93572588ea0fec0938169049a5bdc86481951caa489cb928395241a55f4a8e54fdb0d267a27bbd7e72e9164361fc84752f3a5bdc91353838f8656cac4ad31931293fce49096b8ae5334949858d2f2ae26a62c93cc0d182e263c7309927204963bec7797292c3a3fcad3dd2eb34f567567dc9794a8c354d4a305a27b44e68644c9575786125d5ad07c87532e13a1e2b29596a3a34744be75a19932a1f0c43f9a18aa3f510cb2f50e1a5ca43827e4c383070a3f22d23c7ab348d4ab620281969f9345947e4564188ba3e92d49c391352563f68ce8dbb22424c24aea95e31b2e4b8c6d398fcb4bf4d1ccd850cb89ee193433c569990ae5a62bbcc8570f565de2d23c96b348d684647a9a10ad031ce442e9680a76702c483a53738f564dcab57cdc32241689ed1389932c7a5abad0dc79734355abeb57825302ba4eccd1389931322215cb31878d219656a4ad59649227247641349a5f131e3bec29e896b2c81432e86596af1322598c3c6846304a605744c992ad04d2520cc709139092e1244b2491651cf20a6499b951f1d0e683ccea9382a55b689cb57899102ba094c4c9898f0a7a25ac82e96412196598c2319557255a124424b815d252e5e44838990cac83263cb2494432c82183c7bb52ada55a490c05b80b5268d432eb5789912cc6689c4c9885721962644b3188fb0f1a689c4c98857131e510482e944329fa263c82e94412886264ca2591daa9fb660c24d95572e59432e47d878d04d2521489c99832c9218bc865544b90ae1f1491650cba45a41ec3199564a0bb264c3e0905cb4bf264c4c7853d10ae4174a218993131e25acd2f8f76a9af157ca6b5aa58e4a1ce44d0570d8aea4cea757c7c32b5268929b2d1132d0d66f6b558fd0b5270e348fb5a27ad5e4ecc4c656db8a565cd2afbc83b0e3257da8e7c8ab346541ee47d878d20f554b64c99527121668ea9a9c94110fe5aec8405a478ede214cd2353c18e464f02a4bd26b22030d0c1a3899eb55723d447d840b22f56a8e6c99aa2a703364c9c056afad5e6564d5556afb556264cb1e96af1dca5eccd55898d2d5e03ec4c79101292d3b5e76b9352a203264c88090dd219e54b2c80c46332015abe4c696af0812473cb6d87a1286a689c7c456dbb556264c3d597b8ad5f264cd5587ab349e630cace96af2441587e204961ea2031e7c3ce95e92bd554b67d8857d132651043d58fb1106215fcace952d33b21db43e99100a5b3346499792d8a5cf4d349738f88b557525cd5596db35561a744c987c313226a4c4c699bd06ae4d94757970d058a0fe4a1a898d009a264415083572da6540482180812f666a92757ceaf3556432c4c9869d0f8618c443f944b327615ac49d893526d653f4395905326765644416853b1f02416a757c87f2f465ecc4c7914f04d23abcaae926d0f424d1c9149500b37b6aac34e8993337a6a7424d97a2b53b5c3479352f99a4a4be2988d309245e4c44d4e5a9ba5ca6a6a870d0e121656a5e984922f35314b66985932d26224b64d4b59bdb5561a7431888fb337a464488d888d2a5a19a49b55aab93226a4c4ca846335560dccd20835707f2401c20e82c533ca0c8418f8f4d24296906d55899509366aac4c99a411322435cad4986ab4832654d499aab06e62644231898d009a69041ab83f90542401c16298ab2a02410c040927b1d026aa2d20c99534824d0cd555381a702504c8908edf21e642cad20c98f11f61e34d2096dcaaef3b7cb4f9576b54f3b7c859530fabaa54d4998930eb55726444ca846313266aac2bb8857349a0d5c1509aa72b520c8418f95ab0f421e7c3ce926d29225c9c81a96851f2258c429c942721d16a9ed498991355669341ab85770c622654c37946b252e6a9c20599830f3e1e74b9394cca84f48fc93d8fc3284d6aae4c8899508c626341ab82a13556020407d927b1d020134d545aab93222654d499aab131e4d2cad495612ab96aa6bd990f8aac31e84d26831f131a263c8a782a106ae5a14817803d05c55a16b4296d0aabb263402682771322453cd2682a106ae18c423199830816)) (q (ReplayFast.packedGroup 6 0x192433a87230d9a414c8f59256a80f184448692a30812081ca03863b0e4e65bcc1659059e3a264cc8289931e3a65aca655905931a157cb2f96592f4565ae13587c312c64d8c4c8963f32d622347e8963128fd65aecb5919527461aa4b259818b1134d8c4c8887f271246d2a65c7c3322221fc9c494caa293644485195509e3b264c5fc8b2734f630044c78c0f221e305c78e8e6118725f6c5fc8b2734f630046078c17131e443c78e8e6118725ce48c89149049a15ac9518201040611949f981270c76264c2048e451d023cbc4c88f8f107a40ccc44887f12be24349c49a352cea4e643d0999f21ea183432a8fdb320a452c39694b6a2932c9c5fc8c0f131e443cd3d8c01182e3c747308c3927d2264a8c8cb27232151465e08b27175e4b74a285889907a2fe45939a7b1802303c60b898f221e3c747308c390ad6264c3d7954d2e7262248a4898d167a5fccadc98ff024e093420492370302061cbd8980d053a0c0c7b8cf7105b562266078bf917822c9c5d7812708124b74c44945133ee67d459d95991f1248048b3829d2a620e4a78ec9931e3a1f0cb9497430f1a5ae2b94d72913224d8c4c9898f17f22c9cd3d8c0125d64c4c9fc98391fba4bec78e996319825ca44c88d110f8611943158d9310fe243446e966b0f4242f443f862b121a23743ce9a3511f264ec9c499bf1b461f0c6e1856b215a3d44d3b872f22563544c4097d91a4a519a85ed0bd10ae157ca9b98ab339542f64c7940713195ca64c98f1d32c618ac4c7887f121a4e24d1a88dd327659acb94879d11f221fc41e87c30ad642b4d3b90811266414c85e5729ac7a501c4c659639e3a264ccb187c32e861e34b5c5a8b80764da2cb1d96313224d8c78e8cc119922fe45939a7b18024bac98993f930723f7497d964d23066a2ccb189911a22422423a898f0c56370c6c98da310fe2434cdf88dd2cd661243d08d191aa25ca46d98db5079e672a971d3092baa578c971596397f22c9cd3d8c0125d64c4c9fc98391fba4becb268cc11992460cd458f1d1326658c7438d51262e4d8c687531797f269ec60092eb26264fe4c1c8cc11992460cc2495af216e370c68c93169d0f18ac489879710a6553c7439762b2c7264c5fc8b2734f63004975931327f260e47ee92fb2c9a330466491833516658c61c8f1d0c5648ac4c7887f121a35449c1963d11ba612459e966b0f4256bcd4b911b1a1d6a5e6c98993240e4c24af1890d1b46370c5fc8bc1164e34649179a972c4236cc6da95a33016233caea91b7265e4b6ccf25963a7d2264a8a4d14932c61abcbf24fffa416628278ec98f024e3c747ff94bb2d6e09349f98e75317a4b027ffcf1d1ffe263ca2e89932f9244a44c6826b1d524e8abe4c99328ba3c745e08b27175e4b745fc9a7b18024bac98993f930723f7497d964d1b864d8c68790e32c7a330466491832f9230e46c98b3d270654746a8930c9fff4d8c4c8530db0924cac68c955ca8bb4fa44c95599931e09ac7278e512b92278cc0f53e990fe67fcb3a91192c613c760938baf131e264c6e18d931b463c7461c824d08124fa423296cd2afa466ca03898d167644a47408d0f132244a466094871a4a1f0c5e08b2725ba2fe4d3d8c0125d64c4c9fc98391fba4becb26898f221e303c9039aa91996460cd45959930523354a32932b24024bfc68d932f28ba4f3c9868fff25be4674c4a53e990fe102478e824d131e264c3e18bc1164e2ebc96e812717f269ec60092eb26264fe4c1c8fdd25f659346e1962d08f25b34abe93e91a4a263c12687c310fe58b423c96cd024e55f48cd81d5081230e44af8da3175e370c6c992073552332c8c19a8b260e4b6419983310fb645d4a3292ff279e6a64c7290c90c825e52d4cd8931aa26a6296ccccb240e34946d187c31b26343cbe493cf25b2343c3e1938304d651946a893a31a324c5cb25987b343d4b664c695990abe44a4a329a1f26564b629f4c9911a22438c9f488570abe44a481782a12a6e611c3d0956ea7d31f0c43f962d08f25bdc126898f024e55f461c8da31b26263459e938304d6594ca8e8cd528ca35449d1958721a644d468c97292c9661ec14c91bb3125501e126826b32725224b2980bd29a20a5cac34f1da71224344c9895f10fe1f0c093898f0c7615acbb7967530a261f43ce90ad2f4609349f98e452d9a55f47d48e81132220f4c82872d30523c74a0393e8b20b5ecc486895f10fe1f0c4c6826b320a3f5c7c78e712c62399487a860d1f123f6cb8d9a09053a0f3c9355aa997f25474c698b3d30524802d0fc991107a624cb4f9a1f23753a06b6681272afa40bc1508f0d31ba610a7a6cb3d2a396796c69932aa4072c9c9015a41b0d267a2aa3d64b2a8d446e23a824d2ef6672c19898aaa36b243420491b530a611e446e8641238d4d8e23a9362a0470ea41d9839ab2532fe48d990ef33ee64a2abbcd931322343c8ee8d19261634bcaf195712c426a8c8ce95d5263234ec69e95bb1ffa2084abb9022b24f2fe4d3d8c0117822ebc96e9926ad07482cc505a8ba4163f529f6d57d2c3d47465fc8b3d181a2f045938baf25ba51444c69a7b1802305c4c7973923a24fb4d459682ac571eacad953658f2e244caa79364afeb5fd47c556ff90a6524e3d5883d2c7a20b44c69649327147465fc8baf17822c9c96e91d134f6300460b97392926) (ReplayFast.packedGroup 6 0x59c444283731ca959c64c9898d208a263caf98f1d321a532409483f9058a18accaa82a12e9624343e196230c22258443f967132225c6c92888cd2e6e4df47c38f8f289a5adc9e34e558f86184448699112e364944b16937d1ef25cda949c5690aca4a4ca6ed0b11f0d5cde2b4879f31024264cf390b8a89b1844a50890d116a0fe41508475299218acb6998db023e57947c2823d289a47647c48f9730e54116af98f1d321a668478e95f3208a5cdc4c988570f860a841628a0906e6157c23a83ef2f4654dca7594dd31560b94734830522aa6414041807d205e489c09296cd1caa0e4c1248251047a0f2c1369176ae6f67a4af94f639ec65cdc7b0517f9f1645fc7cb902f1f4d411678e898d208a5ecca1850fbabae26348d98e5f02160d9487d50459e3a26341359782a52715a49494f35a2fe3e2c79a85a29e773cecaa2941920895c96b92898f02d22434bff93951f9548969128ee31f11433629990ccb02f605c80655f3932257ccb1e8992b4d3049cd3455f3abe668ac78e899506e60b141fc9454b0131c442b598090d464e92d15c98d34563c74af997d7132968aed158f1d2be626541b993c1121a26444c99a6f08ca69244c7856b0e226024c8897b51eba51fad15d5f334563c744ca97d7131968ae4c6826b1e3a5eccbc153c19e3a57cc4ca8f6f86e64e147b78ec507f6049c2328169049a69a284cc62b121a184484c93c10ce9563e3db88d9313251fc7e85225931a041c91259eb96a62d44adc98ff0bb667acba594db053a563acf5d5b930166344cf591b6a527159482b4fff99923ffa858c76d21613ffe66a8cdd1ffd57ceaf9898d1322264c41e97749ec31d9c7b09292abe73c74af9836b07f60b14a2a55f39e3a2434af997d734561a9c12681692f6648dc9ca5a2b9e3a57ccbeb898f02d25ecc1359a2aabe7264478e95f3246205a41269652abe73c744c7943102d20934bd99236a86309ac8f051c99f7260b2c82c12703ad501eadc969e9e3b3c749b18993280e2634b1e89909e3b264c78e9407131a14f43999905132a18444b591c929fa18ac785855f10ae3df4d11943122fe57cc87a964f2aca3d928e4c993280e2644b1e898ca80f6414a0389952d8a4724232836d26020e9409394daa393264ca039905132a3c744b58611121a11940938e45049a4a8c0ea965302c6561cbb08e75291258748ec91c930e5501e78e9905132a501c39382a1121a69047a886a52ee668ec7c69647081653c4a5454079e3a1c9c31d9905132a11944c98991280e3dcc2b5883d1cf2558c81893a50f3e56f4bda8f910c16436413187090e265edc9518e4527e61bd47c290531cea241cc774f73a80e264c78e89912fee1c9cc82899508ca26347b9853d0aba0db491e87ab10ae5f94d3886a32789501e4c98f1d13225fdcc828995217e24344b58f730ad620f473c93a51eba220ca034f73921a1c9c31d86110cea25acc88898d0a7a59942ae97f1238a56f4889955130e63dcc37892a129353c76c82899513263c744c696ff353621043c6938b33523eacc345a9b9e3a26344c9963d13215bfe4c79905132a5db478e898d132658f44c84f1db20a263c4c98f1d2dfe5f6cd4d56ff9e3a2434b7f862b11f61e344705a9b84d62654c9c95f1291202f4d4d56ff9a1e2644c82898f217e368c59392eb17f24c4cd3d93f91fba3004c1c92fb181e305c4ca910f08ca264c6e18bc1175e049c96e96ff1e3a5f6c4c956ff98725bfc1268e611aa233547c1957d0f56438cd548d2528ca55da78ed905131e265478e89912edb1194204824d1d013dde3cb8f769e3b64144c790bf1e3a2434bb689949e5f46dcc3c576d84d611940938e45049a07547d4976d0e223cbcd3a8f8f0cb268eabb6d5f102c65db285fd0bf13293c76c8289951e3a64144ca94fd13262fe45939a7b1802370cc8292eb26264fe4c1c8cc11fba4beca598bc1175e4b7490387ab1b4610244ca81272416303c60b898f221e11946c98d0f21c63544b1e8b3d28a25ce48448cc92612578c126957d239a547461c856b343e34949de51cda40e33046e191cd314234649179621354657546928d2e9e3b53f44c851df8d52477aa3ada4f33a96416c829475049a264c78e94bb2c7e18acc82988908ca4fc4b5b95db03aa55f4b8f8e751fe2401419292cea8eb4d8c4c855db825268be43f890d32aa5d029f8c36d08ca4fc443f890d074a2374a6d9659025254329f6c36d08ca049c12693eca9776414c44836d08ca049c12693f31c8a536c9148e75074a4fc2914c409245162264c98f1d3112452643f890d2f465964b4358899e3a6224c82531d8216267ac82d9051e3a264cc88890d263a264c78e9905229264449c490a308ca21fc4b1890d0c2222d4093824d25461024abe81d5253a63447d4839b210a0dec1bc8fb92bca52ecd17531d931a4e3c87f90a3317b3ee4b3254bba3b21c9c12051499e3a532c4c959059e3a264c4b187c3320a4524a5d98bd22926414a5d96b7263962f64c688570abe1ccc29e8f39317a18acd1158bd86da049c12694ab317a576a837d06f2d5251d298ed4bb06da0934a55931d27e639d4ac3514993263c744b1887f121a4e2480891491e3a264c43f93893222428c4b19407320945264c688570abe1ccc8a4969928625ef47c5525791f218ac48692510c221f0c4b1963f2a1a))) (q (q (ReplayFast.packedGroup 6 0x3f7466092fd187262eca59938319aa5cbc7ea958f221e30046078c171cc2612497f94cb107a243443f895f1b862cf45e0922b0c5659accf592db31a64cac68d98fd33d2343a870cbaf29fa102496e951d1a1e4cac68c98fcaedb493423c976d1b26449c9058b2725d62fe49899a7b27f23f7466092fd317652cc66a972f1faa30046078c171cc2612497f92072612578c4868da31b862cf44c68bc1245618acb3599eb25b6634c9958d1b21c267a4687576d975e67a496e951d1a1e4cacbb653119b264c24af18b2734f6300460b8e613092368c68c931121c236cc6da932b3016233c797519fa6263f72bb6cd1921c163f66c98da3240e48bcb10932f31fa5a7c40785292eda467aa65d12724162c9c9758bf9262669ec9fc8c39317633048c3938319aa5cbc78e958f221e30047bc8c0f182e3984c2492ff1fba4bf4a598fd51aa2368c6e18b3d131a364c4c88d111a32532c22392f91b66605cb4198ff30f1532ecf489909ef33c7489391872b1e4e243e1890d10fe257cc888611214622d44978f79299658fc49c95851f725434d1a8f491eea495c88893271ff1532e78e94cb088e67a44c8558fa7121f0c486887f12be263ca6599110c2249448518465092e12442248447116a24bc7bc958f107a58fc49c95851f725434d1a966b274204a47ba872323da536c1ca89a123d60f1c1e682a31f3e4a44755899eab1f11944c7890d132253f4150862b34665a1cc9d966b274223e43d091e70e4645ec09490532a1a1594a9b4eab9f523aaab71c3f9058a0a7418182e4b0f361e499551879326461c78e822b224e126cb7189910ad667fcac7911930315b8e2b583f9058a11d4c8687112c46263cb7196cd205e5504c6a8fa9031e07528c3c9931e3a461cc838b27224e30e46a889eb07f20b1424d898d240e3494cf1836b2b1e4e0c8f190992b5e2634135938312c64064c91919508f224ccb2c86cb0d92471cb7895492ade447c31591892c965b7c8588e7cab5f56bc23c962cab5f4bac5fc931334f64fe4c5d8cc119aa5cbc8878c01181e305c7308cc9309256bc9e796211b26482c7ee92fd29663f5498395e3131a478c1b590b707f20b1459e8bc1238e5bc491596a125b6634c9958d1b1a5e57546cb9a9528c24cd4998932d3396343a84ccf1d230e678cac7990713d60fe424d898f12c64064c91919508f224ccb2c91c72ade213442a96df213142c6b398676b3c73c741f6895f1b4634948c392071e3a641c59392eb17f24c4cd3d93f91fba449c66092fd187262eca598d5113d60fe424d8b3d131a364c600890d33c6443c8588c0f182e3984664918332324c1caf199e91a1e42249e79621233a4c64ac7938334d63ffc23c8d1933d634bcbf995d52eca365c995941325d142c6b1f861124a242c42b4947f2ba63c3c789884d0cda42843398723310a24cc49c90b920a61a3cc0959e3921a461c78e99070936263cb1f90b11de615a4c0c50b1a0ae42c4cf15187a30e0fb478e5187b3d22642731c98d1cc6461ad45c30935155a0e6888d9325f236d446883d11e964c24af190e19b2648bc99796212baa46746cb931928264382a25cbf925d64c4cd3d93f9181a300460b898f17822ebc96e944b19aa5cbcc938cc919ba5a0cad759a1a4163b32893c9931e3a449c42099a10f1a39e42b494712f7e08bc126976f132a059c0b1836d08ca049c4c896f71e66561c1d299c2af7f5efca389127132a1194c525127a24e264aa3ac6410c76632a893d9a128e21e34893947526c62642bdfd07b33433c7424d89953342157caab8992b3433c7424d899528e20dac4f5898d33421e34bdf89910f6e53d4a7998cb28e23c744f5836b33420fec24d89952f7e26443db90c9049a049c4c7958f203211e4abe93e6af7f0fec4f597beb3433c7424d99a1132951c6a3894d710ae264aa38cf1d28e2265424d898d2a8e64144c95547a8e2265478e849b131e62fc4c9576f8f1a626488992212ede190431b9547048964163c688412fb661ec73c98cb0ad215943209a7da2264882c5fc90d0f1a2104c888e790ad2159488998bea0f718ac83d5471a8e25e5431b863f34fa51c4c828991131a21fcbb797950c7e190431b907f131e60c44c95471b20a264478e849b13d6641c902887f121a0fb41ed8ea928e25b24cd090c90ad62634c658127049a263c30889612eee22d4abe97faa1ff263c87f99e2aeef258423c977721224932c18d63f20ae3e1c8979830b20b6414bca863f0c6e69f4c828f1d2f2a21fcbb786370c8218fc4c6907f131e636c22390971325636ec82887f2f2a18ac320890d131e18444b088b5049a11d420498daa12f5e5431b863f212e64448c286ab33a941fe83f98cab1b7636cd3459059e3a27accd083ed07b65efa902cef31de215a490257bf849a049c23a8395053e69a2855cef70d5242aaa80c55f07f20a8423a87c310ae54dca8097bf0106641278ecf1d02d23c74a298f1d2ce22654af9837333d159c6b3899a1208a57ccb928f1cace341144c7861112c257cc78e990d2ce21cccb32888513261f0c9c7974520ba57ec79d90a2accb41144c796710e66157c87f95f31e3a64341fc82a1058a18444b08475299218ac48696d3025259949ed8fe732aa44b482b95fd1f0e1d8c7cb853122fe540484a8a1b266e3cd2b38d045131e57cc78e990d1326) (ReplayFast.packedGroup 6 0x49c204815d049a55cc4c6887f2f6e02ecceb96e92c96449c4c882a1072601347648f1d131a5edc093840902ba0934ab980bb33ae21fc73a914913253b26aca934f269a3b2475f81a905f1449ec299548b3af09340938465268e610cabe9023a046675a73ac0bb024e10240ae824d2ae65edcbeb922707da5ba481183952afa675a847d11f2cb25e8c4c9522782ea489c84756e988f211d4b749018a44753ecca99222a047049490694daaaab267c20b94fab29f0dcc79359c1931a1024232836d024e0e6c722849709224fb4a5599c1008a5794085994e9e3b3c74aaa9363132258f44c95555aaaa3c744c68409132a11941b681270736391412697b727e6408c1d297af255239d47c24f1d9e3a55544ca849b224e4d94a7e89912c56264a893cf1d2aaa26542488497224e60e495197fd25fa2644b1e8992a6cb4d94cdb8992a5fb102415098dd21fd60e64c99555132a449c4c697b721fe264441e8d0f049a119409381d51f52102459e8cd52416330459392eb17f24c4cd3d93f918021eacc1c91272aaa26544c697b721fe26449038cc1164e4bac5fc919f262669ec9fc92fd241633549818d0f21c63c741268465024e0754abe92a31c8a2cf424d890d1b8635442488da31b2640ac887826b03de07fc0f681e92f5e3e14af28f8f1cea51d483990df209e58c469293072bc643ec486896b20222c9c975931334f64fe4c5d9771187260247ae90d1175e46da87dd72f1d9a4f3cb10919d26323ff48598edf224236ecb4f8efd21f540ae8939555132a2634bdb90ff1a1e264459e8cd524163304606902b2e5e3b349c08d19309247447c09809187160e64c78c0f3072443c13596cd182e5cbc76693811a326124730973918725534a2897f30ad65ee43888b5320661e8490b980d244946de8db8fbca703364caaa89951e3a35448938cc1164e4bac5fc919f262669ec9fc92fd24163354981898d2f6e43fc68790e31322481c98495e30f56093423281272afa102459e849b1b86124424b8da3178248bcb10919d27024c646cb8ffd2baa42cc9978edf265644846dd8db32356687cb4f98870ad63bf496d8c39325143fe20484650542563eb7b94d0b21b1ebcb1659dfb3be049c150847531565acc1c95555aaaa6434b1e8992b21b264c4c88f1d2aaa157c89388572cbe1f0c3d09537321a26449b195551e3a157cb2f87a110ae264489387c32a6e18ac23a890d10fe59acc55958f0c56243443f966b0f86157cb2f879d2d561e84150849b07da43fca80974aab1f672cac7590d88ea643420493632b1e3de6c5599caaaab264caaa8f79230e4d8c4c887af2eda3c74bdc856b0f3e1e7485697c1081208e48e357c1a0621ebcbe091e5353a1fe48d25187a30e5db478e8f7925fe1ebc31d898d2f7215ac41e98090f421e7c3ce9881206240cc4c790ad10aa09acd3b823b1cc64924acc843f088e10dcb61887f20dd492692488851fa265248d290772072562cb8c81ff040a51dc0888edd242149263d79249249e24e4499908aa5ff3de49b18990aedb21fcbb65a9d911a3f442b49818aedb5db4893920b19822c9c9758bf9233e4c4cd3d93f925fa30e4c5d94b3230e4e0c66a972f1faa354478e8f791b862cf46008bc11b26591c2049a9d224e461c486976d240e482c6608b2725d62fe48cf931334f64fe497e8c39317652cc9c18cd52e5e3f546a88f79216e370c6008d932d0e4bfc8c3890d1e3a5a1c3d09a332456449c204976d240e482c6608b2725d62fe48cf931334f64fe497e8c39317652cc9c18cd52e5e3f546a88f79216e370c59e898d18022f046c9843f088e10dc24b84912c1a343c76693092bc6634c48696870f4223e4315993b12be20f43e1861124a25964b1f95232c6268bc49993e1025219241ca839b0cea0a8c1d083a70e4664f4b6091eb1342414c185927f0bbe599ac69c98f181e57248878c17211a3984c7f984925b63464c698d25245e4cac697932d2c424c3a97fd853131e303c8878c171cc2612497f93631a1e3464917962125c56a765d793632b5a343cd4e8ecd3092346491491b52aba54749955229849a049c21b8e4527da4fcc8e39229007608d41178e712566064a971d1c125c55836a0b82a12ebe58341d083bb074e5b0418297fd205e5864b44576d9ef24d8c4c84f79a30e3c747bc887f2cea243431d966b24a6257c3e193e92c8e1e74c3e8447215a24bcbb6883d2152049cbd499e9049a62dcb22839b053a0754c9e980b22aa3ea47ca9092aedb67a44c85093a1263e2a854c98f0e4e42a27bcd12719822c9c9758bf9233e4c4cd3d93f925fa30e4c5d94b31e3a461c43f890d1b862cf49058c011aa24e0c7bc976d29961f0c41e958f19aa303c223920734d6443cb978c171faa3984c2492ff2622343c3ee840922361e84a7f973eaedb364c6a8912724162c9c9758bf9262669ec9fc8fdd19824bf461c98bb2966461c9c18cd52e5e3f5478e958f221e30047bc8c0f182e3984c2492ff2996481c98495e30f8621fc4af8da31b862cf45e0976d299620f4893920b164e4bac5fc931334f64fe461c98bb1982461c9c18cd52e5e3c74ac7910f18023de46078c171cc2612497f8fdd25fa52cc7ea87c31aa2370c59e898d178210fcae490e1131a3de48c387c31e3a10fcae484651aa2449c9058b2725d62fe49899a7b27f2)) (q (ReplayFast.packedGroup 6 0x21bc49e87af33f1492e530924aa503172c1859280a4c7257c34b86110a7a507480886e124c5537682b94dcaff314acbfc4ecfabca673a87fcc0f164e2cec8fe90feb34747f460b5a07882e681a966c63725994ebeb25855f275d5366a6c898c9eef26448f58f769ce724349d051c79242481482b5049afa20e6acebc16907f65eb490a5a4fb49e3ee4d3e4f77b06a4a0a87fcc172dcd4cce7dc9694a13b148484e4ff38f1a3fca8c0c5690aca4602890d3cf1a5e58847d995d531ae4c647fe90b31dbe44848a68dbaa80321b49294ed1a65e3b428e0d1c12ae149a60909268af275e4ca0051f9ab7a47e291bc24d2f6648daa19cbaf23fa2fe4ac6539f931a215c9cf55fbabf6264ad52c8bb117a6a94a194f1d9e3a4ccc87f89951eee675a973c29d25cd675eceb90491325675e204812708ca5e748f9824d02ba67c4ceb957d27e6471c8118e731f122214122829d121609a4ba799a3131e0f3c7675023824e1194abe902327714096812974ea093049c23297db2b66214c2b5879728f21f043e2899120923f3c150890b2dd93dde7bb8992b1ff63fcb0f4f77a66643fc4ca8f770f2e58ac4c8846506da56ccad492a9336e1f048ed836d074a6884baf4f77a6663ddcb1589929eef43fc4ca84651eee4cccbf387970c625d2448589910542126cc2096869eef4ccc485879721fe3ddc42d855f2cba5bac4ca849b2e595baeb4388832dd53dde7bb933312161e5c4c882a1131e43fc4ca8f1d131a5f9c878849b30825a1a7bbd3331eee58ac4c94f77a666242c3cb90ff132a11944c882a12fce264ca93876f12d656cc3e091db26ba3ddcd108569093653c473c952d209e50a49ad90713555421e14b8375210d4b9e1e7974ea7db0934cf8976aa1ff4ccc9c18992a4fb047c93e53ef8d524fbaa6cc5cb29b13b16201839507363b141e28f88a6674ccc87f89951e3a049c204824d02ba55cc9f650ff9e3a4ccc87f92e72c7a264a973c12702ba1024126957327da108c4c6804d04e2264c97392bd2a914b9e7278e5325cd392e7248e4b26355526b1e898d04e21edc21195490ad259242b29867223e1e843ce999733f65662aa4d63d131a09c441e954920661e84c3396bf202d4f561dc840127a95ace15482c305f959feb3f8f88abf71f0c4b195faa3bf477c4c750ffa6664d8c4c85867931a0134cc28e7d30cd43f6cc490fca6674ccc87f963d132543fe78e8127081243fc4ca933313220a8423a8393132611d4093824d08120574ab9855f2252597c3e188570f425acca9b98aaac2b5964b0a59ad8c221ccccd650ffa66643fcb1e8992a1ff3c74999899108120a842328127072609340ae90ff2afa4834ab982c7006a40bca6290a52a8143c6232924325920de4d2f90f0b31307fccc45821aafa3a7473398212e29617e42b94d6a6674ccc4c9534f807609349a75a8782ba093409384092ae6675a98ecdb31b6a46acc4983cd02124c72809cbf9167a404c6008c17131a2c9cd438e6130be3e6c94398ff204d697e05e9a5ea04b60fcb8d5333931a4ccc8129991132a433c2b590312b1e2642812d333219e263478e90252c2257461269a84a04b66444ca898d1322563e150846508125edcac74fbd97f2404c60090151f7a409473095d1237d423ead490d6a6673c74cc8899526660574847594f8936653a999d991132a263478e812708125edc126815d227655cc05d99d6b4bf02ecd2f95e4b50f404c6008b27182e3984c2f9a87266553167c494c5205e3e2475f928ab32366442b5943110fe3c744c696e9131e09dc02697b31326257c3e198812ba621fc4c7899312be1f0cc3e97db0ad60a840938409049a66cc74091bb07265dacbc596f51d7e53acd1f8ed8aba7264441e95492ba63f5cab187a10f3e21549228e7d215a41dc840968f1266569cc0c924729f64a2c4868e9b1fb6434488a88b7251a1f647ba92a13001491e43f895f0f8661f44c7902f22b25b3412882492cea3c243cf879d248d664678e815d332149569929254b3235ba44c7898d3322433c88f89930f421e343e184093196592cb08882d132250a4cef5991a8625ba44c7887f1e3a263402681270812632cbdb824d2c9602ecab9999130c61e844ff95491322243415084752ed65a1c1c998711d7e06a417c58638812049c4c7986313221edcca88303053a0bfc4c98ebf31526432ca8d15532a25c149635863849a102409382a108ea66ccbb583932f16618aa18d6e91e3a21fca1899d10ad64354867911f13261e7c88c99ff2b2143560b090d4a86305844c7898d2862632c1f6964b21aa67a48679a82a1ab0fe420e82c5242a263c4c68277009a4354ca9830932a249341fc898d04ee0a8423a99612d163c6411380bb017a5c02926c9910f6e493423c9127024a3a8ccb0906529b60b4c04983ed2aa6489a893c98d04ee01348178f192b9602ec05e8227244d5ba6b74856b1e3a5ba489389930d4e5e8a893c127131a01342328e45224e3b24847993f04e209340ea8e711ce64912764ce4508ca102486795d313261f0c4c88f55054254dc9e5935926b63e12847c4650812049c4c697b3049a4f4cbdb957303aa39c4ceb5127afb6264ace8c2c533a15ba678e898d049a6a1478e898d10fe049c204815d049a55ccbdb964b0176675cb74912713220a841c9908f1d923944b594ec99e3a) (q (ReplayFast.packedGroup 6 0x1eaca96898d107a5edc59e852b286e3d9cbcb97e935425d9c4ca5aa19b46534494a8cc12e5e3b349e79621353e4674aea9aa11a5e3ff4c3b90b3281a3b7cd22930b280e405294ac7ab28531e34a3f9a4ea9a310244ca8f8f29a15786be9952d131a3d644ca95e128524e8c72295e4a85326444c987ab2fa61024a96898d1eb2265441e890d0a5647641358271131e18444b595892a7658d429a942908f225344a3929505464a84c888fb930e62214441839d2eaa603cc40982ea85354b44c6826b131e264c308896b2c6a14d4a9d958904e247644c887ab107a243429592831ece202440687f30fea50a44c889930f563d644ca883d286e5f4cbb35429b22222b4a148fb9313a60ba950c47925420db41d2839ca52b14d4a9d89910f562434948880b10121fd4c17863f0c6e444cb189294abc354b44c68e431c8e5782c74d56f31d25762a14c26b23b226442958f670ad2159488986112eaa3ee4c15942934964fac7c557d390da5f4ca4996052eaa264cb2393a6afbf22ecbef5493afa626444a7886d2a5a26347ac8995107a24344c7949323a6591ca4e87a10f2e264c3d5956d286e6154b1b964b0aca5d54a3a98b10c1a5a94449971b30ae120c7f556379322253c29597350f565f4c43695d932ea21543f987f12c6e1c6c38a86b92ad256047dc56379322253c295973510121eac436890d24b26004b1b90212cd15276c4c9584a92754b44c6898f04d626444a7886d107a243429593af1326524c3d597353102203442a96c5323a65fca0d949d2fbe60042d096691ea64f2285bd6212baa6a7ed4f9aa11ffa42dc8595779ad3e5de28bcd179103e5fa27accf593432264a7acc991107a264443f952d2a96591c7ac8497092210fc21b8447132626344c7826b13225384a0a970910fe2434295895f26a63e4cbf58f571e2e63dc049925d32f2583c4564f599322552c4c7852b29c225049d78f5926a6264a7bdcf7b0cd95d0647288e10f3e444acbdd97b2e814d6ec45997ea85317c4cbd50b79dbe4c2cb5790b71b46500aa96c9912c7a264ad36d1af143e3f9ac4ed59711aa6272950c36d207d408630388b8afcb250443f90c521021a7cbf25a058d326812ac6d1d90e5a4e8ac3fd40d354d512e42b855f294a5bcca255569901a2024ab4987ea15b1f0c43a863b283642b2d53d15d30ee5f148e09aa6b0233444c3b525992964962768cd512fb658f4660932b1a22642476897c5238258847d9914c9ccf3ee4a0d53b1a7623e2c30286dcaf8b3494be24e9d881211940938e9d1cce55f4c088f88a74f26449d397d32c2d6a9eaf19621354d4536c6b93191ffa42cc76f914d261547ee9e78ffd2c4247ec8595aa7a33a54d47f0cfe126166a9a8fdd19d2ef34c2c76f5223a19e214c911528189d24a02783cf011e0e5de2b0dc35504c2586a855c9951de642aaa88d5e71cde5442b57cdbd2d5d3f866dd8fe0a61736ecb574ffd9b863ff2972cdc325c93f567ea930aaf8b5f1498550e3a1c64c2a983cfd5260d4c267ea9308a3fb47f48fd588db11a47eac50d8a11a356a96d52898cb4f369e4ac65225a44a2632b71d6e320413f265078fc8a32f465c4ca56b1ab7a5ac2a9ed6e32a795bae24d96eaa75f15ac9d7510392be440a9f4d3e913295b1631d96c4ad335a644c65527aa4e264aafbc8f92bed67ce35099f2b4f33eb4d3c50ad90ea15ac74c90ad310254849504f17af6e10249e58f84abc3561c91d52ad9d1a46eaa90c93112aa24baa55d7b729563e12c62c24d2f42535403e9586a47f3e3c29d8f85247e046cc625371a6e25482a9dc91124a1496642188f124b14486150846308124f2cbdb9034a8971a6cac855b1ab12400eb1887ab2ade51fc7c38757200656c281dc64520756126150840930ae62e2ae2c79d0f3e1c9c2b595c4b15f11a415096f7081262e4ac390c89d1b21047465927a41633545938baf203a4bac5fc931325e64c0c9fc98bb324e434c7ea8d511b863c7490387ab2c7a4c1c8c098af19826124995944b1a36448299ccf85247e4ce2bcfce8b2afe4eecbcf953b00764ab2c6cc109080a267aacfc8790c16567aa11c49b336e56cca1198d8a5930c849644eada6563b42a90d5e52ba140262b4863f20115fae4c8894f2fd5619e1389866a93326443d5883d10ea24f4b1f93052a461aa4ab7947f1f0e5264a9056bf849a1eac41e93712e92574481988292bca1e84b5f500989c613c480455f9a1466182bfad7f513215bae1be96eaafa726444a787b52fa54f5620a831b27a95b3ecfa91fea303630c8c099aeac1f263c135848331ee583cc5692c1077a579404996cf2bae57e47c4810b1d5a5782944c26b27465224c5695e520e24a22a57d4af1e2d65a61be9968b0230a74c5c52a18c764a84c085375a05e4da2a4bc29b292d6616a509452b25b13dc8055937931e09ac211804d02765744c9b815d01c264b41539984a5835edc960561f88ea0a8420497b7315a049cc4896f72c3e41c49ba985734d93faeae49998aebb5d747f558ffab7263fa878d35925814a062799280ae5b13949c94fb78ad61abc7db4fad9f5a69eab75c2c532d15976304896b1182242c436942cae93592c2b5913aa4c71ccc93151db9fb64a2ab0fc875335d39ce4c7872710da18ec739524b932a492c9274fcf932a21d49275269825e49a2cfcc99512be) (ReplayFast.packedGroup 6 0xa844c790ff131a243443f8ef922424f2c9a290ff131a3d644c99a191df2448494497b72712257c43f846308120a8448687a10f3a5d4c9a99761088e67a2bb0d3cb131e09aca449761268e69cc9e396d31f1222b4048927930394d1646e8641268a111ccf45345af6e1024150826b2df64ebca4493452fba39e4838847d090251eccd24ef9a7122434cc692cd0d423be2944c98f343226349c487c312be3d64231840905425bec486928906da557c96094e3092e3e3cb07933f259a3be6b5d96311df2228cd1e56e797822c9c96e9a7b181e5b9cd2296cf334543fe4c9985f1326686487f963d10ae157c7ac97e5110a220c4369a29224267f2bf2ccc118722c9c9759a7b215e62ec7ac898f13266864bf2969319aa5cbcc568da32fc652ccb1e8d111aa2482c42b8bc1175e4b74486964729ca591c7ac898f13266864bf298ad10ae2434d33911d1cb153966c98eff1cb21e84ab794e511b943be3099a5d2e3567f699b99fd30dd3bfe77f8f0327c643bcd22987ea23b1e848ea94e52add39666608c39164e4bacd3d90af31763d644c7899334325f9487f969319aa5cbcbf194b3315a10241508e592f6e09ac5e08baf25ba2434ba98d25223a5034d2299f52592049c9a39a5d2e36184cbd7981f206a600a88ecf5908125d4cb1e8d1124163b344c79a19315a368c23182a11aa2157cc3b97c5238258847d9914d1a5e575469d8d3d223a3d2c1a485cb024645541269a031f52077a99ed0e33296422469d8d3d2b764cf4d2250ffafca264c42b855f290e263cd0c8baf18722c9c9759a7b215e62ecbf18f5921fe4334b26990916762f04607898f164e64d4cfb97e924023e6c041824d21e16426c2f94bdac7a34446a88cc1314e4224c568da3297a6424be291c12c423eccb1e8d111aa25a4c756914ca1e3049cc2c5693ac7a157cb4997e7208e61bc442886d33f962b6d128eaf2abe62b4190938b20e24cdc8785047ac8e686c31b950ea9cb18dcab257e59326215c2af9a19121a3d6443f97e522521f0c86293892a6e5394bdb965f2b221e847c8860d0c6e4b3434f9047206a1024094946b2ea60a84b879024a9cb264c42b8f590abe1f0ca9b9389218a44a44af97e510fe686448690cd2cbe56443d08637259a1a7c823840929ca04a48f7970f088e3cfcac69060b513588469797d39f6657548a6d14d2fa543364c685c921995696aea99351a5e4cacc5058d7b1ae4c6497290b32f9e4c2cad296aeafa7364cd4f4f59932224347ac862b13265f4ca2095892c626a24af557d393265f4c7ac907b2a5a263c7968991107a220444197552e5a444c7c79a191cf223543d09393007e14acae387ab31d2213442a90cf110a263413595f70e2e18ac48684090ca6193cc069437128e46ec7cc86072962231c9388fa10d6a0c2cac090510fe6472aa58c98d132214ac7bb91331ea652dc33a95cf296146ee4c8883d1cf21e849c9803f08126034327898d2f6e1c5c29598012b8e09ac3d5904b34c24a44091811d05463e148dd90511f120244b8b95cf2b4259cc1788673250a10f4cbc5437932220f43d59a19286e6102796c99334325f4cb2389911eb22434b43879d0f4218acd08966b32762394a96898d131e09acb15907b0922125c3d595f7107a1c5c29597b70cb21944bfc859b2c965d544128f910c1a417c796898d12ca255c89995d7012639147c24f2d9e5a2634bdb826b1e2a178433995d722760574049818d049606449aa93471dad3cb679686bd131a44f43af93211fea57448d74f2d9e5a599abe9c99313221eac7ac9a1134325f4ca2095892c6257ac44094feafa73d64d08899313221eac41e9a192a5a263cbe9888511062204baa882d2e6a20b44c887170a566004442898d121a10247b39a61252a11e481f945b0736120c151940f0fde4a4294ad43730815f4e4c789911eb218ac48697d311c953fec88836d0eda25ac20494ff25c20a8c1e0974aabd7510441e97552e5a57aad30da6113213d9e0c2818d2ca55cd64c8852b1e621fc481f9734afa720f49d7865927256986826904b34c13d66a968b3d131a24344c8852b1eb2482c41e97d3132634943d5962b1ece5624a9d92951982578423c894d2f2e364c6a88d0f1322481c66a8b2725d62ebc80e92d31fba30e480d93033296578c4ca836d31fe47f4c5d972f1d9a4f3cb109a9f2baa34bcc3b940d2ece5afc1518bc125226674405880922f15e5ec888fb92e825e5c88988d528fd5e5e361997aabc326444c98f59132a57847b386110f565f4c204952d131a20f4bdb890d286e5e5cc2197671329610e7228127308653c49dc9841202e5d3c222971b30b663427b3cf59132a26444c995e12c5633546a88491092e481c69297d30812364c9058b27175e4074a968b3d131a343c61c92eb131e303c85797e331764c0cca595e31ece11e4adc8f6708f2263c7ac89951322264c3d597d3081254b44c6883d2f6e24342958ef71f1e1594a6898e9268e0a8c14b9291327a3e1496095870fde1fc43f997af023a5604309971529b61adcbe88f1b2ff156e694a8cc12e5e3b349e79621353e57546979877281a443c0938e6133462d4c5a895b90222176c087969f1d0654d46d1919d1fc13d9ebe98d931eb2354468789911326481c692962b19aa482c61c8b27175e407497597e32606652caf190af3176))))) (q (q (q (ReplayFast.packedGroup 6 0x3d64d1996870cb21e84b8899e91e7e4cdc77f859d0c1a1aec82f577d8812157c42b82a1110a220c8f38eff031e5df49a44ef9b42266364c78993343266349a2957f1eb2263c4c99a19331a3be4d1290af1a221eac15092ab121a4d14c7097b7206a0134436966f200663a47c79899219e5944a318f311e8622b444b866532fd55fe0ae82692afd59be436890d0c1a564c44b971aa15f264cd0c898f331a4d140ae8269215e55feb888e4534bd42be61c8b2725d62ebc80e90af317633047ac957f13266864b378cd52e5e482c766898f331a3be4d128da32fc652cc204934528163544248849710da699c6928fd51e964f3cb108fb3229a57546979877281a691480a8f59268a264cd0c998d1df221b4b23890d2f6e263cc70815d04d25c4481a82a101765794b28934720e23e4c9e38f311e86439c44b98b0a02b2cf480a511d921a44727a5c15d1e964d7c7454ef9932668647ac82a12afe111c9dc8ef913256636cc68d931eb2263c4c99a192afe2634150846308125aecc568da3198230e459392eb175e407485798bb2c7a34449a2940b2e7a691484498a70abe215cbf194b31aa2482c866966f19aa5034c3b97c5354e4704af1969f2c4256ec8a695d51a4a34bacc6c99310da66348238cd4b31b21b47ac898f13266864abf898d0542118c20496bb315a368c6608c39164e4bac5d7901d215e62ecb1e8d11268a502cb9e9a452112629cbf194b31aa2482ca0698772f8a4704b108fb3229a699c6928d2f2baa47cc7a556bbac7a157c42b9a190f861124223965f2d5654dc3d0879d2d7666348bd5015a02a47cc8ff555586aa0d44a9b8f092aa9602ec058f631f1555fe9a2898f04d26472745ce8b2afe3d2cb48899f025e681a9a2d34520f63d649a282a113266864231862b121a48ac83487a113fe5bb4d10818f05b541a69158f59268a68448348993343222149a4522b93263d644c79a19268a684483488851102220cbaa922b0e2e4cdc77f8e79219e1e84b188f8f0a424274ae3803f131a09ac15084630812448478b96d32a824d5c81782f12b9d41a64c7922b131a41a47ac934534220a844c99a190e2e18ac48688e511ba59ac3d0879d22a648ac4c68f59132668649a2862b121a23743ce87a1342259ac834898f1cd2592cbaa860d2d4e417a734d33724563d644c993450c56243446e88e5342259ac834898f1cd2433ca1d5153a2a65824b1397f92c965d5430696a720bd589e4c7826b269206440c38f3f04895a9e13582a12f6e5d4c8909a252e365a9c8f3974f268e673ece7983ead4f06140c69a14a8771e844c6826b0542686423187170c562434bdb97530cb219448909a25213a1674a1d96311f521834b53971b0ce6589cb3999e09cd3264cd0c8f59268a6844915862b2a6e26344c7890d2b524cdc47287172f6e19642ce8fa92d4e4d1ccf4522ba68a264cd0c8f5910ae157c91588831cd21e84aa29a8e9cd3220c77f888534224d22915c9932416157c8348c39164e4bacd3d97e3215e62ec66094b31eb24d14d0882a13432118c4c78d930e2e18ac915890d1782239446e993b2cd6686c3d08cd52e5e39a447c855f10ae1c5c315890d266e54dcd14938d1d5e1834891971b0c9a5064465943b32825092734d15305ca5824734830525025fe4cee91b31a223544877849709223aec6d19aa7281a691490192c91c8a3c5a877cc39164e4bac85798bb2e5e5f8ca598ecd2612578c69293cf2c426a7caea8d2f30ee5034d2290ef24054d262049349031e479a75dc98f09063aecb859167276a099492d50699eb24d1415089933432118c4c787170c56243443f906912be1f0c9c488dd11ca64ecb3596310f421e7447c90c50a42159435099f326a62634d01892f20ee09ac49a9aab219e5b7c42a905322663d4cbb49108b55754dc1728e6931566aac2219156b5576aaca3584412dae40ba877c191030e594aa89c90d10da544a9a2c99334fa264cd0c8f5908c61024150898f268a43bc4428883110268e4baa91ab255a639452c8efea1df264cd0c84091eb2118c15090ef2796263c87f898d268a6894bdb826b121a591ca44849723565d4cc7287a1058641c446e95e5012618dc72f95651f5d69f63c68e8d0aca15a4d3e91130c6e463c3d199d89dff4cdcd1451ab998230e45d790ff131a2cf48d58f591326263cd0c966f19aa50348778d93268a68946d1920b1aa25bec77f8d251a22481c8fd4eff9eb2264cd0c898f21fe26349a28d25198230e459392eb34f642bcc5d972f21de364cd128da324165f8ca598d51167a2f045d792dd1d9a3bfc99e96e72bc65034d5398773126470469795bb216d59be204879710a6411ccdb88831102444c7dc9755345259bc99b9712a3572f0459392dd34f669149f196e6a3f72c9c9759a7b2fc642bcc5d8cc129663354b9793072bc62f04607898f22ba47ec9e78db31b6a46ac8d99621079a613c9fd95a5353d43be7ac898f1326686487f898d268a6894486886d2c8e43bc3d091d5231e18dc451889733b25c6c7c786132f5e41c2877c993131e686487f898d10da3d649a29a252f6e1024150890d2592049c9a39a5d2e36184cbd790351e663e149e38f42a3f745747ea9aa72bc6344498a920723f55226204826b29124d1c8cb97af023a43bad12da252abe0c849605345932668647ac84630812) (ReplayFast.packedGroup 6 0x61a493e903531715d367ac898f29823c74ba6975b08d2624431d890d23aa21b4c2897532cea1e743cf856b131a1cb48568e531f360c0ca6993371326620cbba939f247a56a43e28f8b2342699cb3996c7075a59fa856c469339569ee7ac898f29823c74ba6975b08d26844c489a130c7624348ea886d30a25d4cb3a879d0f3e69ec4c99823215a5ebc4c7919309060eb4ccc57af912e5c6c30997b730d25ebc841582390aa608ad3dcf59131e443c59392eb17f24c4cbbf8c0f34f64ea4bb88cc129823c74ba68cd52e5e5d6c2349a1131222ebc43696750f3a1e7c2b5919f25f652cc9058bc1131a2cec8c894870e5a5ce4a06915d13265fc49cf90ad24024b5ccbd8ed0aeb73d6478e975b132267e44c9575ba9825d6c7ac920b131e443c59392eb17f24c4cbbf8c0f34f64ea4bb88cc129823c74ba68cd52e5e467c97d94b31322264c9038d0f34226684984886d2cea1e7c3ce90291aa258f459e94512e725034c3b922f2c424b2c6928d2f2baa65ec8a6575b9eb23c74d0988a5024e264441e886d2cea1e7c126823927e65d6c7d49a7531161be4cc38fb4a983264c7ac8f1d10da5304cd9899512be1f0ca3e88a1231d66cecd989931eb2243478e886d298246a4126898f08d2102409382a12dee61a4bce98a334ba237432090c91d3a5dacb8d8ebf0c265ebcb0559b39eb2264c4c894c11e3a5f2c436949ca9833d6478e9a110f423d644c7910f164e4bac5fc93132efe303cd3d93a92ee2467c97d8c391cc259349058bc11e3a2ebc12692dd13261e343cb879d19823354c53940d22ba102409394c108ea66ccbbd9753339667147868f791aa262849dd933706620ca48e093091a22588496594bd31722654bba961f167a368ca8e8ead31ad52f65e08b2725ba3d644c7910f25d62fe4989977f181e69ec9d49771233e4bec61c8e612c9a263459d97752a3a52f44ca54c19eb2049c126840929823c744368991107a1eac8be98b708ca4fcc10182011f5240bc9ad86410c6e3ee474e90c92eaa3e3cd338f8930424d1c14e898d2362655c95858b985423d64093824d081253044868f1d10da61a4c5c9a5d1ed25c6c7c286132f5d62866608f59131e443c5fc8c0f164e69ec9d48e6119aa50345e092dd241661dcc508d11265658f47a65351a5925edcaaf935129553d667ac952f1f31590eb2193989f333d6431d8f591f321a6434d9a630812264cd0c8f590ad658c473c883d1322118c15093cb121a4e648278f8d206a49d27cccf99131d4d664c89359206a2644150946b308d3e664c98f592f6615ac7469a1934c6102448694a5131a5edc7cc82a1224265dc44199870c1a566c09487a123ce5c3cba79753339d65ded318f59294a26344c99a191f32448423182a12f6e243438697a523b25ecc2b58e8d081245b493a96d30f4258c4cbb8f8f0a4245ec78b9a031dfe69cc86792249f333d64a52898d2f6e1c34bd287210e5e24348ec89932f6615ac746840934322644295883d0f56600473c98810f4265dc7cc8123209a6984c1a888506da45b47ba9218a2db413c8b69346b4c73d64a978f590c76698aa35d46b205d698e4368f5934c61a6434d96312ce9698e7ac899334321c344c79a631eda5e9492c9a25218165de204856b0e1a14ac41e9977242e40ccc069224a18321b47ac856b13261c3448696752182494cb2395652c62229444b88a10a4265cc820971b20ee58ca92ccf590e1a4964436856b13262644295883d0f5665dc4a7903131164a0c7a98855243247aad31cf5934c62632805c56b0a421f14cb958f1861200ecc7859cfa68e673cb8d597ba17e368aaf6c86d2bd93dd67ba860d2e3557b64c8894f2f76413293ace791d1a20f499b9274b513354473c8e8d107a3304688940d23ba61dc9e79a88afa75884be953459f664532b05d34720e240d4b054f599eb24d14af6997aa68b264c9a295892c0a63e4cec4f59a68a264cac4888111065d54d0c8f59201621b4b188885224269f473c883d33f965ee4c99a191eb20a849a28611121a5624805840922424aa4c88971b1f72402c7ac93451326686415084092f6e448423193cb121a562446e9a7d32f61e84094985723ce5d3c1bc93471d9e60faaf6d34513261f0caf693890d2e3d64150890d343256244b5900b081269f4a6e97512e1604a41e0997b1ebe4b82a6ed7b722420a8423184092796184448699112e3653747dc9585302a1e84094985723ce5d3c1bc93471d9e60facecc86d12d6591cac2918f33b21db444992e0a0173d6415089933432118c204900b279626349a2954b2822457c954c46306da5c2c1d292a8a823215c2af83212b5240d4c2f9410aa970a84d0c8409131a215c2af954b22521f0ca9b926334ae118c9e5836d2286597c81a87a126b1457e4c6853d10ae56244b5855f121a3c2c39990cd22be6444889982b20224ec2805c993268a263442b95890abe41748055a1b931a4174436853d10ae25ac2af890b0f2e1dbcd0d94d92cba5e6ccf38837354a50b479e92391ed61ea2c96d92d1319498e43f898d121a1ccc91e9262a017263480584f72c2d4d164c9898f268a0574cc6826930f65c4277cd893261566364c9998d34223be4d0c93452afe263a77ccf5913266864cc6898d1df25df44868ef908124d140ae898d13266864b1e855f10ae663438b898f04d2)) (q (ReplayFast.packedGroup 6 0x591c8ed973d0f86428c982889132fe564cc5896c5252611242239361247d54ce23495332bbe5b2aafccf5918725fdc78e886d2c8e5cf48ed846913260934a6087ab2f961e74afc8d25315e368cbd599271fb65e2cb6082a1236162be7ac824d2abe62bc04193f2afef264c823cf591e3a21b482351dba3b63d64d088f1ca3b7264441e8f591e3a5304b9e886d23b615acbfb899312d61eaca3c903322d2620c818991f0c1e392caff97f51f2a39f63d5804d2f6609c486e8e7d205e3e249118eb92515392eb9e8e4b2f66619abfbd1db132220f4a608f591e3a21b4d0996750c761c9cb23879d27ba264cbfb87ab2c625ac4c8f889f2cd1476eb9e8f59132220f478e94c125ea5edc12691db009a09c4ae89749323a02ec2488497132658f4b088e7920661e7c23292a3269e572cbfe8f892c7253ec14e8ef734c9476e6a88b2725d63d645fc9313175e40749fc8c3931764bccb9e920b132220f478e94c125ea343c4368bc125ba264c4b592072c7a1eac59e91db28465264d3e8cd51f063304b978ecd307a69e44c88f591e3a530497a824d296a190474e54b59322264c7ac8f1d29824bd43d5883d26b569e66d19a671d2647fcbfa9a7927f65034a5a9877265648bc99797d2af973d6478e886d2f9652728edcf591e3a53044c892f5107a264c3d5973d2d8a4d6e12693f31f524d6acdccf5908d2530478e886d2f5666e48ed53f5a9825fdc7ac8f1d27ea40ec485896b10da239446e879b22d65ac430797c2ac5358a4d42573dae7a3d64d088f1cae7b2634a6089932e7a26542af97a32cb2597ab9ed73d27b2368c7ac89912abe11a4a438f59049a0c84ac38e9ca90f54ccc57573d932658f44c652cba05e4c929ecd3d91eb2684478e53d993264f644c9898d2c7a34446a892cb1eb22c9c5d7973d25d62fe49898b3b290e3eb49fc919f187262ec7ec94332c9a617c66098a7336e264c4c68f590abe5304b408f1d10da5dd43e1965f2cb21e74a908f7cb36f66dc66a940d1a4a47029eccf591e3a53049ec898d0abe1ca49cf93670a7a4714d1b968112d621b431d94011e165dccaa892e1283623c489299309e3f3d6478e890b1e3d66dea608f591e3a66dcd0d4f7d9086263442b853d1efa431ca1c90851ccd4b2e4c6963d132162f648698bca9833d6478e9a11298147069058ecd21c64704c3b96211a5e4b2c8a682a108125754c2b93baa983264c4c794c12dee09dcb258f591e3a21b4887899508d253b402698911eb2697c78e886d0f4259d2c48d89124d204848b99159121a3b54cc4826109023d0ac48cf59131e443c4ca964b08d26244817899334be5f6ca608f1d218611f424082a1024e1024c23998930ae0d541a88f8924ce267c1e198a2a1873d644c794c12c96264c8879a5f2fb626542349891205e5bdc86192c92f6e4dbcb2850c3932a430c19082a131c21024c6e9196a6df11149b79034a9db697c7ac89931e3a21b43cb94ed24de543ad2fcf59131e443c4ca964b29825bdcae89a5f30d2049c18f82c31ed24fb2887c993221e4fa47ac8f1d221e3a642b596f729823974026898f13261f0c4af82772c9621b42348e8d3102441c7ac910f1e3a21b43d09674a20f441c23e8481087e586cc788e5b02422434cc48f429cb73d644c7964b08d262448178f891cb6263c240847d0906264cb2594c11eb23c7443695372aaa215476c8f9d121a5fba883ce5d1eb2263c4c9964b08d26244a6096f704ee4564817910f0ad63a3478e886d220e263ca6096f704ee3d644c987c322b240bc2b5895f2c963c74436835506a24cdca9b8fd729f63b6498d890d082e10947ed88ad1d6e3aca883d84705363e24c2897529e873d0c7848fdb264a0bfc20b9106b1e30134c78810b31b25d4a887cd252dee530472e804d24162c9c9758f5917f24c4cbbf919f131e443c6078baf203a4ea4bb892fb1f0633544c987c32c963c744368c392ba247cc12680bb1cc261ec6a8948321a63304a06915d1faa4704b108fb3326645f4b168d1108f261dcbc58d2f31ae368cc9b84232d660ebca5558d7a98247cc4c998d7024e5754cf893bab26702ecbdb824d009a263c13b8469089210fcb7d8447092e5e2c9b78f8520e20a547b499cb308e64cc202835131e23adc06a925e9cbb4e0c4c956f79eb226344c796f7132a157cb258f1d10da264c42b96a30f86597cb1695370f4211e42048f78adef3d6478e9a112c963d6423494c1131e638409384092dee4fb4bce8e5d2c1547069e791c1240e6042933c47d09025a442048127071266244cf8f0924cd3d0e7a1898eac9726447ac8f1d2c9645f44c9564b9322592c7ac89930ad620f4d3d8f1d10da58f48188e790f4265f4486909eb2fb15ac41e90330f565304026898f04ee5ecc0ae97b732fa47ccc6f8e7d24464d548d85345ac424d12d3dc991131a58f44c9564b9eb2263ca608269132220f4126815d048a592cd3d975b009a264cb1e8e7920661e842328409024e697cae596cd2ae658bad3dc991131a58f44c9575b9fd2264a7a1d15924d2230c7a15267882e499aa60cf591e3a5304afa94c12eb64fa44c9575baeb63d644c794c10c76243478e886d08d26844b3a985134264754ba9989134f65d344c9966f29823d6478e898f0c765d6c48691d508d26244c24566f912e59bcb8d96310c263e3c11c97b73396) (q (ReplayFast.packedGroup 6 0x34bc68789911aa2438cab895e32c424d148ce95d5263234ec69e95bb1ffa2084bbc90b2a177265424d90bb07060e141f79678a17742ec7e490d7131e0b144ca849b21b611f41ab83f9054255ec7609759328e420c18281791efe556a773c03906123b9a86bc9952176126c86b90bb1326265424d990f2786263285dc9950936264416290bb07fe05a41f897ad2f220a5c8eb50bba176264c4c78991318e58f44c650bb932257dc4c99a272a7618ac3d58995093625ac308890d217650144c680b120c64764d2596351fce19d4b6a85350d022134b6f941927a2445c7d1540592d61eac39988571e0e50127e4c78d132a05a47e494451326265416289912df605a401e835709364b54bee90db1e124da2a22d4450f56264aa22c99510725114d405557ac92555c4c654ad931e54ec4b186970f1a1f0ca568ff31d1a1624ab78583231e24bc42688ed23e24f44391929921b2198c32e921ea443094c058826b229e0914c3686411f26488444198a2a5ab643c4c680b109364b0ad46c9950936093cd4692d4b1475d54746572b932a11a4b9552618c562434d3650d7932a0dcc86b90db06420c7c0f89260a59b4e44ad6520f8c82483a9d1d90f131a263c4b586110a6a58d49d150bb8e4642ead46da8d047d4f0eb7e817b02f24e6acc7c9931eb2663cd0c952f27864b34beb898ca787264cd0c8f59331e54bc4c897d7132658f44c652cd93264b34c87598fb31e263c4c99a191eb2126c96692371319663e4c99a19131e663c9e1898ca46f3d640b492372cad4b367ac89933432126c96699950abe2434b0091d904d64e7c91e82a106e6440cc5198413015580612681692c024782966c9932c7a157c42b9a1912be4b349d7598f932658f44c853af93263d649d7998f22521e34be6598f9326215c7ac846306e60a84cc79007058a4d6499b882d2eea423a978d1d925e14b364c992cd127e1f0c99d943d0d425642800d001131d4f0e4c989910f563d64b758169107a0b14486849b0a5609ac9e1948d22c20dccceb90872e6a0a8c948993d22b61fcc3f790f531d664e4bdc900b2c6163ae7ac837302d20ffc24d97b331d6579412186131d1e098c1cd98012fa145864c98991291a21543d598810a56253c43691612bda65d440687f130025f7ca8b55ed921a264429595ed1325595e12681692ca55286a50823eacab2654b4e896110de23d4315890d2caa4e5cb2c87d11f9d3fbe41e87b71fdd421e8438f58ab8b21b4ae29656a7bb5b149ee52efa53e4bbaa88d511253d3d667ac8f1d29824d6c3d09a0b132a264cbd186ab0d526762d05cf591e3a68447ac935b0f423c7443696751eb2682c234935b05866314be582c72a66564c9058b2725d62fe49898baf203a4fe4b7d824d1a22264c3d08c3925e662ec823827102ba557cba495d1323a48ec6d18e7930f6579499b8cc10236623ca5999f1036a06e49a693bb22020a6c93984492b6e5f9c9b78d2519aa3034ca590133511411e61c8993208e3d64d0597cb26b60b1ca998b27175e40749758bf926264bcc23482c3318a3eec66a8bc125ba264ca60953b121a4fe4c5d959324165bec1268d110f423c744369647231e474c8ea911d11e223ac66086410c6e215cb97923b33b22cf4766979f1f1e1594c1e9071023607547d490851a4a62bc6d19a67351247fca1957cba6b61e84be58992b41726449ad87a12f96264a91dc273092e48ecbd99a0aab274d6c4c6899310ae3d643d08f1d10da55bc3e287c12b094d6ea608f591e3a4d6c4ca89932f46596435586a933b14d6e7ac935b08d2564ca608f1d3422631418f829506f250aa9adcf59132220f4ac98f1d342209344c987ab08ca4d6c32097a0ab273d6478e9a112b25523641e87ab1059564ea608f591e3a564ca4695931eb2476c78e886d13265f6c78f98512ea55236a4689929e3f264cac997db1e3e4fd4b9e8f21009a53044b591db1eb242d42b58f1d10da0934138815d2df65eccbdb9a0b2a66125c8178f890536611c1a893371cf2558c3cf95bd2636433c77f8f910c1e5c7409496612372565403e96911f0a0a9476d531ba63658bc17f8fdb121a4d747c787c50a764ce278fc9931e3e564a9fad4c113263c84ac9856b2e7a3d6478e886d107a40cc9fa91692c7a40c430786a32e3a04a4cf88e7c9e43564ca608f591e3a21b4d0996752c8e1e747909593298215ac7ac8f1d10da591cb3a879d2f6a1c24ade863b121a1844b9e87272bea476cc289a13216a264ca9d90a726a23de4b8d9845266e2254426959f34513c864ca8f2133de227cccf5593a3b65cf4a608f591e3a09344c9896b2b2609c40ae97f7132a5e8c3e19659342a51f4b1494f3223e597c73c84792b964cdc8179847052a0a6ca8195e4afef3d64b9e91db2fee564caaf8da3164e4bac5fc9313175e40749fc8c393176335412689932e923a34660972f1a4a09c4c8e84971aa244ecb7d97b725e63e0c78e886d260a5cf4138991d092e0934ba491db2df620f4b5f903333714c166889a6733724c148e091ff06c6039ca068b3d1f79557eaaf9370ab27264ca608f591e3a564c8ed8f592982184448689931e3a21b4c348f5923b65cf4bdb95f92a663c7443699af309161a6b8d9869024e1024d2e5593932a5e8c35586a92cb26762982d4c11eb23c7443697ab1fb61844486971b3222) (ReplayFast.packedGroup 6 0x5edebc8803d2f6e1024838960b05ce4d1cb698e88adf362acb7c5441931a54bcba38994aa5f42eca97898eaf4b1eacc415a27a17626444c987ab344e1c34bd25a27a176689ca20825332d23bcc77b8efb0d321834441937b2b7e08e485f5969932242ec4c987ab32d24e64ace84092f22264485d89930f565104cb48ee5349e630c4c6826b2f662654d1384831f1e4ad4af49642a7334e64b18947eab3b510485d89910c7665a4772890d344e2654d08836d2b3a609484690bb32d256749b59441131a09ac4c8863b132666ec77297b3132a689c2418f8f0d364ad49c39077238647d4aeb96d7257641c4ccb508dae8258c4205994525a24232ccbc0fd332d590e8389077286a575cb6b9042ab3b15fc2be959d2c8565a6d13899509360b14cb45a27807a689c48690bb0c762644a4d9a05131a15dc39689930f565e94c418857268261ac51f93371f625c34ba087a10f3a58c446a840b05ba3f0486899870546412c3609104b40b26444c9963d340a26444c987ab217618ecb988d93129e56d44369a132836228ccc59104ae635cc42049a2717822ebc80f899113264b34be3929f21766814393949f0f565104c118ee5349e630c6608cd528ae482c98192071a1e3494ca5890d1b4618ec6a895e31ff650d4a6f98cf2e5e3b349e79621233a4c647fe883d216640cc76f92d11df1681685d899313221eac3869a049ff726443d587a11ff5693e01e8253344e243431d857f0afa1bfc380959d349e5d049cc96a52cea1834b8e87a10cea04a4a1a9199226e3e227b8c03d081250d414e8f70b04718eccdd8992a9372654a2089912e8e2634b1e8992ae6342ec3859a27121a18ecb98949b2e62264c85d89910c765104385936b349a09ac3d597a51dca681437f86fd0e42608cafb8253007a1024c3a82392f7220f429598810f421e7c3ce90331eee50d4968993b1f12220c09194af033e41dc74a973ab0eb684485d89910c7651044ca870b0f56681437f8721304657dcbdc883d0a5662043cf8f773276444c7c78e4530e9526e4c6857729361a6434d97412732511c27b864d2e05681631d9a05132166eecdd8fe8ae6342ec38589912e6239bca209747132939be4c689932f4b15dca4d885726821a64b869590b40b6814bd254efa9de5674c615441931e54bc85d564186ba101c2489640a6d71c9c348936b0afa15fca209398b2371eacc1450bba176646c737898f132626549e5898d10ae535cb31542190da0d5cac394213301646ec8d90bb13265624c7c960533b13f4e03d8fd301b2034ac8dce6f3236598cc2f8992a7974884b31591bb23639bc4ca846305420d5c4c680b127965e44129803d0812419cbdb9121252e61bc83893473516533a9e5c9951cde646c4c696630f1a02c423182a106ae094c01e84092796598c89090671f564a5cb69907126e9646e4c9991b132639bc85d9663132a448420482a1255262fac8dd63d13194eb63c693ac9cdf26444c9963d1cde26444c9991b217626340588253131e09ac12286410f56253ccbf88a32ad939be4ca991b131e264485d8c39344e2f044c98e6f175e094c204901f259a5f1cbf19a4533ee3914bc4979d024e1194320958700f2616414e92e7298e4ee4442890d2e3618348b657e3987239bc5d7901f3236689c5e089932176264496697c72fc64a7ca4f98bb2c9a1eac9038d931a1e35448ee89932c5626428eeccd524164774c1e95e31a4a4f3cb109a9f2baa34bcc3b940d19821e34c4c947f349d39be4c889932c7a349485d9a270c5626444c987ab240e364cc8d898f1a1e30e44ca8d511782263459e80b104d639bcaf395112fc6527c129803d081264e4c5d8245092e12440c0883d0a5658ac66a8f8324163b94ca5890d20f6578c660972f1d9a4f3cb108ffb0f42603498e95351ffa42cc76f930b233a368c89f9805a086601289fc36d227e4504151915aa63b4c747739892b23726444c9991b2c0a56c2c8dd91b132258f44c9591bb2362ebc9048c39132a689c5e08b3d2bce56b44c9953b2902438c730985d17a62f549f193fb0d161a3c4c8904b0f5625acb6a884d306a5b6ac2ec491092e26340588409007a094cc2e8c0d08ca3914093826b1dca61b40c98093309a01e4aeb92b3088a077c0808ec51d6d438ec8d8d251326689c5e08b3d2a22579c5d7901f217630e44ca90e325de47a4d218e8531765934a1452efb23634944c99a2717822cf4af392ef175e56b4a8890bb18726234c5d8fd92c9a50a28f4cbd306da2634058840904a609ac77291e9048950a66c98d511322481c687994b2bc6482c3d595892c5633548ee93cf2c426a7caea8d2f30ee5034a148cc0a1c7482c692899113261eac85d9a272a762f0459e95e7323625ac8718bd317aa4f8c9fd868b0d1e5b54825884d306a5b6a871d2ef175e2cf4ad6951118726234c5d8fd92c9a368c6c98d0f132258acc5f8cd519824774a06987721c552064ca8253131a02c4204803d29020db42328e452ece049c83198e73066505c14e839b04ce09cc03c904307725ad406954819322264c4c69a27132a646c12994810f5602c4204803d32222434308896b2746483c232812720c6064c8ec9a4b2c6a60b4a2796670fee2214824557181fa3b9ac8dc99321762644486991ab00b3b9c7c4591ba8825624b18991b2b1220f4baa9804a1c7)))) (q (q (ReplayFast.packedGroup 6 0xf3c45a51c79f123e5c8e39872a3bf26348ef938f0d56656c4c891e7269545c6c41962308ca3c74b438f6f049e0dcca42898f294a126c1fc99ad22e2248c9ef96bd31c64904b7582c5286a184448698730cea3e5c3419804a483126cc418f1d290a263c8b893df2d7a1f0c4c6853d10ae157c920859110594f7e0589649131a5964b2f51718f86620c78e9485131e52948b880b12c922634399853d27be215c79c5171b106588c78e96871ede126c3159485131e5af4b759170a71f52149c75623b1063c74a42898f2176588c7b75883a90a263c24d8169049a620cb4e99c6b107264cc41887f2b0e5bacb009657121a4bc2b4ed485131e588c24d969d1326595c3e194851326263c4c6873310ae14f482e9443325a559a92ac04d20ee024481794fb24a95d1614b91f6a90b52144c6826b09365802a42d485093648dc24d97452f6668c4bc15745a90a264c42b855f219a1f0cb758f1d10de257cba2849b02d257c48ec923d273e24343039558a90b0dcc127849b290a5c8ccb689913432126ca299782b433538424d9a19049e08fcce3816b34a266144869a6cb2db264c3e1885732da3904b5b596d8936093cc4d8f23290a65b424d8e4302f2403acb6d96d1c7a05ec807596d88d23e1481a996d03d6115a807d00f29415216127989b016e02d4a428469010a264c3e188572d6e5412a42d7b301625214ce396492dd6126c4c894e122c63aa47c9955b132605ac42b982921ce4cec7c351638162093c24d948522c55ade4c98357010a11a472396b7345a0b249b082951fb60d04408903ca1cf264c4af90e71fb6539ac14c99312be5384c14860d11125d14a0c890d2245403e24d97b33462403ac4dd0bb331d645ec8b989aacf31e847ed87a72d81458e754994cb0c35964c3058fb88ca42eca5c97d5309663eaa83d507131966164c98857283f507c4c94ea99d5202d4cc282c5093602dc05a9163045a68c4754967921760fe4232811f28be485493e97ed1d4e3a5c77692b89d530fe416280b7016a458c116849b07e202dc05a916313223aa4d1359c7849e05a4bc45a31b46209ac1389453132211a41118233310642ec1ab99c706ae00f47e99232b107263c35394a51e3a5bac7395a31a8a626442348223046247644c6857734622634c418992b463264ccc79a312d461f0ca9b975901065e8431894eaaf430b14bd08f28a9d7264c3e19a310aee53acb3d57599322257ccd5898d0aee1f0ca9b82c508d25d64bc5898f0d4e3d12bacc98d2d465d62bafc99106ae0b141b983f905425d7cbab978524f5620e8ec87c30aee215c416863b29d616643815453932608c48ec849b28a61edc118849b3106547c91a88d72a4a6a448ec88570f6e5aac8148223046208cc24d972306e61194d249788aa4b263ca5295250faa3d3c7e35453931a09ac138898f0d4e18eca299170b29b596caad817922c9671eb5b99c69e8b263c4c68f453299415e4ca90572c59528612794a0aa0f03f4a835613ac262652727ce491c9e39449534fcd8ad63c747e68e90a097264c8258f2b1f1552e6127838f07220a5c8988f84b42f47643939a16b45b264481a9a2ca7ff413c9ff54979d4a5fd672297f4ad3721fc4ca56e5adca5a6c7ed88c3292d555e05895569d873b0ca5c59839eb223ec3c699830c6618bcb9992d513195ab6b24857704894b56318816b276544363e18994a767093c9d95125931e1814892929ab1c705ac313823ea73f4e7cc71551bac9215dc11f5587ac9215ac11f548bac9215dca45540993262024428905ab493264c4869a4934da6944a0454f7a17653dcac3518b931a263c29e918b2a353f1e4c7938f1f8e4434ade5a19a3b21cb48315353840e5e4c4c75a3190ae264a9fec80b131e5e4c9fe904aa77f5af49df59ad9d3e0494a6d4efd9dfa66b29b4da4b131d3c0e77e8f02a05b0b141ff8f78aa1759242bb965aa28b42eccc74ea19d424512a52c96313255416a828f84afeb093cac39788adb302c4b6c4f05a3b21c9cb2d4ea588ca53da74fce9f1d493c76cc78f1ca053663c78e8993322640a2781c99113261eac41e998f1e3a3c0c78297f49d2367b44c9898d0e5a4e7a7e6c993131a15747e659edb3da264a9bfc25f007a4dfa8f3d1e71d2240d2994c17b265149960e49264ab2f215c2af95969cd71cb4d289a6d1cd542ee85d9687294a2644a858992a94b5a1c85d94a5205a598aa52d687121a42ec43f869d294a4da44c6598589366612b43d0bb2d0e1e843c6879f0f3a68c44c8935313255a1e4c996872f22686485d92d50f6e5ab44c7894104a6243443f90812e8e1a8446e95850c823e4c8b2824504d658f44c65687b43242ec96a87b72d5a263c486887f2d0e5d1c4c952d5932642ecd0c89912cc64b544c896632e8e4884a53898ca5ab4b54a56574789365d1c961898d2c92597aa53c9912cc6529c4c95a19b432264a9b4c169058a00f412980b106ae598c9b49067285e627c81754a78f1a215ca53878d0f864abccde990aaa3f222c44688d92a3d689e1fc82c5052e539c17791f6a9cf5adc14b94e6a17742ecd1385771326215cb79944b25da68a2d13c98d344e0d5c85d89950c762434a97914f1dca5104bdb9a1110da57d48ea9851341a00f412994212df15ede4c69a27132a54bc8a7826b06ae0a8423197b7288242ecd269663344d) (ReplayFast.packedGroup 6 0x40cc88496d91ca2392412f856b00fe03ec8c2989b2a7258f483c8fd50f3a263c3cf95bd107a40cc73f808f313645a40638fdf23b23d440ee97f50252567ab6cc03d2db13f563d597b8a60f4c1c7ea920722a155e64c78c0f2af13efe1278fbe9de31e747789614a79b433c42b95149d6b264475a9035279a3e12778cef71de246f2cafcf59132242ecd004fe9a0f23b0e7618fe913253b0e761899113261eaccaf878d1ee15f8631d97e0b2bf3b0c4c8995f0f56264acafc83d10513b0e8c2989b06ae3b0ccaf863b05360c0c04284691d6a00f4c2382db0f420b1c202978f206a490c1a0595fb2be630a921c08508d20d0c1a38327248641cc7708edd1fd93b0e8c28357313602142348ec32b520c7c190829b24f63b1c72b90cf1eaa48b417180331f0a093cb774e57a30a0d5cc4d808508d20a6c93d8ebd1d8e3b0c190831f1cae46141ab808508d20a6c93d8ecb1d8e3b0c190831f2b561e843c682e331565e64019840b1f0a18ecced888532fe413aad5c90d230a0d5c0428469053649ec7658ec313260c8418f95ab10ae62cc4c6890d230a626c234863b24664ffac59d7990c7662ca72bc2f90602395ca7c8f84a09f047ca6d58b391c262cc82798c0af330f5c1f398aaa7ff4ffc4704fe9a30a1e5c4298fe92f3256ac4c8933708d202147615079a30a626c12791a6a9c35e8c4c95185a30a4fa44c95185a30a3edc4c8518593265e8c4c9910d230a538483c9631131e39e499b96032c5a11e4bed902caf4b20fcbd25539807a097c4c88e47010a0d5c75a9538a6ff4dfc9c2578982d25e22c1dc83d30754f369e680ad00fa11a476199929ee30c0c7b84edf9dbe672a723ce411c8e68b277acef51de262f2be7d7cf1ffa4b927bccedf1ef1670685d99c0a05b42ec81659edb3da3c72a42d48535196a1e85d9a86a37b52948de56d9849e5b62b0ad4a52c293c067808efca6534ca478e55c5ab8a3c72ce6d0bb33994e76a42939c9e67521479957f5afea3c727dfd0bb2ddd5caea42972aabdf42ecaf75625a90a5892a2fd0bb28bd4b1e85d92c6afab42ecbea52a3a1764a8ab36d0bb2cd9646ec8d8992a62742ec5fc93131f7e57745e05315a62a3ff498597cfaf9e42ca85dd0bb331d3b7e85d998eaf9f5f3ca428ede9f6f3edc4ca592fb25e2652a0fd41f13295856b0a8994a94b52944ca4ffda90a3ff2baed75d132957eeafd8994a7074e0c4ca50bfa90a42faccad4853329609ec138994aeeb5dd44ca5795af2a2652894d129132953a6a748994adc35214b7056abad5626529cdd48527355ae6b5c8994acbf597c4ca563fac7e2652ab5d56b132941ae8358994a97f5214a5f50a3a1462652952d485254963364438994aa831aa44ca557d8d562652a70c6af1329555e4378994a48752149215073a90a41cac41c88d132946163568994b0cb61944c95379a6f251b27dbd4850f6e264c7db9184aa133d6447388dd0c825422c32cd25240e61929dbd4d5276d6726a6a99c8b3570214234824f335602c4ce45485b1365214c418f5934022642d1ad0cf10595216c4194852c4664baa42d8831eb2626c4c99485292e68d447d840b2aae2634058824f29c211943d088d5286a55f4936804d322a410c86e90f91cf6433c7c4902f1f2a00e48fb936d2a820a8c14b883f319a640c83b898d1eb23e3c87690372c62263c83693ef2095640eb6894a31f22640c9d9557db1063d64d1a840b3136264ca42949711f61e84a1a88d511a6555c4c696230162093c232957d01fa410ccb299ad131e0db422394a52cb24e82abed883313611947ac9557131a02c44c99485292e68d446a957d081623ec3d0943511a6588c12794e1024e59b4a2f81d51f52548cc418f593136093c232945f2aae26340588993290a525cd1a88d52afa102c47d87a1286a5904c25826b32ca45c496881ff040a40bcaeb957106a6433c1b2899f20ee3b4cb3c9058aa47263ca5295232cb2494449991cb253a263c46a88d311f2102c23288091016601c9eb93fd06da659cc5a51cba3963e24cd6836d088e4e82c8ac24f08ca64529d0d6bd2741472e01c830926da47dc41f91caaafb3d6412797d52afa263c09496592c7e6954b185a35b106588cd1a5915b35a6454a6a5485b106588c43a8f59290a5e4447a890d11c95216c4188753136555c4c696231eb259041278465290a5e1c20589f908025aa41c691ad11be517c898957d30c2263cc2581ff040a40bcccd836506c65ad4b1d5787b106626cb1194852f0e24f47ac824f29c21194d07883f06ae51cca1a91f706126594a4c898eb41f620cc4d96232f0e3d641278465341e1e84c309435131e6594c7d83092929683e43a8f59341e237cbce94b92f195216c41989b1eb23a94838547385460e44a3956239eb2093c7935557ac7a264aa2cc79d2c6264843eb9458b25f21fcc975171b106626c7ac824f1e4e5f54232984b205e4db401c887f121a6594b359434a4ef093cbc49791292e3a94204816720e263ea793cf590c8218acbc45883b106126c1b98f269d873b0c93b58839326620c78e91712aae588c24d98831e3a093c11f817b22e21f0c1b99485131e0fe48ef98831e3a588cb43837308ca66b41fc849b1ede093cc719485131e5af48b894a52dd61844486906b0cea1a0cab891c7131e4f6c30894a51f360a749fb839d1246)) (q (ReplayFast.packedGroup 6 0x5ff681797fd26453e3ecaf8f8f1eb2093cb01890d30a63c9c46e597f8c761c9c33a4f8f9f1e3d6412790bb32fe522c05a8f9308ca44c409493ad2d7a525ccaf9075132641743d588572e1a5ac2a4bd4971e02685c4869a3b11f223bcb40995f1eb2264cc8d905d12d61eac29e88571e16599ca0496b1256e4492b5ed3ad217611947ac824f291644c409480b5243665fc7c7898d20ea264cc8896b10f3e657c3d5947ea75b42ec7c984651eb2093ca459131025202d4793921b292e65fc7c78611121a657c0d59a3b275a125c12096bd13266444b588ef30f3e591c2bf8f872c3a651473b93d2a75b24347ac90bb1f26525c7c7824f291602d4cbf81ab3476102c9d681ad034206bc79391c924da6454caf945f21ca1e8446e911313261eaca3f50e5b2be3d6417e943513263f6c4b587ab21ca2634ab89518a91742ec7ac824f1f263c9ca4b91c932fe49b47c7890d291606bc0d6816f294641c4cc19745268e119424b96e1254a3ac477482f6ae8b517cba2840b2e81522e85d8f591f26525ccbf8f8f121a522cd2697b33476102c83d926d268e42ecc8a824f04e2091c24b945f2e8a694ca78981b053a068cc02507b931a41744868f5921763e4ca4b8f8f291668ecbd98727049e3c9ccbf861120f63e1c9bb86a33256264aa45cf5932fe49b47c993472176119490d94971f1e1844caf93b3131a1ccc780905d20f6522cb70955b254a264cc8d87bb04d23cc4785853d10ae650cb3391131e8e3fda83dcf59049e3c9c486849720f668eca2f840b1f0e3e44ba2d0712e8a5b427c3cf8721965122d43d0bb1d4a6a1a7c9d95f1f26644c4c94f939eb23e4c05a997f3422057401e886d1f1e24347dc96a52a863f140d291392c8e5ac27c9d97f342205747ac803d1f1e24347c9879f0f3a58c4c588fb9081623c447595431f8a06ec0d2959f27662634caf89930f5625ac7ac824f0c22243439996811ef65ab4aba84f3323614f47f29667281268727c9cf5910da24347c98f59049e046ca844f93ada23e4cac2597f9eb2093c7c78611121a264c4b5921b1e4e65fc77a898d016251b2903cf590162486c6d1995f1326481c6928d512176093cb9793072bc650348ae93cf2c42467498a93191b6636d4be783d1079e5abc821940330ca61dc68780852cda0d5cb7799ab20f20e1cc8080331e6610f49ce4f8f932618444b58f8f1eb2093ccbfd21b33a6225c793997e9f1f657c7c7898d0ae2215ca464f8f9f1e3d64308890d0162588ca364f8f9f1e657c7ac99b5263e3c1c02693b3016209c40d7816f20c641c424b945f29f64c94b464f07b36a119429d995f12d618444c687330ae2215c783929b251e4d4c96359b5b2be66d4caf963d04ee01348a28f5908ca612c7c7995f32ba080c0f6952b219e5a34761907106f666c2761c04d1d864b2acaecf5904ee01348a28465309614eccaf87b112d63e3ccae90711d864954a9590cf2d1a416c9f29324b36b58f44c653e590224f948174ec39eb206a40d79571276615f47615265806e03f493251c9a39218ac3cb8611121a657ccda88e11102264ca9390eb12d61eacd2398ed22ea63d4b3b880d300d4726caf8797239221b496295272b0547267ac989b292d51b685d8465049e3914a4b94f728da1a0c33a91d90e4e091277acef522262434399995f13264174c8d91c8a4373d6490d941901fa408aa0cd95f132658f4a0c8e4d26c6626c90d8f5901623bbc127995f13261eac232938b32ca4f3441e929129194e2ec4d938b1c9a486cb118f5901623bbca4b824f06da3d6ccaf89930f5611944c78e7b1dde486c72494191c9a4d8c1b68f5b32be264c3d5883d228e4a4441690cf23121e8473c4e7b9f123e5c73d95d723b225ac48686113446692ca5b9667219e4422948cf590b0e4a441519766a8334e2cc4d921b2c463d640588eef292e264ccaf880b101e2034404941927aa473c4c98eef27aa670485f51cfb2be1eac4c7896b121a184433a867323b2601cb3991cf2a51451e4c9962b32bd4f56b1e995ea717264ccaf963d31360db47778f5b1c9a11944c9921b009a4e2c7c48f592ae206f49ea80b1228e517cb20995f0f56437487c83632b8641cc73b95b32d654e2e7ac80b1049e657c3d58e7b107a4e2c87c4e4d9c9a408ec4d836d1dde3d641279022a6c73bbc9b1521b9326657cb1e898ca28f125c23f92a49ddf3bbc7ac824f228e1e343d0989b08ca486ca2f9a9326da0752777d95f132658f44c6536d81a2033c9b6545fac821194bfe945f1dde57ba90dc273092e11fc90d56b388465acc95e5147b2be20f48a352bda57a5b428a3cf59049e451ccaf89930f56626c232994b2546125cb1188df32e2102c45094732f214a8e7ac91473296657c4c987ab049e626c2328f272546102c8c752a3a54651cc4509720a5473d64c4d836d08ca4a9423f9a112f235904bc88ea5254600f483897fd05c1652e43b887913265d5473c514791e6264cb1188df228e21e4c515a019eb2657c4c992071a4a6804687994b2bc64c548ce9621226a4f3acc1d98332bd630ec6187a12f71630e3d598c3061200e49b693372f4a39e4ab190330f3e5ecca8a9507131e41dc4b5861123f15ee63d597b8a0f302141ab80d29d873b0c83c4e519c9239442b59079131e54e4b39804d2fc154e62b580fb230a626ca9c963d107a) (q (ReplayFast.packedGroup 6 0x3e3cc6382a11f6e26428c2d185331e3d641628e8d13264434894898d1e3a555c82a938328fa45f423c89911ef2243478e8993221a4154a3e94e11d1a555c85586112afa6444ce98fb911224e5a7bcc98f1ef224344c9910d1e3a23cc95f982731453de644c8f792a2e674c1a88355266e3f6c3b6860d2eaa0934b2b8edf024e68d424c83e51cda43f28c2c56b23093a367ac89931e3a45f44c88e8d2caa6732746cf1d132645f49c18e8d131e44a44c68f5923c62644886905528fa11e476f4e8d932653848868f1d1d1a4afc78896949dbf3d6416283ff1dbd4156c1d9054a30b60ec8c2563db07646127dbd83b1f6d620ec1d9882ac0760ecb0154e1b0765382778d83b1de1507ec1d941ea0af60ec82b569bb0765a6ab09d83b2c255856c1d9614a94b60eca524fefb0763fbc4ca5655b0765952baed83b2eb9492ec1d924aabf760ecafd5205b07648144ca50abb07642aa9c1d83b2705609ec1d9826b4d760ecd35562db07658b2a74d83b29d15e8ec1d97a2a98760eca61517db07645f297ad83b25e95ae6c1d96b8acbf60ecb2f5019b0764062b1fd83b2c7d55aec1d956aa0d760ec835547db07651f28cad83b2329428ec1d90a2b19b60ecc66510db0764432aa0d83b2a8155f6c1d957caaaf60ecaab524fb076493a894d83b132644a4c1d963d1f9e263c4c98f79266e5dd27bccf59058a11d41fc8f78ac7b264cb1e89909f9f60ec78e899310ae157c88690551f9e5aacabe95412b2160ee4c9983b131a58f4c1d898d0abe26448668e472bde60ec4c690cd1322264c42b989b1f1a14f4c96905d0c2225acade918b283a093c7524f8d9f1a264486683571f1e626c4c796e3049e4332b71d6e31e4557be04284691f1e126c12795ef329a556c8ec8f8f0936264cc1d898d10ae4a9429e96990c2225ac0f2929b1e6e5e4c9b391a30ece5c1ccd4555b931e556c71e80b7294143367c78373219a2644cca96eb13264634c1d898d1326215c7c792a510da699c7498fcd243a4e7ab75c49b1f1d66567c7849b33294336c1d898d132643347c7898f0e665a64308896b2dd64a949b399d2b07760ecca78f8eb07760ecb62943f121a3e3c1ff97d7049a4dfc0b4898f0c225714b3e997eb0773e3c24d8993254a60ec4c8939d34b64dfc800539d893605e40bd83ef27395b167c7849b2d8a50fc952886d13263ad4d339601205e3e5c9b48f3112d657229b4d36933d95806a1f92a510da264c75a9a671f1e126cb0097ab0ece29243b690091f1648dca1f8f031f1e3e5c1f492a510da24343088f8f0822106c24d8f8d254a5f5cd2c96fb2f666324b728f88a46f48dc4c757ab9f1e126c4c9943f254a21b4bd59237131d5806a1f8f8f09364a9443682c513265b047ed97ab246e263a9b4c49b26fe4da4b0050099f1e4a9480497d726fe69fc7394eb5add63e3aa1fcf8f287e3ad472891811f1e5f5c01e825f07fe15ac7c68993254a626c23294353186469c7c4898f1d4243dc8b44eb5b13626447238eb4a3030b147c74eb586ae3ad2728c9931f1e3944beb4f8d93264a947c6849b32be1eac8c04f8d9f1a5f6c4c697d71f1d3e367c6899310ae5f6c12692a5245a56a43d599a91322657c442972b23c2595c0b494bf121a4764a8d8f312f763f8c9cf522d9326215c1268f8f02d2546c9164f8d93265f6c12692a51f1a38fc720816723ae57c4b29951b1eb2476442098f310da2434d2d909b0c1a5594c90555bb136093c7918f8f297e078caad994d02f20e0c9cd50cd931a215c86657dbafb6264a7dfc83f107254f29bfc49b04d65802752c2071e4549960229264a54b626c78e92a51d4a3e3c1b9937ea54b264c9528fbf2c562642952cf8f1f7e26444c987ab254a119478e8373058a656424d994f220618acc8d837332b2126cca7862b1f7e26444c987ab08ca3c741f496fd2ab626348ec88573491646ec8d898d318e02c44c793bf2cb63c149ee96731dd6688cb6a945f2a7d646eca7989b1326126c88182c507f20dcc7df89910f564a942328f1d10ae646c930975f221647643998f952a16263c9b99435234d6566c4d8fbf132265644c98f1d121a126c8818e6b131a53bc4c7861132fe1a0c7228ea526f153be1fc82c51e3a3efc4c889930f5653bca1a92a53136469c2b598c2aebf18acd244e6b93261eac3138e6a9f7f3efc7c783732ebe3c74c4d8085254a11941fc94c906ae0a84ba5811f058a5d5c81a8f1d1f1e0fe44c98ec1265260dc4c65035a06a640476593b69f7f3e3c78e80851f7e11941b99625290a0c7c8b2575f9e3a626c04292a52426657c232975ea54b093c78e4eeb892a3bac952551387f250d2750c25f02423a840c94f8fb2be3e3c4c6963d13253e3e4c98f8f0ad6544a7c7d51332be3e3c4c78f5931863fa2a89d0bb2a2630e485d8f8f2f2a3d6405893132efe62ec9368cd517f245144c993912af2434c5e092f725f63e0c4c78d5132be364cbea921b08ca368cc25919b240e64949e698933401481e6609206a723657c9c895e6a4db657cb158992a28b4514bca95131eb249b4d435513af2a3e3c4c7890d1eb2544c8e99276af2b5e541278f58af2b5e549f48992af2b5e547ac90bb1f1e4c8c4c68f27131e64bc3d0890d2c0659acc4b97d532be264cb03962d08f25b3481791f7052e53da991d95f2c7a264abcacf272f29) (ReplayFast.packedGroup 5 0x7c7902f230a58f4c63898d21762644bea9597132542ee8c290bb010a093cbbd57d5afaa44344c957d59f1e40bc8c2963d2faa3bdc20d84110f4242ec12783f907ca1e341f483e31f4a645c11f921301860304a9e96972f4e459277bc79f1dee58c43c687a12cc626448179185132658f485d9057298611e47a0984b2a26631c7c75513931a3e3c8c2902f1326215cb1e97d5049e544cbc48fbf1f1220b47ca96492a16507ca3491d93445598eb3191849def15948c2902f1dee1e744c9963d2c064cdcc90898d318e3e3ab01d603132641548c2902f06060c2485d824f32ca11e4b165055a05e46143c689930f4242ec12790552f4669ac79284792b82393cc25953d1f6e657c4c687d510ae20b2817c98f205e419c4c692f529aa657c7789883132657ecb2f983b28b22652778d067131a4bd4817898f1de2597c4c954d5a5ea419c4c694d52cbe264aa6ad02f131e236477852f5a0ce157c4c65067a30a419c85d824f25ea2644042847529a94bd68c29067016240bc85d824f131e58f497a81252c06406423c8e9f1f1e536c1ee83ef0735536e11f83ed29b5419e7c791852c7a419c0ba93b29f4b46141ae8fa4a0cf419cb5c8fef131e5e2481794a52a9e159485190672d723fbc2b28efb2eba264a851d0a32c255ae68c282c52d72544c833963d2f1202c4127898f1e0a596c139965709265ff490291f71f1249948ca8611319a243433a93ab20d6264a8cad185058a5ae4a8990672cae58f4058824f2cb609cc24997fd240a47dc7c48045058a263ca5291952afa5504817861120fa58c47d751f7a30a0fe416291f7054658f4058824f2cb609cc13390bb00fe484c10b96b508225b047ed902f131e52944c9963f2d365854ab5919528fe428a902d18507f20b14b5c963d0162093cb2d82732cae124cbfe803d05bd5ff68c290bb049e5ff2b2bd63d2cad5e268c2824f2f115ae6b5c9067131e40bc90294e913255ae6817898f294a1e34b5c924ea9d35504abe90a30ea653a2833d0672b9a40bc4c794a5249642acabe912f1326669c9995067a30a42ec83395cd05ae0b6416882d513220d5c04280b1049e11d4a4799c9230a26441ab948f132611d4b1e808532be02c4817824f131e52947e18ebd1d965d2c8ba96c107c20f7c11f5067a30a26441ab808532be02c4127906701a645bc14d82c5230a26441ab808532be11d41fc978105cd5736ae6918513220d5ca9e995eab9b46144c883572176093c23a82a12b9a523a817d10d13253e962388fa4ac7b15acb1e4fb79f6e46147c782c507fe00f4173902f313651bc8c24fb7a30a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080000000000800020000000000000200440a0000824200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080000000000800020000000000000200440a0000824200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080000000000800020000000000000200440a0000824200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 59, 77, 79, 86, 90, 101, 157, 175, 219, 231, 235, 250] 0x4000880080000000000800020000000000000200440a0000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
