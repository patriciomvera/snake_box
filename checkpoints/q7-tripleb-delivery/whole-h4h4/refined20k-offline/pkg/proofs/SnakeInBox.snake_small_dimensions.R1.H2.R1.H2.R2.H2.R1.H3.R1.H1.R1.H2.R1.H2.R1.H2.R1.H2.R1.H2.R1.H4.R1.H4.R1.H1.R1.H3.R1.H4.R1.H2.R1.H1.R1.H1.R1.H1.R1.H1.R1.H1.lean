import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1548f8)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x13225c4a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101b1) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be36c6789f)) (.fork (leaf 0x11218d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x10c163) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1111a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x1d61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1101ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15687c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x10e1dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea35469855)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x79072)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1111f7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43d86d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023846f8dd)) (.fork (leaf 0x11018f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0xce18c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1558fa)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x10716d) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1f23646a899)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b9)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x123816))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x20230440841)) (.fork (leaf 0x1ea2e45a835) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15787e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba35462895)) (.fork (leaf 0x106a0b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21642b855) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10218428821) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c69853)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5602c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422744681d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b5)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b61742d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4888f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642a849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021c434831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1857032aa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x37c3f8600bf1742d85703e)) (.fork (leaf 0xd619c31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6704e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2544681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10817b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2bd)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18bf102ae)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10e18d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a631461883)) (.fork (leaf 0x103163) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1aa25449815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea394628a5)) (.fork (leaf 0x16224446889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2cc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1816fb2a8)) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842c821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b3)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1111c7)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1121ef)) (.fork (leaf 0x14227c4d897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ea2d459835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742681d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x112a23)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021f43a86d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62d459893) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x104139) (leaf 0x2023846e8a1)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x184f022aa)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2bb)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xba15426845)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1578fe)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c48821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631461883)) (.fork (leaf 0x101163) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e43b875) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61bc3686b) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x124898))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2cc53897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15587a)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5702e)) (.fork (leaf 0x1622b4558a5) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1b235464859)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xee15c1b817)) (.fork (leaf 0x16e2d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2981b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x188f0a2ac)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45288d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2981b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1101bf)) (.fork (leaf 0xe619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x73066)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bf)) (leaf 0x1f22e45b839)) (.fork (leaf 0xb614c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x10d18f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10e1a1) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c27847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18c7112ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2981b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10f18d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19631c61883)) (.fork (leaf 0x107163) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e43b839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10e1c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1541a815)) (.fork (leaf 0x10e1b1) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25f413a41b183622e1a230c8b716262902128c251171511764c0827488a72e341a68bef06910d361a68b8c8897096c5c54445970a219c3bd8443970a185c3d0444185ee0bc41394431970e057428b82e687ab0c041ea442984fe1f443a1873a8843057425e441996322c0220ac27f0e861ddc39d4411880e100c13b440f83562e1a206cb071721102e36e8b8287e3284c50d8b9c87d727ec4f98b9c87af1b845c143d585f609ca1e7c111022609da1e4c387070609ca1e3c35306b209da1e2d02120610ba61748e7687670ba473a43ad85d239ca1d4c2e91ce10e8e1748e6e85470a8c6c943a1854636421cfc2a31b1d0e761518d8c87370a8c6c542ad855a36121bac2ad1b050dce1568d8086e30ab46bf436f855a35f2157c2af1ad10dae1578d6686d30abc6b24343855e358a19ec2af1ac10cee0c08d5886730b5c681432b85ae3402193c2d719fd0c9616b8cfc86470aac67042b18562334218fc2b1199d0ad615a8cc285b30ad466042a799660b641538ca486370b6465043119702237a187cb810c590c0e1c9827285ff0b4c1a242f98e2e1c645ce42ed916629f452242eb9d163a3416ac2d517190ba673582811cd90b9e0d38b8685cb2e1c0258b8c85bf2e143d38c150f490b761bd840305820fea15fccd90102336a04ac09517110abe6ae827f1abd0ab66bc8d7b02bf2e1c0af8b88855336546cb82a583162e1a151cd87050e362214fcd491a8e34745ea8d1e852f03ec69941818302350c699829d03020b0c16b8d43052e33cc6818d1503020b5c1558d43052e35146958d2d1a3a347c6888d0105ba33c214ecd0717a2342214bcd3319d22f14675418185be060416b8d05058633dc15f8ce70562335c151829f054a0aa4156829d052e40bc8168c66852f0a5c63a429d853a320a156c2ad19190aa61548c9a854b0a94655429f853e32ea151c2af1991060616b82c305560ac415a8d191a3634246818cf319ea33ac6718cd119860b9415382a31946329464f8c9303023242172ccb30dda32ba16fc2d705860aac6978d311a3a347c16d8d151a0633d416ecce119b22ef466d42db9a3e34746838bcd1a110b6616c8c8f04f6324216cc2a319250b5e67c828519f50b0e15582bf19c90aae16182d705560a9c1518cb5196e32bc6518ca5193e324c0bf8c9085af0ad466242c38562334a15fc2bf056a0abc66342bf8562335215accbd050632fa158cccb04fa3332157c29f055632e214fc2a5053e32a2152c2a9054a3262154c2ad0552322a156c2ad055e40b48158c64855f0a5c63942ad853a3202155c29f054e329a14fc2a5053e325a152c2a9054a3222154c2a9055640ac8148c6285570a5c63842a9853a31fa153c29f0546325214fc2a5053e321a152c2a5054e40a48138c60854f0a5c63742a5853a31f2151c29f190a0a8c152902520463172152c29718d50a8e14e8c78853f0a7c1519027204a317a151c29718d90a7e63d829d96fe31da14bcb7b18d10a560048c1300150a4e0048c1100150a460048c0f00150a3e0048c0d00150a360048c0700150a2e0048be900150a260028bad000d0a1e0028bab000d0a160028ba9000d0a0e0028ba7000d0a060008ba5000509fe0008ba3000509f60008ba1000509ee0008b9f000509e65c08b7d173109de5bf8b7b172d09d65be8b81172909ce5bd8b7f172509c60058b79001109be0058b77001109a60058b75001109560058b710011091e5b4800a848b2d94005424396aa002a120cae7001508e6572800a846f28cc00542359462002a119c8ed000d08c647480068457239400342039146000a100c8a1000507fe44f800283fb227400141fb912e002a0fcc891001507d63b7800683e71db400341e78ed6001a0f2c769000d078e3b2800683c31ce400141df8e6e000a0eec7350005075e399800283931a0c00341c78c9a000a0d6c6490005069631e8006834318ec003419d8c6e001a0cdc635000d065e3198006832b1814001418f8c02000a0c0c5fd000505fe2fd800282fb001c2fa800482f7001c2f8800482f3000c2f6800082ef000c2f5800082eb000c2f4800082e7000c2f3800082e3000c2f1800082df175c004416d8ba600220b5c5d1001105a62e7800882cf168400441658b3600220b1c537001105862998008829f14b4004414d890a00220a4c48300110516176800482870bac002413985d2001209bc2e7000904d6172800482670b7c002412f85ba0012096c2db000904ae1588000823b0abc0004117855a000208ac2ab00010436153800082170a94000410785460002082c29f0011040e0bf800481fb05f400240e982f60012072c1770009035e0ba800481a305cc00240c982e20012054c16f0009029e0b68004814b04e400040a3826e000204fc133000102760978000813702a40024099814e001204bc0a5000901ae051800480d3027c0024067813a0012032c09b0009018604b800480bf01ac000405d80d2000202cc0670001015e030800480ab017c002405380ba0012028c0590009013e02b800480830154002403f80a6001201ec051000900b60278004805700b4000402980520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc6c1cf80b51ae60dca18dc2a91b390b6616c839d06e20d0c6b842d98552366a15fc3250bf20afc18f82d9063618ca30cc619006e2e0a370c59f17111b7e13e86dd811a01b209dc27f030a055c09d45239556148c5c645f5850217d236dcb850ea21e9a31ac635171517be13d85ee8a3309fc28c45d38ba62e422d0cb8902a21682369c27f0306056409d44a584fa129225bcb37171e2cf42108b88852b0a5425b425b9716098c12d46cd972206ae58a8b00811f030c13e808f06fe06aa364cb830db630741eb46c793ce30b44f740ab850a02aa25ec4bd171d1b0614088a4851f0a3c57546bf94ea2e3a35eca6f171d1aee5368b8e8bab29cc5c742938526175235cc0f317051ade36c8b828d6b1b6c5c1469f909e2e2a159c28105651a4613f813a8d1b09f403640ed81da2e0a345c0ef17051a2613d802e85df0a241774687897e2e3a342c4c5171d06a60d48b8680c70a0c031468384fe1cea103c207171108261048b8885430a2c150468184162e221a3c347171919fe3d38b848cfb1e845c2467b85262d8a1a7c34f17190d161a28b8c8cf30a545b6467795fe2e42339c855171519c65848b908cdb2c045c8425784ae2e2a12cc259171519ae13e864e8c8f21445c545e1909a2e2a268c2950bc10da626584d117350ad62ed8a40816b0da405a8d511aa635246a3829f056a02d46a883279a8e1c3c6a442b5970604646998d371a460ad414ecd070d62342205ac647064e34cc14e83271a6619ac32380b5056a349468583250bf20afc18f82d90c660c6c64e8bb1193d19ae1938d330c8e2e0c68f8d23016a0ad214ecd1d1a460a7415a40b59a0e02d468445399e5a14e479746699716219c2bb466387f210442028401037606fc5cd430d860e0c34139465d971e16445c7815d05ad19465c3818502ae0b9a326cb830c2e12ea325c9e5189a27aa1a4c2950b76178202acb8d068a0d24162805504ed18ce3198cb0864f0c9c69d461d8c3a3fd2324c61d1fe5191e1938d3c857f0afc66e45f98bf233b2322cacf1555190e5c480930bf518fe7e78ad91fa118f676f835b1dc118ee79689b51e5d18e670f8e031bf518de140837b0be918d6356884c8c0f0cdc5d783328bbf2e242c8808b0bf506be0d78b8686cf0fac4f5433b8b2217ea195c7770efe09d2191c34b17190b6e3c0878304e90b5e29085de858709ec30342af8ea22e12156c96d12d209d2155c40508022e6a151cedf06ce3b8214bc9e918aa27920c0c6350c6e0a8c15682b11aee0abc195832303020aac16182d71ab2351c6ad8d0705b60a5c6848d071a92351c66c8cdb01b21adc5c1429799c233d414b8d091a921b8c67542979a0633c46808d171a560a5c69f43238646344419d829f1a4d0cae19d829f065634ac6a081811ab518de1548da08c6b368c6d9436b8552367a158c36b0c6a0c9c6a082b1065634b231acd57064e34ec6998d551a922f5c6a34327856234a469382db056b0a9c68642b1854e0c8c68942a7864e18d431b82b1056a18cc1534637857e337a31ac5f919dd18ce5c68b87195e0134656462d9cba0a2c72f462b9d320a2474d46279d4e244475446259ec211dc7b1461d9fe2176c7f74605a0220a4c8094339a0320a5480d432b8646345c19c85f9058633ca191c32b0c0a0afc19146058bf233c2154cd9505522e2c3c28d968c0308542fec07d03d917ee1028b888bf333a404a8cea8bef351c6a4872b0e4a09e20d5c07700d9069e1bd82b9078102a65c381a7015206aa2fac2cb060e0aca2f8cb9112d6174a2f7c6910c1a181a1bbc15f012a08121b6ca45188a291a10ec37706da09da10dcb89041608140458277043a086c5cd45ed971216440aa85eb9712167c2f4c08b04ed05565c481550b410c0e1c78302841b08345c445e7813601ac0f545e597222cdc57f45e387e604cc1fc45df85a612f22eec7a317090a96152877d1715176e58b8b908bb31bfc0e485d78e1209e22e9cb131611174628085031735173e36f8b828b970f3c13b803501f116d62b6821703d916a605b80bb04e516965c68477069d072637f81c90df5168e1e383308b43084c105459f840a0824064859d842a09da2cdc26304da213a2cccfa515023e9a2c6c7b50f762e722c5cb87171a13b428e847f068a069c097857d815209da22ec98308b915de5c587750fbe213a2b9c8f904e915864c085608ae33fdc2cb8ff88ac323e44f3454d8d2a27c22a4c69b1306279a29fc867109d14e64e089bb04f114de2318afe8a670d245c645319b96376a10cce0f04323842297c70b0e1a13320ebc1ad03ae09d2129c253171514b65c381b117b6103a28fc7750a331d1439d45139fb20a3c7ed44099e5a102479745119f4a3e9c5418a8504f1143e7818f148a0b3db41468f6e89c73fec27144ed971a14741a4447d88fa4012271c47d2005136e53d8a79173911de23b8b8c89a71a5436d44cd96622c9c5ce44c1930211c225dcb8310ce1a4c36d44b9970a219c3bd81e6896f2cc44428b6c83cf2e143d181e70f4112862508b84895329c45c744a78d721afc38044a58d1e193a250c1f503e61e7a24ec74b04f1121e5c6851d069512165c3840f08fe120e294848191fa2ab223fcb870a3a103a23ecfff0522400223dca030d2a289423544718fc21f7c13a446b91fa27a2231c97f08c5119e3bd8aaa88c7) (ReplayFast.packedGroup 6 0x6ba444c7cf0895221e5c6863d1dd9220e6e287b51709220631e8ee890b711f439784e310f5136654084d9171d120e28e84828c7f2c4c4578a40830314946d1885b030114966b582af1ad90f1631f8b8f0a4a2e1a15fcb85057e18641e2487f9eae11647aa487ba01e0ce242dc2b10169215e28a84fe90ab2e3c169851509790b5e16b8b8e88b72a44547827888a3114422d8b9a90a30624427c18b1549213622c84490d8d210623b8a1d07f920e645388c90d8104666a481191a8d20c6224843e905f22b452040c1818202fc4f3482d85a611a41fe482b8d4e1aac13a419b8e02066c37d482998361ad2413c70b0e1a2e72412cb8700922e1c290815d030e0b9a411c2cd056503f625e8685059203f413b41299dfe3c4c792812886c30d8413b480b9716202a410cdc50382371a40fcdb506e10b6678682a79e423cda14fc2a7053e0b6240ecee910373af476948199b8a1ec46e3404f8d72013c34544139e5a104c79748179f0e3e6240ac8cf04f1204e185830504e5201e04380aa8b2b2cdc2ca8b8e82531d943d087671e9a1da41d68806824735246a38123025209da408cf11101f3c9479d480d9cf20af473d480b83120942167c2cf0565069633e81a50cfd20261958aa4900f1db47bf88031f1620167ce8fae8837106c13b45259f9e14947e848038efa189423e872f0636138c1ba48019bda380a3ffc70518421bfa3fec6750cd51fee32187f902be1aea3fccb890b22057432147f797061c1c32f840a8fc71f643f147f5970a1d3c52347f3817202f413947f193ee281426d41938fc21fac3f48470832306440c983028c1f183c16147ef9712084c0a887d48fdb025404986fa8fd71de43ba82748fd3184416147ad812a1bea1c9c39301721eb2103cb89042a022c10347e797061984383840a8fcb1ab45c189fd0cc21c1c433840a8fc7292452388b30e9a09e2119ca47046629023eec8ad0d8106ee2cb8676836b06d40dd84108fb704ec13947d994fa29fc13c47d7977e0efa3eacb890d022f1c10647c98bb619b23e3c77b155d1f1617e80bd0f491f0e43e885d0c8d1ede15c82b28f670b4415947af82ae1a42236c0cb08da10fa3d6c0910f5301cc34647a797222c4c33647a58066063434447a3921e27923d0c4091e751e765c7859102b612f23cdcf851f351e667c28f9687533dec7ac83a88f2f3ccc7a2472b9e123c8a392cf091e391c667728efa8e2f0bac767462d9d723b3a313c62d0c4d1c4e70a8e2a8e1f385471846f79bd237fa379cde91c090dbe1b78dda808f011c6df462b9b5236fa1d1c0471b710dc66d48db8863f0c7c3958f1e863f0c7c3928f0a863f0c7c38c8efc863f0c7c38b8ee6863f0bac3158ed085d70bac18f837107463a02175c2eb1d750c7e378831f0e26390a378c6ed0e1e38b2376c6ed0dee385a376c39b0de638021cdc39b0de237aa1cdc36f0dda37721b7c2a907363732154c04706de36ea023c33d055236aa017c00f001a09ec0238441005d1e4e13e80b70f1b01d4036451f84fe1f7c28f478596a62d42371cb5d15c118165ae88e08a132d6c508449f8a5614221d0c52b093d0a9e15383a085b30a9c69b82d90dc6353a19ec2a7067a181469c461d8a261872398c5130e611df639687308ee73e8c7da47719f423ed23b7cfa31f651db67d08fb28ed73e047c847699f023e3a3b3cf5107651d967958f408ec73ca47a0475f9e563cfa3adcf291e7d1d667818f168eaf3b6c77847539db63bca3a8cedd1de51cf61cf8ec485d338dc174473b9c720ba239cce0b1c411cde7068e228e6b378c6fa4181830237521d0cd3706790a9e1d082a71a1d0e866858d248673402419c4375a00e0ce21b5d00920190c6e803900c816b02d46e04181816a06046e142b1863636b205ac73506d60e841ba80b5056235d239ac31b1b611cce18d8dae8673402c19c447d9ffa11f230ecfed0c391cc67f5861c8c933fa4324472f9fce1922289cfc30a251cb67e085128c673efc31946259f7a18ca2fccfb90bf10ece7af83b2875b3d741d645059eb614143128f668a0b14147b9472b9e0e1c9677c87199dc61c5e766862b85d63ada1cfce87073d0e76742839c86e73a0c1b946279cfe0dc2175c3a30c4e18ac73e82eb1d1d18ae3158e9c8c4f189c75542e99c960ba21a1ce4706850c9672283248c5b390418f43a38e260e8c3168e3f1c9e394a316c62d1cc11c4e714870f9c261bde6fe86f39bce1bc66ec86ed9b920e6e6db836f8552369a19ecd4d05b10aa637182a907360dbc6b78d4b06790aa61548d988dc734d4302cd0b1a410afe64f82be878b327415f4339878a0ce4302901686730ce480f43c5878a1b8c30290148dc70ce480e45138a263f5c7e38fcc8a27144c7f046338c663f547e38fca8c67144c7ef45f98bf23f4c7e38fc88bf3144c7ee43b3876618947b543b38a0a3dda1d6c3ad0c4a3da21d6c5051ee90ea61d486251ec90ea62828f70873f0e7c1d482eb1d2d0ea63158ea4873f189c759439d873a0e7c1758e94873f18ac751439d8c4e3ac21b9c373073a0bac749439d8c563a821b9c6271d5d0dc61b8837305d63a421b9c62b1d3d0dc63138eac85d30ba41b88e4f1cb50dc63168e6886870ecc1a18e4f1cb10d0e3168e66864b0eb41928e4f1cad0c963168e64863f0ea418f8e4f1ca90c7e3168e628637))) (q (ReplayFast.packedGroup 6 0x9b471d40b5816a36d46de471b9dee0e0477a45298a522e32307c69d0c1d1c562ed8b130779078638a871b04f1071e0e381e104e92a1e2ed840c826704b409983be950b051409b83be950701ec0768099077d1aa635286a904e917f613b859d0bf929d64ce899f136202aa539c03d00a606a2455c8ab055a1b02538c6b108ba2792537c69310b129b617282e68bdf05cc2f746298c520d12533c6230fb129965c58263017e094a52dcb830cc21c1c2e748a196261f64458892d0e96228251cc48b091a21e251bcfab0c6506fe0f78bbf03e106de0db81bf082128ce4bb8a1d13c917be19585ee94630efc5df83c0945f0f1c4a54a2d8ade0a4a39bc7371c0e37ea4e6cb151481239e1c083790c95225e4878aa4901b2e2c0c4844a8ed702fc357869e8ed3174444b47678ece1daa1d9c3b30ed50dce1d98768864b0c941b940b5816a374a3b5c8e70ed514164738f8c873f14147998f4a873b0e74406839f1d8d23a61ce8ec291930e7476045058a0a23a21d6cf4f075921e606689cc8a5314a45c3426d970a09b443c8b8281fb03f45c7458b925e162a3cbc8c90f2d28a623484771431289e2ed893491bf176c4a0459597122cdc2ca88de944b1a4c43e870b0dfd28863e78b908f871f0c5c54a1f86fe286c0488b88943701dc34649e1860e278217dc2fb091623ca482c97912091f764c087dc92bf257c5c548cb91962e1a28dc51b069112fe5c7812f028612fa45ec2bd16fa22f2441c8831b8d18ae399862a943327f434a89ea942b243c486827494232cdc3384a098916123413949ef8f9e19b24f6cb1317212786245882293b73d341d649d580921a224e8c26504be2e6a4e6c0cf04e5272e30b8619065d272605f80f8938f1d1c34149c59712055c10649c384c607b24e0c46f087d26fe066868c9377030c0638272936b1d9c3b4404d809a2e1a4d9c9fd13d526c6030806503d926b679b89ab91d23d2428249a9804200645c4859d010e08224d3cdc50b1a371a4d2cdc50386371a4d0c09d041d267e035809b03d92676034809703d926665c1840b182a173a47fc99b133e2902451c1f504f1201e010801f00321674403487b8042007c091832717051dce7c18f871f3e1dcc3be847d10f6138c39788a30c4922a658f867a8f2f22a436043a98f2e0ea22b9c8ff0ae5264e0258b86928b2e1c0c48944931f25cc13a890d13c9046608c86a31a120a7c69983270162347419e41199706347c3588d090231262e3a78a40931304e413b49879c06386244fcb850c2e227a4c2cb831a3e04624bec9ef185227924bdc90d0d81201e1e788068b3b084c2ce48bf971602fc45f497392ea25e413a4971962a22c24b7cb8b04ea11c435985e0912327e44b588910ac209d24afc259179609424aecb8f0fb217524adc977143a192a4accb8d06462fb42994957966e174a4aacb89042e15ec049820892a71834161495192d627f44f3494f86662fac198494d88b227aa4a5cb8d08ee169429982c5008609da4a4c2c505dd251e4738f8a928b14741734943857609da4a0cb131269242e5f583bc91a32e1c28b890b11a124fe5c78517097924f62eb870289af135c5408b8e92770fe45f683f692730f045dd83ba926f055c2fd493588ae24ce03f83bc9263012c2764923970e248c497cb8d170e010c28e853300ae11fa496cb13149124ae4338b849253116c14182768b470bd42d149278d42249650189e69247012c2c547dd91f21f72490c9e50f462434238491d84da07a248bc035066120be4178274922b2cdc585490b807e06ba0a5c13d02961a42484c07d0779241e2cb840c920b1a9c3fe47d786f202fc2348830834f0dec15c87d7034d175e38385d692072e1c2088153035e06d40db82aa91ef280c4f440e583d203940f648f585760cda479c37b05a21eda478c14504ed01360268b8c82330a7c19e81191a6523be1968bf5066923b61db8bff077121fe5048a0d173904a61e2887f1ef23bbc7808ee90251200e1e288028ecf21fc3b343a99ef221fc1d445f9878a17e2282c87f0a091cce29287328c4f203431342eb8a4a203415f82eb1da90dce40683728ddb149415f86ed1c610e76406839c8e7b203439e42b18a4a0ac2023c2bf0a4a011a05ac52501691c5e15f8525101a1c5a18fc2bf101a149418f43a3857e14941d146f18a4a0afc37848eb857e14943768e2a86df149415f836e8553149415f82a8867b149415f833c853f149415f829e8e6b060439a477d878a1df230ec3c50c391cc61e287308c670f143194625878a18923b5cf790ed51da67bc8768875b21fc1d643b390fe3d4c1d948e99ef23df2473cf791efd1a6634c869d04e923960ad869091c7060c0c3827291c32e0c226804e91bf2e3c46ec15d0d01236e5c5825917a6112a444c7cf171622245e9825891b3086470e48d5939a19c2469c97112e609d2468c51702b20b9a466c13504ed232e0d48be1036108be707822f1c21231e1ac8035066923162c88b88917f2e2c131825685b33c1420482d891730abc3a781f091631f6452348a78b8a27aa452cb8b03120962451cfaf1f6216647ca8f98914322d413c489f90e619f244ecfa508b63e9a44cc2bf0a4a36d41b74897866222561aa83571735224e1e382c7069d224647f89f913cd188e311860b0585223e03c821503e122365c3888b82ba) (q (ReplayFast.packedGroup 6 0x2eb616582b297572b2c1e3481d864a201640e88f28de31bc4313480386e60eb438cc76d128e201440147178e2e18f438c4ba98c5a1c625d3c8fd155d2e965c5877b0f9e1a7a5d1c7ef0bd52e860f385d6973f2c9c3384b99942a25425cbc74514292e5630987090d912c065c78b8514fe1d2c58081e305bd2e4e5c5877b0d3d2dfe2f186e0903b3b2c5c68eb50c7a20725bcc63303ed28ae0ab827291033b2c5c68ebf1da6220233cca2b0cf128de7d78f99146e07da5bac8b516752dbe2cb85d296cb2aa43ea4a89850a09e23b9c7170e311cbe39784e28e37258450e8a188ae315c43b941298e3615c409448999bae0a7444c48038ae2200a38cc71b0e310bae6eb829d15120baa376c29d1bae1bb23acc71b0eb1143e38d850e808f0a740234717853a375c38b431f8e36375c14e8a89063d0e8e14e83a28de30a746eb86f091d70a746eb88ea86df0a746eb836e85530a74154429f853a0a7a298cdd70a611cd66eb87348303375c0c08de31bed11f62b8847c89c715c427148f38e363bfa42dcdd71bc1215e6eb8dde8f671c6c780431d85b62aba16bc6a110b107de2b8873110b505b626c828508b5056e2ed89ee812f08fc5c6816d012e2e4448882d3121e2434238831d049605b416b81f702b61a420fbc16d012e24440fb431d91e6115c2d4827f08ba231418e82af013a19b433b85db00fe23b45c282bd0ef6291452c84bd10aa148a18ec27f16e90b5e5c6816d012e2e444b5890d121e11c45898b0b118a24440fb82af06da027452c82d7170d07de47985a882b705645c34097972201fc22b88c5171a29ac28a816d05a6025c05f824f047e092c3578b8905ea215c0ad829712a20c720adc1f702b60bec2d441f782aa17b420887b303ee2e1a3d9c5a906f60adc3d9415b82b6234218ec0ed063a16925a8c77b154929ae5528a2f8ef62e120b6c23f16a22e445b28b91025604340b689830fc219b43d385db00fe240e22b83b882db043408e812b05022e445a88b8d05a6093c12582db16ee23f44878a1508e22da422b88c7145e05b406f83bf07722e1420385db0a3e1d145238a6b0a462dba0b6c8fd023a04345c88281121e11c45b48457118e0cbc26e828108e204340958a2f16ae01fc1dc816d0f92240c5af4b7790122e125b2c5a904fe027c5ba807f15862d945524b759722243c486845d08e219b45b8c07f15852dbe0af8b6d89b21a1a5b4cb9112d61e9a517c593150e27be03f88ec927f164449f452d9bae0a746d1836e81b31c3c19240998fbe2a4a04bcb91170e026406e80d9047e14b41c08b8d05a6148404b837b0b5209fc46281f716a2027c561866d10921f84369ca15154907de0ac86d3097a13241578a8103ed177e5c88b1513dd025e5c886af017e2e1c2968381171a148412587a717122d5442487df0fc22484446809701d2285451782f5154914b605f80990d5e2da41258b870132037406c823f077e0ef415e85db057216a40ac8a950a5a06bc2ef80e901ae2e144c581f08bbf2b742ef4b69972225ac5c682d30f4e2314420892096cb21243c18b6188ba19b25afc38112d60efa0fbca45148e0af42ed83b681332d7c5c2824b0ef602645a885230a5a2d84208409996be231404c824b17122d941e981f7170e14b408184c915292d965c485fb16c705745c34103828a040c13b4b6181d203240d7452d807a014c2964b5f970e2d525abc47309a12d565c4815d0fa92d46246848b0b5115c62b88b888c73382431c4a6b94d61032498c931171906de0da81b705552d3e2058c1707ad23665c48dfb1c0e23625a6c6ff0d860b0a5a4c9471f392d1e20883ba968b1c4c3134b438c322e123c9c09106fe1e4a068c0d102061f525a0c72507512cf62ce827700fa07c259dca7d14912ce61fd8bc707f92cd66f282191bda261a38fcb8b0b8a2afa38ecd491a8e1c7c38e8b9c965f2e3423a804b16552c163508b04965b09d44b986c096572e3428e82f506892c7e2ce87d496372e3428e8309068926162ce820c867b0a7419e8984963337bc7018928962f232476b48fb91f6240413a4b078f961f3413a4227878e089c44a433d864e0cf2582c8670c8d2c0e5c682c508e60d3a580c4a91892175257dcedf043a3b82576c3251c3238ba575c37b04e52ba6074827695cb2b9433b4ae785b226aa035c3b900d60f02192ca890649189e544862686872a241a1473b95121cea174ca8905d11c5e544871695cb30f43384ae1961a209a56ec27708220aec1df4adb8bb619c2160c37b05820aca56cc0bf17052b5e02e85fa95a705742644ad180ba017c1f94acd819209da565c3fd00ce0fca564c44706f210fa563ced9110d10665c8896b08312b165c889770ced2b0e2ed8ac1962a07a226cc4d709b209da55fcb8b114a2f2c4054abd9b8a1ee46e3492984323862451c4d912510d860d288a30cfd0a8e76f8ee105460d8255cc2af08c12ade42e886917392ad614482789253135c4944ab393321ad4040826d01c92ac62388914900f01e44034487971a0f1c243493f971e057449f4aa9842e08445cd4aa7850e0f1a355c90f0d552a7e47e89f90d8d2a663e887d304e92a5e5c6852100960d12302c60511811aae3558a3289bb14a426e8aaa952b14845c64a93870219da548cb87031210c2545c7d5042617aa52dcb8314b630543f34a899c7a) (ReplayFast.packedGroup 6 0x15c2be494388b2104464183c100fa250a649c353058a16944f4845911e932461ae8aa8991f100c1628840991b1d3c4e64915962a25dc48a4c8b970e1474025865099132e3429482e5068a2fce5f98346990f312450a4c8591c62752641c90b077523de47e88f699030a945554c138d2a304a63ac27510561fa2245c33d0e6636f45f888ea85a32e3c168848b127d319e5c387ef0a3a2e24328815700861f54208859d057628c2313cdfb0c4d2d865c88b609007216c3af8802904337146e38b871042319a639cb8902a2190a2a6ca0312ee1532637c87d1739318e4c182da988f2e4459b8ac498830e042018938986f21b45f4cb110cf52f362d885bd17352dd66f28b891bf608645e6420785ea081a545c58d0cfd295623881ba91231fbc63e8c4686772e240ae833a8f8b185c2ee421b82ae086a097c533025e0d1239dc867186d11865c885950ce1081e1038b910a3a25ac5148c4518fa2e2423087ee845311c433642079706081c1148b91162625ac33687e10d5a1f7c4488b8917d2147462287ef08c20d4c270860688c3167413b808b18e908a61038b8317222c4c5f4851d089a2e242308b8f0be225ac5a7866d0fbe1f843e282c5059631bc0518a55172225ac35689f90e7615cc3bc822894ab231c54547c5972225ac5c484690a3a311463e859d18ea022c62087ee88c312342458c6e840f081c5c4851d172225ac3568c4516de318c23b8c7d18e5081e5c18b9117d21474234844d0f8a2e241c98461118e0e3c63787db02ae04f44b58b6f040e09dc63e438f871e0c12230ca5508c20e3c5ba45798af21a0263ec35318f931fe287875a98a314041ab8606844b0d4c1ac8224975b16742ca4ab982a209da52acbad15721f6a48fc59d06c62aa239dcb91116e17c43d3892d14aa1cec238459f8122167a114cc510c220d6c48f42258452089263ec2c5069d1bb637687d496eb0abc3ed449d8fb2291c5ba849c98f70d845234be985ea14745c8896b057a2c4c524866d0ce21f7c3f08b4f188a2fa45268c7897d32e245c782d302ba2fa43434c79942a1f1a63bc58f16ad31d65b7820898e71674104808b18e309dc3f74a758b3a29d413b4ad38b220b4c5694c6f87261f14139469990ce1a62537c86714dd31b63a2846098d306246344c6b845a09cc024843098d3171427f46998d321a7a633c1b904ed259609b896491c316740e588e098cb010c2994c63972224843d34965825a1a1a4abcb9112ca255a630cacf18bf2b545ce4c5d90ce1a4c3234c4184ee0f1c0218350845b06346204229845a08a413b420f82a2083a62bcda3103d31563a58a7f1489314e50a89f094eb01e453a46238c4609d21f3c313020e0d3a1f0c3e707c20d12628c7e9189f01344ac42f994f229ec17c4c4d809a012c37d481184da219c34547198e3223244084c4b90c22c1c34f49879bda261c5d9481f8c56207c42b4c498e8a2902623c5eb188b010c1ac895898872e0c35088670fca2c643ec4c41830a09ca3e2c0490f8930fe234843e98731f3c43086738d3e30ac3394c378d421a7a619ce190685204676b8810980b3bb43ac491f916e247a182c30517590dae5c68ecb0c7a301219cc36b06710c966fd8324985f3cdc1d64c2d8bae0b02614c0b3138123ce4748ed690233bb4408474190b623ca1bac7410d050c6e18d8374983326ec12e41e19a9207846a34c0f853e0dc2541ceed10b5200e793872b100524a66f28ded0de624a2455cf271e75089e50e86ad13d5089611382251129228e7d288a31f4d1ece5418b828e7723e40bc88aa873b1cec1ce42e985d20e7239ec73b0e7911f6174873c86d711f41b5431b88fa0c6a3acc7b30eb12e563d98f1290b71ecc78840b5816a216a1a1ce350685215e6e88856969f165c5c44ab192ee2ac2545ca8b17112c665ca8b82813302645c8493f927e2e3a2f7c1710bdd282e203859106f211a404582d307fd0b065a78b82856f0adc160430f809a0c3a188c2d5062123ae60c8b888207026c08141c796322e220cac195038d200e79d8f371005048e6a48d47181e048a36fc0770dbd207650588a88c4f23ac313470f8e1e2072613c07d01553096436885f09b507de4da8f3b03ed308e2ce8680983f17ec0328680983b1f8450a4c1b9c32036260ccdfb1631305e1b68c15855e07a2376c2890b390c963768324982728744f54c11831e09d2479c75b1e4a26d479d89db0e333e4c5c78f830b321c62298c5310de5153647e8a1d0a9907960f285d690231ecc40889da854f0a9c1d641699dd623ca0b3c16902ce2e6a472c8e504e52eae1698baa97c335246a38be102451c4e3898626981f0a240f04c0d8a0a3e72389cbd70e25301e75a8b8d1d9618f45d44c059da62f92494cb8912512ffe4fc88fd13cd2ff6719834297f33e9426c8fa6952b2a545c34bf585b62aaa4c4c05713112fc66e7885697df0d4c47a4be9840e13625f3c08b041d2f9677488f297c30a1c0f042f985f21f625efc065013624ea5eec35305dd2f6e76f812897b314c46f74bd78a621bda5eac37917a310442f446498c92138a5e7cebf1da52f3637b8b4497933c845e2cee911e63c32440c88111e52f065c682c506a60d325decf21135917a61fe83f9058a17a25d9ce2f06492ec613b83c705dd23c61fe8acb11e107de4ed876d128e3e747d7862503ed)))) (q (q (ReplayFast.packedGroup 6 0x11c35889990e161c243868707016a10941478b8f17122cdc78c8dfb164e2cc42888f930302032c05f8b83064e34cc68e8b8d0c7a3b2c75a8fe31f06228458a8b111e0a37944d38409043237c45f8873911b22cd46d1873d068622643ab88c90dee143c76b80d90eb63bb475e885b06d63c9416c87a1075a0dcc4a3876d1f3a28dc1cf8725180e36d4378428f87ce13345538b8313321c2438384e111621f643a58a490bae0af411889cb051e1e5435b4aa795561e3c458495d954e168e27484e10b4622844ae815f171232c458f4aa791fa24445c189990ce2176c3c5cb8d1556119c152878f04b209b435b861904551b965c5877b08e2312c5c9873b170611c411487a70bb601fc1dc891d021a027c3f944d197122e3429084d102ba096434082650b3a08941638ad88ae32e2468e8db50a5a37ec7138fe31f062e3431e8ecb1d6a19dc2e98a991e0a09646f28b751e1a09b410c8c071e4e1adc6d1872b0eca1e2c79e8dc706e60c7c79c83ad128e15c4204839e84572e3c384870711421f6452286bf057a08ac0358335154e175a123c6b1122210b421e89df13ae029447e8b91023202fc5c18d1d1332032c6998a9d1f6e332c78287090e0e22747c18733064e011c05a81810e1a2e3431e8ecb1d6a3f8c6308b8f1f2a31341238cd1162a2c445868de5134e37c45f88db50e6e2364296873d12521d5c1a1850f11923b5c7768ccd13be275c5c880bf17060294358899918c22e3c488842d189a1b94668824715c2090454d8aef0cd628543a282de999b19dc4228ccc8a730a1c29c4cd18a522e3433885930f213186385870d15aa2b3c57083e7099a19c2570cb1115c131363588911085a10f44ef89d713ba02945c88119017e2e0c68e8999019634cc6658f051f061c2c3868ba516222c346268c611f2931363848707113a1ccc05a8181162a37946f887371fc62a747db8327171a23f431e8ecb1d6a24344878b871b6a315c29688d912521cf41a187571192143c76b8eed19a224442c98b8d171205740aa86810bf6085404a83c7189a114a668c67708e233367138bb316ea301c4408f0f100710244014ccb96262e963388b890b2e2e34294879191222e1a3c7c78f0f221ada3dbc52915550e3e1a282e7022a028c43c40a5814a2e1a0ebc2cb0f6d02965c881d717161ac40528861174902960528ccd071e1ac40eb8ccb1716020421b89df085a1094488877b0d3e1cec1368b830172333e5c487c9077232fc15c822d125d33360eb8ccb1716277c488842d03772e245c6877b155606ec29488909997075c5c58cc9921e2434634c4711721029663480a503ae2e2c0d687cb142931a60eb8b8b014a21843588b92814b02940eb8b8b010210b448886b1121e24343bd8b8d171231a45c8847117261cec1368b8301ca07b43f98215022a331e1e38ad898d3075c487890d1716277c2ed822984522e42611cb430cf92b36574892f159902960eb80a50a5213a45c58466814b028c04f80a504fe075c5c58081085a24443588b8d142a1dec0d6869f04da07c46558b8918fa16720ebcb8d03ae21e4611827f019a2e1c47180bf170631a4662c27f1706195c50a4c6998d2330e32c8a1498d3028c04f827f170e020421b89df084a28540d687c90bcf0ef41dc81e903d6179c09a826515d22edc29381b703612ba60d78cab15d1308e0eb887904fe03345c388e3017e2e0c040843713be10b42128911142a2e340d686590f92052e1de8bab15b20d640a5841097570f441e98937971224da56ccb8d069a2edc1a741d7886e10b421281d7171a10b421e89df086e2e1c05f8b830cb22b645c782810d620cac50a8745170619841b687d918862c6413685d3149a229455541d7975a0a045c3808113be2444086811507720efc2ed81d7171a04545c381890a3a2c6c338834f00862e2409c8597080e104455c81511755075e48781d7171a14841a7867106b204e42c98b8902ba308a0ebc1d7171d2eb65c682b90609075e338866d035a075c1958a47149a2aaa5d5c0e90d012b6648882cd0a420d3c1a280411722174c5c4859302aa2eac1a98bac87cf21dc33d438f970a2e341c782070cb22b645c5438f8a3a10b44888b85040e2e2c6348a1504fe21e41f3838e86270b541678313069d33065c48b370b2e2e3c0ae8ad68b472e3400c801b06b2168c0168532997f01fc1dc83bd01ca04d453a4b799f563f8c5bc4cbd80fe2a1c1dc4cb999722e1265dcb850c2e12e265cc1e70ce6184423846a985b609d447d86a90fd128de7c18a36982309b445241dd83ba30423dcc7b90bb9106e7978413083532de3a588b0946f3e1c51b4cb58bae09e4337870299671f3c58a840c99630aec47a8139146128de5c78f930b3228da657c2b9077132b60de82de921309dc0e082de883b15b420e89088c1f240416d860e83ef05147c18f2d03ed2ae620781af00862ae2655c1af007e0b9a654c07d194f101c1de4ca5971a14840258bf3152d328e23b84690c9532863a78b15046526164c28b8896132e441df83b70702176c5c485fb0b2e2c2264fc457006a2b7264ec74f162a291a64dc27311c601240d94c9986f60ae41df43d7971a11dc2d28bb7069907d636483d70d6a020422c83b883e707d40f982de81fb10c40d7803f01f9325e31d8f04992b05440d780e90fa9083e109820e8afb) (q (ReplayFast.packedGroup 6 0xaec68684b9866a2d0c25c49b18a5232aa314c2af088e343419a8c228207040c343460f8a522b3c1918ae1009a342a230c7df0fc211c447d831d0c1e14a431443e9813e2e1c3578a1d07d2032c08489bb022a2e444bb8921188e32945c743e9970e2e444bb83e90bb611821f4c6af143a2e444bb894d17122fa45c38b3f047e0fa43578a1d172225dc4a6809f17d22e1c21d8437085a21e41408115195e074c2ca8ac5108a21243ef87e108e228546298b4d009a18a458d8cac87d31aac49084a7188e19dc4ae8b8d171e2d3c2ca8cc10a4205740e989b10bf62e4404f82af07d2168438a83b9195e04d464d446183aa118264dc909193532b62948aa2838732b45cd81c305bd346e1a982d09363006401089b10dc1129e50e884710921e044c789730cea2414253822697d31abc11f8b83017602fc05b8be89a3333fc0f880c901d206c25f4ca1d172225dc113892108b22da44ae85db00fe2dc404f8273025632ba436c86d140a2fa268bcb910fbe311a68acb910fc2311a689c04d0a520b9a618ca4918622912687cebd1a1d34464f48c5913cd15ce5018572967f336c5104679967e221456a867894db14a45364d0f86d63c32686c35306b217f2685c2c110761bfa5eac46917a9331e5c682f3198d342623483129a0f2d3c5434d0595d21f52172c0c304962a8c29482e505ce028c4dd8d03022a0d12537c77b14dd340e08e802b04e5340656786be92ff1044641489f8e9e227a3fec97f0ff933f60db8c4c888b11141578cfc982725dc6094cff81ae029c0d84cfd8f5e2e2267dc2bd149133e648782c299ef36d45c18d1d064e14b267ac52912b133ce5c5877b0a7d33c647e8aa499df108c22c86c685a30aec19a40fd970e2e3c0ae851705a2022c11680fc8ae715cc4f44ced82ae1f52491c923171933ae47e8b50986f02ec0198c3683632e1c0d78bb7036133a6674890d155933a61958aaa8ea7339c765875299cf2ffc7658eb5162d2a2640c8a89104133964c0898308ba0cac44b4ce3854a1dec2254ce195d2054c13b4cdf970a1d3c66b832b18f5336e66d8b908e330d0c38c4cdd84e609fc22e4b4781ca2d1a66dcb1512b911e603f8714869311e41a44a97971a11d41698a9699b33e4c5298f9499af1d3c1194cd590922572449c89304ed334e1038b84929b111c4a64cb7996e09e2668c2af16e1333e1bc8ca8987b2cdc3728c3d0ced33360af89449997102479b4cb98ef21fa2613c08b184d212e358884b089506ce02581b291172e1c28b888a990b2e4423185e48f3b2e3c169879c911f098c44743f585a60fd263ac01f00320e04635c4111275318610c8b88969702d46d182b08b272e3c2c98b4a941f2e0c22b8a0e81a72e0c34b80d298bb22445c64c5b99722e2a626cab9170d31062b98c7491c3074c470448b98d62e1a1b7c36f091530de0088c84982325ac62046998d322e2a5d5c8671821183e0b8860e941b283461b4ad38a422b4a5d2cc7d17192dd661c8b8a95bf0bd46284a1198ba2e2a4e5cc45171925ee2948ade92bb2e442068c5b0cd9227643b881c900719cc5c54795930225ea20dc41b1e591e3e03e8c828dcb28445c84619803a006441045978046007c41043f58b220fd22b8c2f31719144615d8403146113461628b38894b288c56a829487cf2b3c55643ad88ba2952189c4111671091e1a78041068908ae0528b8483772c543f140b3812a0cea052c91113be275c052890f121a2e3402381bb17122e44358843d11fa02cc6998425085a10dc1d68b83064e26643838709048e1294555847107ce03340678b87182214740c486b7125e13fc30c85110bb62bbc115859109a108ae5c6851d0e121c1c5c7822b0fb20abc35f83130fb514465c48b8d0ce2165c44844a5971a18f47658dfb053e1ccc05a81811712086439c8eb508e2389c23e8757153237946f88e071c3a2ff44648ed71dda1d6468e8aa1054a1e3c7db8b871b6a315c2968b3516ea2ecc4408b950ae2165c57788b1148e2e3c22d815d0a421a12123c0a5121e243435883e713be011c5c68437048d0f9e5c586690ef611c434c43ad817e02e45c5877b1896119c23887a70b362e1c03f8cce8167032c0598b8b17061dec39d8c6883772e4454e8fb7171a23f431e8ecb1d6a243448780a513ae277c21e89110d622e246fd81bb153211c46f28b8b1c4e086439a8119017e032c39c8733170634744cc8d3308fa02d419387070e121d5c6f88e071c3a2ff44648ed71dda1d647f183ad15de318444e85d31f2a3c146d1881f11322cd45ba8bb3180e22047878f8310050eb62168ba483772e2402380a5075a2a744ef842d122206ec5c343ad97160eb20f2c5190e8a07921d6c0bf17062e3421b89df048f10b448886770b2e075c43c827f142a1294482809507e624ec5d58b8683cb291c11981e4808f2434487843713be10943588b910dca2e445c688fd0c7a3b2c75a890d121e02944eb89df087a10b448886b1023202fc06587331706347469980b5064e0604123804714723edc6408aab08ce389c5c38db518ae2e246fd852d0a4237cc46c815d038e1cdc39e8bfd19562ecc3ab88c91d7a2b1c1b58759172a15c42c984d0808f091c05f8b8313ae029435889990e121c1c5c888fd086e277c21e842d084a24445c7895d171e02fc68e81190e66032c6998b83064e) (ReplayFast.packedGroup 6 0x18bc284866d0f5b2c4c5888a0e8e33070c314cb8d085e0d4c55584e10576181a2f4c15f04961abc11f8529159e2b545368a5f1a2626c41738029072a0cfc2f48b83016e0d04422887d03e61f54574840d0bb62c345888b710c1f2e7404f823704e627ac0868c108bd3057c1ca8ae108f22114206447982be0d0637d8340867f1abc1258047017e2e0c19f83ad971a11a40d782f3171207cc3ea80e915d217a41628628872b1c0c1a0c0950bf50cfe1ca85368133057c5c381c3008e092c357823f169e12bc35f8529159e2b545368d13136206bc04c80bf03672e0c29b839509a102665a78cb31bca2d2c6f8824b02be29b4699829f18ae23640c087371d962e3429482e713622e1c25780471e323e0c12786af047e3d0c2f88f0508120eb43c087df01322a1c33b840d171237ec0f987d50fde2cd457482a308220d0c1628b39073a0cfc1a087570a1e1d6c4da81b3171a0b1456a852908b2274c38a8cbf0f5a324c040860f170506ce23589e91d6a2a7446f8fb7158a06ca1d6cb4f0be20b9c5c386af171207cc3ea87ef15d2104416283ad0f46243c1c089e91672116419f834114620af423c87830f5a23d2268cb8d08d22d3c6598719150e2e243f785fd0822134238ccb8d08d2211437d82f3171207cc3ea87ef012a167416283fb0c5326241a745378ce219dc57088450dfd11e647b8a4908f22e0a1d6c3ad121a29c2252caf9124110be48882f51545070e0e18b8685db0abc522420391660bb459d82af1585070e5c6842f0d5e2e4431481c3171a10bc5c88629008e1abc11f8b850e32279448889210cda2c5451089cb11d5070e4f589e90702080c4c1891105b6243c50a8471049e075c13f85a9170621b41258b85083e14643a2886714de2884252815f0cfe2e243f781b10faa07cc3dd8c771212085c29b8511051a11540e14a218a52147423348eb8f921fbc475805f06f619dc5c48b4f1a1a31744ac83df005228ac2fd471988b218a4023823f0702274c5a8851d05ea2efc1c0851114422bcc5c487ef1396104459e871914612efe4e587ef11d711642888943082209dc2ed8bbf150e28c45a782bd17be22e45204719855e1b3e15e8a408c531abc4f68cd312d627ac4908b0b13fa27ec4f98b83012e2e3c25285e5970a2c9c3bd8645099a2adc43e88588a6f21f42668b9d161a1032229c7d904f222cc524442f885e2e12222cb4f081910be05f8b8d08d2092c35782f3085e08ac5a8892f088e0de43f78c670822069c43c442f9706107c43389ed1632109e3f2849c883f19745c441f38faa08545c441b39fc623ac38c40ff88e219da023c6af0d9e03fc50e8b89170e011c0ae81f304961abc5c685910a4217ec3408b33012a0194574804d051224f207fcb89170e011c0ae824b171a14840d985910bf61a0404380ff01d20fa448882f514d5011e5c880470d5e0e245c78a1d0a6d0e264bb8b90859f0b6c3a78b511556225c5238a1514a22c1c4e34047972225dc1c48b8f008e30f45c88b370cf202fc5c38b8904961abc11f867108a617942ed8b0d162220f45c682f3083e21e41408471084e0ae45c781f5059e1c1c17c8d01104d109e3068b84883f2e3417987af027a1114314888b1a1a0aec5a1894f0bfa137402184690a650e265c78047187a2e4459b80cf170e2e24125823f07920e242178427083e19c422987af1256176c09e8445171a222c6868b43066a253c15d84dd18ca17f261ecb8f1722305e3e789148c9330f45c8461d9d9623a476b8751110e143c42d8f250eca26d43b68f3b13b6251c7ce8faf0c4a187418d864917d317e47d58f991f0e26ac79b8d0f1e412cce3fe8b86959b264c66649718ef60b5a445c2af0cf907ce0f98b888ffb148417341f38d5e07cc367cb83017e2e443678097171d1b3e50e89770a6f24842f2445390921e043c1853683e7092c5c681f3170a219c3a58b63170a1dec0d883a70cfd07ce517845303e608ac552445383e62e445c786af12ee114c5c681f3170e092c0258b850ef6119c433874b0cfe14a43d8840e88a7114c50e86790d56304c5198921121a0dd450a87fd0d9e2ac432244538f06129a0f9cb8d04961abc11f845319760bd45178b8503e6219c3a58b870cfe1ec4445840f171e010c5808a47153a176c5c8828702fa05ec4b88a33169a17f2229c51d170d0dd63aa8374874f1ec45c242e5874e305a063c04d1999011e5c38b3f049608fc5c88047018e030c4bb8b89171a0b945c48a090b222e240ae8b8d009626a42d085fb078e03fc2298923922229aa172cb8f1a2a345c62386e5142a21242ed84750c020b9427a8922958b34cc67b47ad89c22a921f4cb8d078e14846328892808f2e443578977143a2b140238ac517222e2450e8977170e092c35789d707d2176c3e48cd50ce21b944228b4f171e28e40ae8aa30bf6344c3d643e997d227f41f48b89167e08fc0f78213159a34345c64acd970a2cfc11f8be913fa0fa40f78b911712180456289d7085a109421d854d04961f1c5a8852909c223d4566404793e2011c5c24ac597d22e445c48a1d10da25dc5c38b3f04961abc11f86ab0e36304c253892107d227dc5c68c47158a1f240f48b8f16522ccc04085210ffa263c5c288670e8a2a2c4464c53878e0b1c1914ab198262ac4436847113ee2c3463782d69847028c6814b4d888e))) (q (q (ReplayFast.packedGroup 6 0x2e1c0ae85911f6e3e547a189b31e0a10245c68ecb03ed05565c682f3145904a65c780971706026416a824b0d5e23dc0658b8f152a2e1c5c48b55067616440ae808b012a1a1c5748155028624445c6846915b10266357821d11ce011c04c8b8f012e347419e8c570e6602d46f988d91bf62e1c3fc8d3319ee071c1a18b890386092c19d805d086208741c085df0432379437b80d91fc63edc0c08737073a3c647c1824f1d6a10dc7a18ecb025108761258099171e2e245c380470676022c0ae859116aa08744168b8c843b092c0e18099171e2e245c38047067601742188fb7012e347419e8733016a060462b8df30e6e23646fd87f91a6633dc0e38343073a022c0ae859116aa2e445c18f951e321abc7a189b31e0a102448b8eb5171a3b2c46482d303ef1484593863d1dae1d5c3438ae917f23bb40fb4155955a2a9468988470df504a65c78b8706762e24045815d0b222d547ca88c91d7a3b6456387510eb23b4c54b84a31f4a04a476f8ee102aa087254bcf9515d232ac25f8bf917b520b65c38b8f05a614844168687028a2ba2516cb87171a11a42908ba515d107de287885b1fc61d6c79281f6886328240148430922f280c3ee88fd19e2318c4f844bb922e16720f3ccab163d07965c18b8510ce2e1c1c0898313021fac0f282750c1a079c5d18af9051211642eb84ba83cb2e144338b870a3a1f7c28f874510b2057c06382df110a06bc1ca87bb15c2079238cc08b18e9100622a8a2c836b10142018401080e06d40db857d0822174422a8051066102ce0af84b50d7902665c88b8701322a040598b4f0e3214de4888b8d170a28844e585368e3302cc04c80ff949a0682059c1c3013202cc0d081c3013202cc5c38911171a03fc19fca970d762b3456240ff81fe026453e8a7f0386092c3578719012e059619f81648e33026453e8a7f0d5e070c07f88fd170e2e34059824b0d76057c38c8a9382be175c1ca80c715891c665c18b850ef6288438c838f99562e8a19fc5d71705059625684b505ce01341ca40ff82ca070c04c80b301fe06863e38b8481ff277c486890f01fd05960e18099016612bc35d815f15022e1c12586af1476260c4c08b8d03e61f543f78bf509d232ac574833e816714a40d080a310be0e3c3578a3b04962e1c059840f01522e3411f8a93196617c41e3807d06a6015c20883811306260464182db150e05942b7883d1712163c59e8895037a1b6a549c959141928ee4908676944b176c54384c1898219c2059cb8d009a010c02580b2871f2e345c380470496033c0668469060621e4409838f022a010c5c487ef1a11217e2948b27171a2a045c3853797461fbc19fc021058a100c168c2bb176106ce589896b177d068653c824b1a2626c453680b3049629b429481af13622e1c6898ad5008e1abc11f80bf067e06ca059c6af034217c40598a5115aa29f453c8a7f0bb2289429b8847108a1fc44c1840d13d228ec3418a14816702cc5c141a1908a212449087df03921bfc22e87d9034233e2059ccb300fe08fc5438a93168e07a4086809f0b5102660e1824b013202cc06582d101662e1c5a78b8d08d20bcc42f8a398a52317242fcb8d171202cc04c8b8703861fb612586af095228e425a8b33067601343f684d1908e2aaa168c6bd14ee12b425784b5159e2b5468989b1067d02ce04c81c304962e34259824b038613445c38b8d15aa2b3c04c86af01661abc16884a5936614a459384a508b225344f48983142a147c5c244a5969e2e1c252838115f11296252886d159e27ac4f289f71536133442f887d05ad0b465308f93169e14a47a18db50b32092c357823f1706347c05880b708ae34cc47a8a0d05a21876589896b13d6266c52442d18c3a036e5c2852d00fe351c43d8c9d1a32036c16882768c3b2d2c08c8c571be623646fd81c70686011c29484571d6a060439b873d170e3c647c1824f1e0a187461ecc9d170918766fd8b8908123ad46f282190dee036430e85e99f6e13d42708bef0bd102ce35e8097095e12d45c18d1314da0e54570840d108a02cc37d44b3895212b425984b5095606bc65581f30faa03a45748c2388220aec5ee4bbf92422c2a4d9c96b13652c9e5c389cb14192be62888ba285a30f1c1684a0d922213d453548f5970e32ac61189ca8bd3272c5d144d181321abc47a81c301322e1c02380cd09a214be05184b510f2340c25486bd022a14a45a78b8d171211a40a885e889a302fc5c18a0d0196011c35781c311ce02645c3824b047e2be42948acf15aa344c4d881af09a2032c05f8b830d5e0cfc297839495f3011c551c24b095212b425781af19562e243ea8b8d01d22f5247ac8f708d6192c47e87dd170627d45008983012e0c7618e82db0d7a2b3c56a8b2715f2133443e8859156e2e122f4c24717a902665c381c3008e092c357815f013217a447a8aa3158723dc5618ba189d22b162338b84958732ac5c68b890fde2f52551c8f5038602642f4842f82be2e1c12586af171a06c40f987d50c8603a41e38b850ef628844338467085e2ba427080c70512253c1ca8b431741283e2398b9a91eb070c04c85e902be092c5c180bf01622e240f987d506ee23d44238a0f145713a45554a0f95d22e9c38c48f582be1abc37d87010336013417384e9090223d40eec9831302077455548f58f4627ac490830f046e) (ReplayFast.packedGroup 6 0x315c0f08117171e00ac5c180a7016e02ec11f8b0d14f615cc52382bd055e18dc26041e18c0a29fc53e8a7903c22adc2968fe305b22c4433d89cf11aa29343e342d99a3e0cf439980b51be62e0c05886af170a1dec05f8097142e288c08b8b8f14f22adc46c8dfb171229fc53e81e103021cdc0238f191f2634cc76580a71e860fec78284090b323e0c4d384db10fa21643e78b351bca0d0c10c86f7073a03644748a3b1dae143c443875b10b626d4792876d1e76276c4a38f9d146e26ac16c84d3110118160538b83170e00ac05b80bb047e15cc15e863709820abc3d98a4689a7368c0e144c18fb62e221fdc207170d029e68f833d0e6602d40c08b8318ae37cc39b80bf022e3edc7658f43008e3c641278b891bf623641fd8b4f17223f8c2f88cb3166a0d0c1ce80a7093333ac5c243fb958a14a430240a79e0a3ad431e88c90eae3b5c2878eed1f06029a1fcc46716a214a448883a186a2272c13b402b80562e42059cb8901160fe4104402b805614a45d040a79e0a10243a0402b812e00ac05b805f00ba045c5c78047049608fc5c48b8706a2029c00c801d1956010c6268b850afa256448882f516a1029e5c48477014e1f3c48b8bd0814f2e245118a17170611dc5bf8b4f08220fec16a82c504ee029c2fe82850166026468387d914fe29f461288d50ce21f7c269860908b90d465c38c951711054e17a89ca8057054c681809708ee00ac08a82730052092c11f853306b20454139827b058a2e245c382e7013231745a782dd888a130204cc5db162a167404c85fc82a700ac162824b0146029e0f98d048133029c0f7402b91e2011c5c48bc7169e025c23b823f196600ac2ef85710806054c4c2402b91e22d3c6598b89008e2f1c04b8477049608fc01588f1008e025c125809917122f1c23b80a31376340c09582dd1672101c5c48b87189a012c3f7898906a10266543899280572a5404b8477005623c45a78b89022e0e0409586711512026405180d303e61f5406a821307420f1c24c82f5069d2a5659c84070806054c2088a950806101c208803f18992a561a380571899261612381fe82a72e2400d821302a62612543c24b05cd29c63a5812291e3025c23b8b870c0a13d462e4605970e025c1d8c47718ba248a0a9c0a703de0ec40f84117822e04762908b86822f2e1c4628a71008e0b4c1258097023a11dc1698b8906762d540ae8ad301162ba40a98143022e2b6208ec047012e11dc125812b023a2b2c30283fc82a72b2c0a98cab11e129c65c38521008e0b4c04b8477152a092c04b8b8714e205645c3852108ee2e2454381e6952b00ac1398ad111892a2623b8273005700ac3284a8785ea2e92538cb870a42025c535847712222e1c4628c5c8a73235c596441b8a72106a534cb850c1a177251dc7511d963b5a1b8c04b0a3a0d12088c33d06e1043e0ae8b3281130444044810e945b22cc53e8c30939b36f45f8493f855624e22f7c90f0bdd24a603f81ed15b5245e58a844491d72e3401080230439239e011801d184520b61628b8c89a72e0c2eb84d28f67115c0ad470f91fa34421fcc06501360fe2328c029068918165c682d3170e2b642908139048e09dc0a9cb870046054c682415b9626056a2b9ca4519a2292204bcb89012d121655e8a888887260c5854099847e16a404f8b70812f2e145c3809905aa011c1258b8d012e11a421d85df014a0c4e56c813916a214744978411080e054468241ff86f20c4a04bcb910132025c0f2c17903fd025e3578099170e025c5c88b85171a121411f824b008e110c30281e50d5e093c04c8b87012e2e445c28b8d090a08fc12580470886115c2b9865100fe2e1c5c68043176e011c125823f05ea0c4468c84110e1e32642d4815703ce2e9415d83df16111c3e2088c990b52319a328cb5108ce243c5318a5d08e2147c22e8afe8ae701fc2b9851d05ea11fc4a28c77015219440da8c990b5107963578099170e025c5c88b85171a121411f824b008e110c08c8c5705aa2cbc699831119ee37944948219012e16647a18f83008e3c643578099170e2e445c28b8d090a10247828ecb0c7a08fc12584431d6a2d2c0c0811918ae37cc39b88d90e7a1d5c287875b136a0d0c4648ed71dda216c7928f3b13b6251c3b782d5165e34cc67b851d05ea272c6fd86f701b2201416c89ab1f0e3e7c3878a690b22079451d470f9fc628dc6fd89ab0dee1c3c16c460596a215cc2338911121e2edc0218a63062211c428f8ce511d627aa0ffc17303fe29c22b9cb8d16a2119c48789110a522974188847112b202a45438d0c890b081c0d9c1b314ba119a188c74f139a328445e86050621110e5c68b8705aa33ac325848305ea081c100c2010702260c4e58443090a2e0c22b807f0ae6067c3ea81f301d22b722b9cb8d05ea2e1c0548959090e0c8418b87b2890b1fac24281b1009a057c28f8c408887192c4c187eb10ce15cc3a284428bbf11a421b8b38894711a45d2421d88d2331a0fbc90f16c1070e6f282190de1025e125809905aa025c5c78b87171224fc5c38b89067601742184097812e05565c38129971219745c6409797222d2c0c08047171e025c68e833d18ae37cc39b8b83170e026416a8f1904961abc0948eb5171237ec3fc88d916aa0cec699873d19ee071c1a188c903862e3c5c3815d011605520e1c08b171e)) (q (ReplayFast.packedGroup 6 0x2e34234877b00fe11245c48393083a0efc1de82bd0bb60ad45248c49055e05343f088fb155e293433884230fb60a040f3804d0d510536224837900fe2e2c5c681ad083a2e1c43e8c2b072611a43bd880319e610e405e88690ef6166c5c68b87089201fc1bc846910221ae40a6877b11fa2abc0b3804d0fd2058c52f8a5d099a147c3ee83650d51058e224832919790536276840f0b1605340b1810507f510e61df83bd0e2a0af415a8d0712ba0abc1fe82cb0fb50c5e2238b8b1706219c30b8b8d170e0de43bd86a119e619a45c487e1083a23ec5188167155e2b5426982bd17062e1c5c68469062e2e3423482810596118218bc43900920c5c276443998aa2e0c1bc827310fa287c02c8715167629242eb8a7b0871134e445813a887321fc326442384f6117220ec8d3170d0fee20e8b9a835b2e245c581ad1706112403f8b8706f22e343bd83930846013402180490c6a1f7c3f086a9050222b43ed8273055e04f415a83fa88472e2c0d68b830726112403f8b8706f22e34234877b03ce2c6c20782d5036e0efc1de82bd0bb60ad462482af0fb609ec3ca896e87f710441de41ad97161dec508419580aa17145c580a7971a0fea02ac48119e21ddc3bf845d0a5233c43bd8b8b0b6216f41528b87171a2e240538b4f166e16845ea846906f2198c02a40a799e21dec5c580a717a60a9412d8b8319c609b41958ad5159e19dc3388195035a2b84160423b84322b1a053c43919e21dec5c588131536134c0538af31072176c11d82870fae2e0c30b85d714061a5440f423b8a522e1c4e584d3014e2bbc2ed8cf10a521dfc11d84228faf098c3eb442389460de413b84231951029e1bc8b8d08d214a4678877b171616c42de87770efe0a945c38c85014e02ce67887770efe1172053c0a70165134e67887770efe2b94678877b17161ddc3bf82a508ba134a572c4630dc92b6e6d188ca89a70de45c684690a5216c42de8b870ce22d3c059cb890cc601543f780b309a5247e234801d058a07fa331c0b30cc5204e40988fd123e2ab2409ccf10eee1dfc22e86f48cc714a41bc8469170e0d445ea801d136231340ab86630122204a48fca4d1939234e203840319f90d9622e86a706c7285c4fa89f086bf368c47342a1971a0b141af423b98da234c2e9405597122e1c3f78b8d08d216c42de8019003a010c123895900aa0b2c1b2805706c6247c626823b11c60a840488bcd0af60822251cb8d05e6128a566c5290a3a2aaa565c91f06ca167248fcc91123d2b1e6fc8bd695672e246fd82191c0630ca465c8cb10ae2a5e6da8c0e952b368c31541178e6a045a547c8991246045a544ceef10b52a1e7778b948eb33bbc3ac4a3b91d228ea532c8e91db123264648a3a946f232476c49d99c360d0a4e7ce1b176526fe5a58df0930b2d2c6f940b5816a37c2491c0b51be5226605a81808de7226437948e791321bda315c8991bdd0cf619e862a91ab0cf439948cb853e18aa172c3a505c906462e28191187d03f604880fc9127224c5c6481f8a922aca3d9c7b3148d0c961b783248ae70c242b946098c122e2a31bc637170d1c664bb871885ef0bdc61b40c5818a235237cc8cb17151bd65728b908a9315245c145ef858a239a174c02b1719045e39b811705d10dee22b82bb11d902260448e2508fa2d2c4c240899b460dec5c689bf1b460ac405a8923171237ec4c282190e7a38747038df11be6379440f8b8517221f3c19e8d1f10c62e345c38db51b7a2fc42cb89710dea1be42f7808912220bcc178808f19ba25f2044cb8d0096098c015808886f734cc14f881f056202d46f9837b0e7a23624dfcda3056202d4713847d1309264e05a837b830237cc39b41d786f6075a044c29f1a662e3422b807f08ea02245e085ca93131f7c5cc492385ee00346d182b1124602d44c2c1811712086439c8dfa924711f47128c37170d23c650a8aae91ab0e1c36f437186e22e32041c3790a2101c60388083070e26fa465c77b16e920a63958cca8feb3e947d38a8f09ae12145c2462d842a101c613435f971a0d7c1a7416982d23b2c31647d780fe03923d9c745149222b413a474180a200b44654637809611fa304c5c514c918165c78a0910a9173e03f85b48ae717143eb45499052173a296c529009a0bfa0b3cacf155d05261dc83bf0292059a269c41104ee20b41fe44c1970e012c4a243f99d962e3431e8756860f0d7c64842ff971a11a417f41e7971a0b2c0f34089867a347414f80891a65079e1838344822f23645fe40a7969e19da04ccb8d08d2317204bca030a9100ae0538b870056045c5c7809708ee092c11f8b9107f2147417a8a2f170a219c4e58ba517121fbc0f38277167a026414282af034a22c21fcc0a717222e1c04b8477047e2e145a8891113b224344878a2108e2272c5d287c90fde17f45c442d988221e3c13b40a789820a0c16c8b8704962e24053801f07f1029e02380a7012e11dc5c887cf0cda245c1c08bd08983045c5c780a709820b645c3824b050a134c5c383f980460fe2269c4d3003a0fe61fc8b8489a70a141e382d9170e025c13b82c507ae248a260c7d90fe90b66053802b10c62e1c04b84770496147417a8a2f170a1fd43a78cd706c2272c5d2828503c309dc1a840a7962a2e42015cb91170a025c08b8b8f1a3e2e0c0588d33142e288c19e8b871b6a) (ReplayFast.packedGroup 6 0x222a336c409185d14164ed83b31f06141210dcbf9043514167c38ac90a0a25742cc877d1f2a19b22cfcb8908d214741848b8f05a605742c882ff069e2e2428e8605097e167a2bcc2650af127861c189e0967f18ac7014b39971e0b4c2908686966b26b464b86628d1f2c545c18b85166a21cc66b86570d1e30b259acb85191a22b444f42a79e3210241534b2f8d2e1a4c405489f970a0cac44f8b84915710244554b2d88121d7a3ffc04d0ffd2c9e00c8021174517de5a285bd051217da4e8cd1d1a660d7a2decde5171237ec10c85bc8af32aa42bc89d08bef368c68e8b8308c217da2dec5bd16892c3e3ef87810d3d08ee46a8de5016a368c0ca88d91bda2e1411d8c33116621ec3794985971a0b4c514834e84bf097c4c247fb971a0b34178832286172e34629827685ff2e34290804906160bfa374c59102ba08545f3464d959e1f1a0c9ca03032515866f28da30de62bb4630419391fa2e0c349856115de193437586e9032629ba298c695012d08ee6f28531047514ce16a83ef0ff50c861908532812f280c2b088fd012e2022572c0b511312b7e211821a9597389c5a249d9961e2e7a4c2c265112908ee619823b13b122064408f0c88873ebc22147f59bca1fd45eb8c61168914162828aca92bb2ad43b885991f2917de2fb88e6905f2e444c086cc9023261446c47999f5e3e1c7cc84428cdb3e6419c8fb10f31110e55a8b7884373c642048ae483fb20bc5c28b9103fa243c4868a990cd907f60fe8443043613cc55f421b97222e144178b8d12ba086c408495d8886241e5c5885112bd086e4c0821a8cdb1d3c58a8a470cda2902417cb91162a2e143a78a41057a291c5c78b8d0a422e240ae882f08ae2b7c48888c7120e2e4456f87d30fa22852483c95d0d9a1034483838112de0b4c0d64adf88862e2c5c68b8f171205745c28b91162a1d3c523852110a20b4c2c8868719561364045833a905f23f45c88b15170a1d3c52088ad171e2e240ae8443171607f45238b8d0a422144417895d0d9a1034483838105a625bc65581ac905f1f4c4af84f3101120465c88b2d0c472a943bf8b91162a2a943bb8b6083fb2e145c8844317162c9c3a78b15148e290415e812917122e3433687d30fa2257c50a821b070207f422e8ce50bea0cac415827b0ae6147427d84e50f2623c431182731162055c1428d051a263104649421b97222c543a78a47148219b43e987d1142a2e242218b8b15020af437a8cef169e293467488f10b5e16ec27d84e50efe0cac417828115be231c30388110bde0d5410d466d972219b420681fd1306293452b832b082a23c2596c7d310112c9e2218b8b0306110c5c58b8d146e20445c44649972225dc3244ae58eb62b9258fc72f06712c6e2938b5688a30aac22883be961302c42254b059b46065257fcfb70c49188e50a862295f32854195862295df1a5447b45bd97ae16f41af46239056188a575ca1510112b964da8ae495971df45654ae5901e2b923b1cf870ec52b963b689db0efa2d24565c3391f5e1e66312872e873f3cdc1cf476f8f323eb2282c5050edd2b262828f9e956b251c3b74763928e3e7a39ccf250ec51cd639a87389133226439b4a898e6a1cda3becfe30ef91cc67f187308e5f3f8c397423593ca08d44f34a878c2e2e1229cc53904e906b65a781ac944b2d3c51240fd978e03f252ec10f170d0c1e1838aca92a72c145c5491f8046247a0bbc17717151a7634e895291d723ac5c646f38c561bca51bc2f103ad0bde00682f6903f207c5c6462b832a18aa3e2c7c51709245e287875e88872cfc0d5c443146e245c5c88b8517121f3c58a8517081a06ac0f38381171a16440ae851705a625bc0d68c9c94b3115c56e491797221f3c58a88d3122e28dc5c48b8517222e3c22181e183122e3428e82f512de272c64e8a810bde07824a9c77912a528de5c88a1f8df22e12508cad70861110e2218b909167206455e88b28f433c643d049ab88d20bcc56447a18f423c94211c423150d110e5c28b8d171226ac3e78b1516a2119c3a7890d148e0b3c526844293572e144308b8f0a420b4c0ae85910d0e2c545a8874f107224445238285139613624c3c4d70bdd25be0458407127523ee488895891d70b1447548d3870219b2459cab51041222e78284091681048e2cb812290ff06740cb85dc90af1ab46514839970a1dec3a78cd718f511865c28da310321182023c04704b920a65f28a86903f23cc35c44399d7a10e2409cbd90a6110e6532843890231e4c19447db971a0b4c23a8ca4837705ec0be81ba8faf389c0158e248f2b2d3c5d14713971237ec10c87128d7318f454146a98432261a34cc21915d9198e41489aa8c6b10dc7a145bd90f620822dccebd146d16c634a895a84432e241e38221112916b61bf8aea8b372e2c2258be304ad0d262c7834889db18f45c644d388461d62230cc0f17ad10e654484239d963b4a1a3c32317ee0d1a1fdc051005a06a21b2c263170a2d445c5433d8d5a28ca194c2f704e50886045857b0442082218bcb8d06aa11941a741e7970e0624446803f152105de0ba81770fc21a620d6ca5916d9065619e88571b6a04420b1cb8b01960942099ca8502661a1a0a6c8b3167501560ca80550b8a13cc27e84ef17f616b42dc81ad062e01542e285b90b5a2fec27784fd09e606545c383791716))))) (q (q (q (ReplayFast.packedGroup 6 0x167c1d98767168e3d0c541882905e611a4782881b12d62dbc75a848318b9020e01281f717222e145c6863d1d962e0c5c48de51bf63474699832715b6200410c835f183603f42a689571d6a3c1440d8bc50436389c33481f71722009407e89571e0a37946fd8d1d1a662e0c1938adb10022e2410c835f18363b2c2a68eb510362e3431e8bc51c4e2d14603872b1b4625dc37285db0d2a28744a68db50c76020c667882100e119a65a28f43180e1cac59a863a84372d4468a8d17121a2baa07ec1f717222e145c6863d1d962e0c5c48de51bf63474699832715b6200410c835f18363c64204863b01fa00945c48b870fde19a45c68521043519a67c9862a81fb3d0c29889ad1d6a3c8440d8bc507b63c1460380fd159515265a88549121e24344ef8a548c7717dc012463987f622ac1d9459f9e3210245c6863d083103f65c880fd16d1165639588ab0cd912a640788ab0c76165210ecb8d05e6111c1bc87ef139608721a6cb870c86057c63987f9164e25ac5c189fd004a2e3434a8a290b3e012c1e38bc1069a33d45d182d5050612a43ec8a5b1709189e68e8b048a930bcc5c38a2101311036407840c837700945c18695145a06ec50185d7150e1522311c911139510364da89db0c4d07de0128b8517222c5464e81f7172232743e887d319ca33a452686f483ef188c20681f714ae1ddc21445f79f06166455a87630bed18ce606877109160ce4397859909a518ae7c185990c4f2d2455a85f78916134c58f459f9706244417989508b2b3c145e243fb88120fea2bccb8b0ef6254a192c2bd190d0bae5c5866919e630745a842718b7220a440d8eca84ab0c943138ebf05d5076612a827103b1148e2bc8b888a2b3ec439845059f622bfa26fcfb10c65134e7d78afe897f3e247cc44a19f0e1e6a246cebf14c9122e7db877c8863301439c44238a1e1ce220ccc050eb50fee3ac875e87e318ac31c43ed82d23c3a1edcbe51e1d0e1e13682630d3d0d1e38b8b8c85fb27645c84239949a08e2123cb0f171503461a38b8c80c7280c3874025804a03445c88b8f1706018c3508b89146624445c3815d0b22168460f85fb07da0fa20bbcb91161a2ca4338406380c6040e5c38b8f0ff1018e5c68063170901c618f8409073d018e5c180250d262e441238b510ef605dc123802501a22e245c38b8f02ba2e445a88521088e040c03b838700e2018c4bb890f121a11c433b87a70b2204cc3ca41778cd205dc50a406384fa1dec5c38b83003600741ac804314e60fec0318b971211040e5c8802501a22e245c38247171e20940ae8b510a42111c1b582fd0306238c1e48281059a0ae44bb890f08e21f2433b87a70b220f04081859485fb2e3c0128247170603445c48b8702ba119c29081af1a2628740e882fc86d72e1c2908359008632ac3fd88e2866734746d181111bf637942fb4247848e2e3217ecb8510ce1a4c3bd82fb196a1d2c3d882de85f72e1430987b883a30a240e84247970e00945c48b8f170a2e0c433815d0a2a0bf43bd859f170e2e0c655835900861d0427381a9129e07043e2421d81060b620ecc3f113ee27c20e6cb83064e34740ec402581a22e0c012871b043900965c78b870fb607347a18f051d962e3431e8e271a3a2354582892311322e0c0688b910b623ad423e87570a1e34cc1938a950c722ff458b8a83165a1a545198b890d5624341238dfb1bca158410c8b41100a2d147868c071156198c28280251f6d091e5c88a9919b5086e5c682f305a611a450582471125073e15c89e0839b0de42238b8b01a22e3c5c38b8916aa0cec1ed8091034e238c46d81cf039a0ef207ec6a1043503465c38b8f0ff203f45c180d10d262e4410e8b6904371f844c440fd9f062e145c380d103563c1468e88d5160a248c6f288d91bda22647ca8b8f0ef62e246fd8ab30b2208643748e0316820e7460d8a3b0a1e03f47db8b510a46244476580991396207c7a1821a81fb2e245c38b8f02ba16442fd809105f603f4246848b171903465c38b8f0ff203445c241d98ee63b2a068cf831c4e347446a8b87160a248c0688de511b22ff408b8d3317060c9c2b08a3b1e323e545c78b891bf616440ae82190dd22d042fd8b451d7e299426981d9043b2e1c5c48b8f0dd21fbc5c68b8f05a608720eccf4306d61a5421187a10e720ccc56f81d90a090cce3478fb683b3228c57389fd14b507465c38b8916aa05743748ae8804b2e245c78591170e2e2c0ae85fb0122307c28b8189152203f4682848d141210c425f896507aa009412884df0665034620c8b9117122e3c2c88b8702ba17ec34781d11706307c3e98b8d167203441e38b85170e2e3c5c6852112d60764488898483b31d3c404863e83a310645c48b8f0b222e1c0ae85fb0d1e3edc68e8b05094237ec3fc8d3317060c9c54a8e0301222d542048f191a3a23545c38b05124622647138eb508fa2e444088bfd11923c14287875b17122e2c10c81d903b607445768ebd08722d1c3668889088e0de465788e28d9b3d0c2828ae706d51a3e0488b8717162e3c0c480fd09e610c4405441988322e142508b8310e61a545c88b150d9a20bc66b898b081a32744c188bd065623043718239155e274c3474239848a08e44bd468f8fee337a250cb9117062e14347861710e6128464e4b479e3210244074b4197060c9c4e8488b9e32) (q (ReplayFast.packedGroup 6 0xb145c78821090a29f423686770ce21af435f8b11161a077c54e8ad50f2e269c415823488db2d3c5934123972216ec2d78b851b8e37140de89a50b2e18641c0897712d600ac16982c5024610445c78485057a237c59d4371971a11d41b8411b83fa37946998adb1002046c4e740478312011c4524461877a013c4cf88cc88a32f142764439804a1f640158b830d7e2c0440a44179722260c3f08676881b1ac4356859a87e325ac54f41fd83fa0c5212fca2f070d022675a863d01121d5a0b7cb1b02de146a10ecf1908462d1c1b9840904be276c3fa8217043a052210bcc0d0ee2122c10b833887c7115c15d851102b6234a1a4c3930c090c6603f826b0ade07b218ac02b0c92009216cc81f1d950b4659a814884bf31fc20641fd83fa2e1a10ecbcf0c7a2f1210bc72f037715242824191861206420d5cf05178a16520d3c6b112b5064e3318192824301ec20b81210155052678c84091779048e03f893f0ada114208dcd331b46303c2308d3317ae048c1af402f9712020c012815d095e2842015cb8d010600ac23a82f5170e24c45c283710a3a2e944e5802f1716081c5c48ba30fde163c1f1827705b218b408d856f044100be5c48083171a2e1c28e82f5139600ac23a8ba50b3a024c498835706e20b2c0c48349011e1fbc5d18955138a06ec139827707c6097c4dd802f00fa18b423683150632046c0a441939116303425f402b9f063b2c0d38b8d170a020c5c382071e0a2e0c1938d331a3a235456d89231b460fc40158e2517fa06ac2b0881f168e2a3c1fc88f30b3e18f46da8b8904320ccc5e78bc5054e0ecc78c8f210a3a1024012859905ea064c7a189ad0a661d8c7c98443118a128462e888b08f6301a0c9c083171a2e1c28e82f513962e0c0d38693170a2e44433802b0fde10442bb8cf30fc228543bd8207004a23ac1bc84470132087413b8a31144a176c1428a6719f500ae7c18b8d034e00ac28a8f431a3a368c5c183271a662e1c0d58de50de62e1404182071e0a2e4420488d515b6248c1f88025132618f47658f19171237ec10b821911ce3e4c6198c1b073a0fe4479859f103e26d45a389db0a6626b47908bc51036064c75a41bb81062e3428e82f513962e445c1896b0be228a45d28794834f3e0c5c58b87171a10245c183271a66347446a8adb1246368c1f889931c4e2ff41ce83f9004a18f47658f19171237ec21c8219167e3c145768c7f103e2d1c1b981a71e86276c10b8f930a6636d44d68bc9171208646998d1d1b462e0c1938dfb167e2bb47658b9110362f3c75a81bb0665085e5c48083171a147417a89cb05a62d5416885ed02ba0c5c108821715a60d4c2658b031736174429185af0801069e0418b8d0a3a0bd44e587ef08222e2447584470a2a16740d38ced10f110e65c48083171a14745c88b8505ea25ac21c847716de3172168c083171a147417a89cb0fde10445c4802505a61ba42f684ab05a114565c680830b8a26aa21ccb830d2a020c58989fd12d6296c453843917562c6226fcb65171112fe25f87710a2a137c19c46279f2614ca2a4cf83102d14ce6068f830b321e6226fc72f09be3e0c3b7446d8312306221cc49d00490f9e40980978d322b1c4e740839706025c5c88977171a020c1a6c7ef170d020e041891105e607de50e897c8107020c5c38025170a2e445c6804b03ee025c4bb86e50bb6086c5c58b37171211d45e0895501fa0d341ac858f0bd50d3612f8d0c81fb012c23a8cf50a662b6204bcb91170e020c5c28b8d009611d43f7834d03ee020c0128b8517062e245c6869505d618f476582191a3a23546f280b511b237ec31388011866025c7138aed11e60f9c04180fd17110f9e78286b9168e276c1538f43178a111c2b8837908da206c02a8eb4812f2e445c28b8701062e3402584750fde025c1a6cb5108ce2884488890f121a32244e58bc118ba289423883e316d20b6204bcb87010600945c28b8303ee2e245c686950c7a347446a8de5016a236457282191bf62c144008c33073a0fe476587f91f26102478c8e2715da23cc2cf8097004a2e1476581f71712086468e88d51bca02d446c8dfb160a20046198e2715da23cc572839d07f2167c5c3808317062e3434a82eb0c7a1fe47c984470ae20de423680551d6a206c4148b47076618aa04bcf43012e1d9c75a881b0c6626b47908bc51e0a03f64b58b6f0699020e0fb8b890432347446a8de5016a23646fd8b831a660c9c56d880118662e441af8c1b010603f45c2843917222e345c4854903ee37946fd8d1d1a662e0c1938adb10022e2410c8b9106be306c46a80b511b230cc0128ecb11e62e3431e8db501061a547138b451b462f3c4148b47054e2f141ed8f05180e0d1c44e896b0be223f41f3888306c6133221ccb8d1e8614c431e89db1d6a09c45a340fd810607dc6f28dfb1a3a34cc5c1832715b620045c4821917220d7c60d88d5016a236461980250a9a255c75a8f0508722e1410d8b8d1d96389c31e881b168a2f146038594810707dc5c482191a3a23546f280b511b237ec6998b83064e2b6c4008c3315ca0e745c8835f183628ec0128b8d1d9618f4479808301fa15344ab8eb51e0a206c21c8bc50c7103f604181f71bca37ec68e8d3317060c9c56d8801171208645c8835f1836235405a88d918663b2c4798b8d0c7a2e1c572839d1476) (ReplayFast.packedGroup 6 0x272c0908b8510ce1dec5c68b87005601fc224837908d2064c2f885f713be20242b98b9318d216d45c48ba30d3a1fbc0ff83d110fe09dc3748b3b050a32da0c9c1930fdd074648f8b888327104413b863303a104865c380eb84062e140fe80eb010601fc5c6812100861dec552890f121a115c634825f07c6081c10b8192840f31a403f87c9171216740f6420381d62e143bd8aa516d23322090c0eb170a04840758083170a1dec5c6807f08ae2a94265821706b2064e20887ee8243020c3bd8aa5121e2434634807f01062e343bd8b690f920dec265867706b21e52075c0eb00561c3c1c48a1d0c0903ae5c28b8d040e04842ed80eb00fe0bd40a987ef171a29641e382770702234c16283d70c0904865c280eb171a081c03f815306f631c208fcb8d05ea122a075cb850326007e0fe8b8d08ae0bd4010801f003214743bd8b89011608543168121023e2c9c18c857b0b1e22543b48959006e03ac0268cf905b9064e5c48b8d170a081c20388fd03fa08bc43d8413050a01fc7828da30562379405a88991e863b2c04582150c5a201c3478121023e34cc78c88d903262e345c2828500fe19b42c88b8f040617dc2f88b850ef609b4131825f048e18ec2da8af908a5080e5c6866d0bee17c40fe82030bb618020c9c92710ae347c1fa86f3055208ec7c9839d07f231fc0e88dfb1b6a176c4738c1b05b22d1c4ed83b3164e0c64376857b0b1e2e6c71289a504aa0d1c2288192840716445c78285088a15241018af9196d1c3e0128c47005512de1c086e9144e2902137c4b7077109a6134826f03b1146e28d8b8a86670c54199402f805e2e1a2dec1fd0b79069e05f81a717210d961b280828deb098c4e446e987021ba2254c4a9168d1bb60fe89c28dd30af44c68a308dc7045c1fc46cd83fa37944df46b9862a379468e88d501691a4e2cc8024814f029c5c84217842e2e420b7c16f17210b7616e8b9087e30fc45c843e387c62e42059c0b31721091e1238b908b6316c45c8405580aa2e42347c33d1721056e0ad8b908407080c5c8466d8e322e42334c86d172119266728b908c77316c5c8454d8a9a2e4231ccb71172118ce38a8b908c4f28cc5c8460592422e422fbc981172117c64c18b908b6b2bcc5c8459b8fc22e422cac96b172115865888b908a931f7c5c840a796d21f7c3f080a70a4728545a8451b8106145642782648a2323fc04184ed954a030467144cb954a1edc47d44bf8246389225bc0e508c1122e1e389588803140c200446d92de08545a7892885bb2e240fe827714ea11b459385db05b90d761ae8b90864b006400f802114e90c363138b8e82df25dc3f7816f17090c1e4bf8153971a14740a941bf85ea231a0b7c1fd005601fc13181f1037e00ac4c1832513020cac5c48b8d0a3a062403f826303fa223c3c9816f03d210342b783070916256418684f50f5d122e487804d008633e43f48277006e0aec22b88ee837f00ac0fe8b8d04c60c9428e845d04fe1d1424585db0ade29045238b89057a223c3c981bf061a05bc18389590086104413b84d91291122e015807f04c611ee0fe81e882df163c0b7432592d61fbc4c1802b00fe0e04192891111fa285422b847b005601fc5c684070822327c1e38b851396253c3bb84dc88f7085c5c24325930626045bb421793060e0446f832516bd04be10b85f71f29048e5c381fd0246020c0978821170a11ec5c4412f825e11ce2f78b8c85fb2c345c8412f826e18645c28abd02da048c0418dc7025e1e1c1b68a470bb606b603f845711d904be0a18619170a2af40b68123035a2e3c5c682c5025e020c6e28dc70f76220c55288970f6e2aac4888ad505ee2b642d282fd087301fc22b8a850b5a0f7c1ee893685fb24341b6874510560ab41b382fc835b048c0418dc71b8a06f42cb861903be20841648b91087225ac0d685d3162633c455288970f6e2aac5c48b4f14c224444868b8d02ba25941f48317061608a41e38b3908e606644af860702d60da20d6c4391722077c41082c9170a371c30c878712d6174c5c4815d171a14840d6836c88732e440ef88210592048c0418b850b2e18646e3807f0822115c15d851102b62d7c3388b8902ba0cec1ef8b8d07d2148448881ad154a1e1c52341df8dd22e22097c123010602fc1318b8519c604bc0918083154a277c1bc81de825f048c5c88b85010602fc13186191b8a2c4c671896b0ce22a943db8897122224341148795117e10e4215812e88f7098c2cb86190042223c2428a75055e176c11944398332236a1d3c77b054a09921aec9770dc90ba65c682c506ba0f5a132c263161108d62328a0e824708d40158b8302462e3417a851d0d2a2e1455e8dc71b8a0e9c0de85970c322e240238c7704ca08844ac8a1d009a012c0cf86ed196908d6091818904c62294174825c83bf115c30c8597082201fc5138add03a311b43384123971a048c5f681df024611dc5c685c5172213bc27284fb09e606245c28abd046a2e0c015897d096e2a8447e8a9d0d2a25345f78821090a0a140e88438846b07f403f826302462e342dd85af1b8e37140de89a508ca2e6c2da8b8883bf048c5c68b910b7616bc6e38dc5037a26942cb8619070225dc4b5802b08ca01fc5cd856d12fd048e27d8b8d024637142778345033e16ec2d789a5062e137a091c5c517222e1416a812305a6))) (q (q (ReplayFast.packedGroup 6 0x1c41c0811d008e26d445589db09ca02941bc8070814b16c40528695143a25345f78b8b1c4e048c3898c070cc60c34075404780e23b2c5c380830a3a18f417a83151a3a36d45828da3022201540158025005e255c7828b8917062f14440881b008e3ad469985b119160314025846f08660e0c1e4822d06421a2208ec4351e8501c6015802512ae2e245c3808305ea2e0c1c48695143a25341ae85db00e234cc08f40719f0600ac012802f12ae0c546f286b9151223640998b89043230cc1ce8d1d1b6a2c146d1811100aa28ec7828ecb103e03040388f43136a18f45c185b11d6a206c5e288ab13b6020c50e83890d2a25345c3851d05ea011c6038663061a139400f8cb1171603ae0f385ec80e3020c01785c501d5011e6d18db5062a2e2410c8dfb17060c9c68e8333097e070a017c01f171a18f40178f93005600944ab8f051b6a0c546f286b9151223640998b89043230cc1ce8d1d17062e2c713812315da368c51d81110e26123454180c11d962f3c44088ab1f060dcc038802b004a255c7828315171208640998e2715da2e2c0918de51a3a36d40418b87171a368c088871317062cbc7658881031218f40238d3302c63d0c031812080e314cc0d5854d180d011e7828315171208640998aed1bca34746da81110e2622046fd8b83064e0d1c395802b00e2153475a402f971a03ac00f802b004a255c18a8de50d722a2446c813317120864619839d1a3a36d45828b83064e047402a8a3b1e0a020c5c38da31bf6048c0ae84c11a66070c16c80c103123e0c023826d0a2e223459781e70c7a1a4c713880b110222ac1b9815b170e020c0c48b89005e209406681cf11ca072c5aa415b9e86018c31381cd13b63ad45508ecb0cc60c7c17d87630836110c1d484a0829b25445c84133862a379468e8da3032a20046fd411f971a012c041851d0056024c1f08ca906e2047c1f7820e82372ea408d4121980e198a02acde5171237ec10c805482370fb408d411d9b6a368c088411b9e420b42068c8290951030678280b38812245a04bcb891bf61aa202ac80100a90226044808300fe2e14060811b016623b4041807f0182046c1b28b8516a22e2c23d811d155a14a45528b8d012e042c5c48ce30b52027c3ce4097970a022408d80b31f062e1408d8aa516a22e2c04483650106025c0d38ce2812f020c5c381fd00fe03041de811d1f2a2e3c5c2811b16a2389c3668de51b6a368c1588b8b0246273446c8bfd0dc62ab42948aa5054a3b2c5c68f050fde0b4c2088043074e34cc6078813012e207c52e8df9043a3d0c1ac80d08167020c059884c823b2e1408d8b511c4e1b340fe8de51b6a368c1588b8b0246273446c8bfd0dc62a940448365155a0304765808300fe3c140908b891bf60864671880115da02fc0d381e9103e3d0c78c8133109a2d1c21189db023a0ee2099c0b3170904865c48ecb170a046c5a88e270d9a07f46f28db51b460ac45c58123139a23645fe8aa501060e041d38d33181e204c04b88f31e0a207c426807f018202241b280e503d21b8c5568ce3064a069c31a8afb1e322d1c21888ed13b604761d982af057a291466c862a818302245c28083003e2e2c13180c1023723f404440c1954a2ab408d891b19c602cc060411b84c62e1c2ed82b514920abc0b78671048a090c11c8a4d19c62b8c0d387850b25022604480eb9716007a044cb8d0c7a020c76580891d6a07f46f286cd1b6a368c1588f050246273446c80eb0fae02fc0588bfd1e8634cc58b8c0f15060f9c40d83fb178a22ac4ed83b3025e198c603871281d72e1c08d87ef01d5046e5c2811b054a2e1c42889110f6e2e244e58b87170a0a943db8183171a020c17b85ad0106098c22b8b8d170e07f403f811d0fde11b456e411d81062e1c0fe807f197e176c338835d169e1e545c7815d0265046e04182630896007e356801e81d72e1c0418457170a05bc32485f70be20abc25b8777101210443db8622814b1ab4075405595da306c712812317ad007e08e8b8900aa007c0128b8f024207f4226811b170a1dec5a880a5112e24344ef87b7045231a42ed807f0c7207b4470859d19e600d437a8b6314e504765c6801f171e048408e84a28237015400f802504da098c12f82470b36029e5c2852280ab2e1c5c48121003e2e3c0ae8025171a164417f8348803f04845c681fb08d23c640bb8d1f11aa2e0c7658f8303fe0c245c28da303fa1dec05381951bca3c1449188d9089201fc204837903a215cc71286e317fa31fc00f88fd00aa2e9c0b38db5185220c456a81111a6616f45c48dfb0432046c16c8881101e0a9c7908373029a176c17e856102b6333c38e8193057a20841a385b50e4a1dac1cf891d061a294c176414d829a2f8424283470e4a0e7c186852d14c2294c65c84170f65007e0fd812103fe2e140bb8b8d170607445c38153003e31c20ffc12103fe176c535890f121a277c11441ff83fa07fc0538b8483ff04840bb8b8300fe11341bc8a6b121e2434634825f04de08aa0fdc38902ee1b942ed8b8302422e14053807f04362e1c1bc87ef060d064e1b187c3173905de0c983891a2a345c50a826902ee1b943348b8d170a1dec433821b18f219345c3851d15aa2e740ff81f90f6a07ec2bc8189081e18dc3ff41ff8cfe29a451e8538832704845c68b87170a1dec1798acd03a2) (ReplayFast.packedGroup 6 0x17042d385b30a86153c2a3803f00a306145c3403f80a22e143488b8b00ae218443580e5082206bc01f81aa80af2e2c3bd8403034e06bc15580d70bd6071436d4051813a00b2020c86b10ce03b401a8b82805b2e24186400b89ca17045c5800b005a0b845c2402d9716020403f8b8302422a1a005c54f001613e427583ab075e153c09c804100a200b42074041865a015c020840e82730c54208400b87560ebc19b800b027209dc18acb89027a0c3609d8b8681e32cdc2318b0a80d31a2c03480f0860f2e143a7867c85fb2e0c34b840a857f15a41dc402f805e103a108c3c5042108d629282bf0469083e1e2820e83230f140c8420b878a082a17dc837106609e2174c3cb079a17ea172c0bf04c6170c12b42e388ee0d12170c86700fe2e0a0a9cb8d05a6054a042cb8504ea0cac3a181a4807700c401d868880df021403742dd970a1d243d8867e80df01bc34642d9865619f2168c6570cd50ade383866f0e010ad62b4855685532e2c130844a854321843f5885885372c4c2b5855a8533178461a81fc84d31dd428c425993ea280426d425590c21dec42c41c38cce070a123c189170a0a9429f42458ad201dc1dc42438922123c139423b8d4a19aa07bcb8301ee2eec07842399d723b5211ac39b1bfd08be13e801301a21e32115cb53118508a65a98760843b2d743e0421b96ba18c210bcb5b0f7d051e2958146828317240a041918a260642108c72d0321082e289820a841f1cb410541919fda0642105cfeb0321073e7f481ce840f3f9c0e742058e8e1f4434141c384fa1954327416b971e160c0e140ad84fa02b436e406d84fa0244036416394f229ec0b5816284070ff45e183f683ff0a445ac41fd90a62e2a0fdc28d146903de07b8b8281e303c45c140f581ea2e0a0f8c4c3171d079e0af8b810eb907463cf8b84832306447fa41cf83223fca0e6c28904ed070e16984c6837f057426241ab8002027417340f3970603dc5d780f2834f2e24108820a83270abc0b041919fe215ac7f741779f4a133c7d3416f892a124c139416b8e4e1ca45ce416394fe29ec53c8a7d04f21c843918b9c82c307ac5dc81ee82b7161c2af41538a420d2a0a7c37d0ab105361be855a827f30042ae413397161a8442941318ad2156a097c6a113d5048e34d86d882432e0c50186a10db1047e2c48b88811b2e242c2808d040904765c485870122081208dc5870aa903be4b1896704e903ae1cc839704e503765c1845700ea03ba068c38d071609ca062cb7d0c3502965bd813e804f1ab442c400b865e009c19b400980162dcc00440a196d6002a04bcb670015000e44d8002800f190400340898c06000a041c5ff0005001600385f3000901c629a800880b70b8c002405585c20012023c29b001100be14c8008800304c4000402b81420012013c05b000900960138000802f000400b8002802b000400a8002802700040098002803f2e345c480250056007c0238b8717161c7c131880d0d6222942d785bb031201fc28e841d00aa00bc14b89e9070205bc22c8a31077a07543ea8157057216a202ac0251712007c0238477170e2e2c131880d0a3a22942dd85af031210743f784f309f624bc02a82b705d20a842d4815709bd01565c4802503fa098c2ce8277167a17f43ca862d055e176c49480dd0dd22902023cb89004a02242ca801f171607f410c8de51bf61cd471386cd11b22ff41ce8b871b6a00ac13181231f06174c5b4851b10a22d3c69988db109616841f88adb1e86189c3a98ce7029a3ad404b8b8d1d963c642cf8d1f0c7a206c4da80d113b604bc08d8713170a0e8c5388510805f0094015801f17161ac405f89e48057007c0158595011217c450a8b8d04fe2e1c5c4802517161e4c13188a5065213cc51b402b808e00ac48888fd171a00945c4801f171607f403f852904c600bc04485d30ade1edc02a802508ae02241da88c717de1e545c3402f8dda0394686802f0f6e2e1402a8c8102d6096202ac025029e14a400f8b8b04c62e142838c8119c6127c5c380bf0b9a149c2e3895e808f009400f802b09de13c44af402b869a2e24012801f1716098c0fe85cf11fa2e344888071078e020c01580251712007c48888fd00e2020c5c58263171a2e1402a81fd08ae01fc5b789ed014a2e240128263171a0f1c0fe85cf08ae01fc4888211005e14042818235174a09dc02381bf14820ed460a40a583da22e41da83a5118e09dc2f78c8f09b228fc206899b13d500ae01580a5042200bc2808235174a09dc060c153170d02960128263171a2e1448881fd00fe115c0f688b90bb602940238a40814b00945c481fd04c601fc0f88457171a09dc56e8ba51a360f7c1ee8033134216b2041cb8d078e007c5c58089010600bc05289cb170d02960128b89171a0f1c22b81fd00fe098c2088277058a2c0c15d85ef062e058426c8aa905ca15bc1e14083804a098c22b81fd00fe02240f681f1076a0abc463836d130e09da038c0251712007c5c581fd04c60c942ed8071169e19c2038c021003217aa02ac025171602fc304844d0321011e0128911057a244c463402f9712009422b8bef097500ae04485af004a02241318400804b2e345c380830a3a0bd418a8de50d722a2446c813317120864619839d1a3a36d45828da30222015451d8f830056009401789571e0a2e0c765881f0182)) (q (ReplayFast.packedGroup 6 0x2e3c2c1800e804f0a2c013810b0aa20af40c48b13149229041578b8902761084221428b8ef62e2432e84330d5a1f0c222418f94f229ec35689eb142e288c26d8ab70cf5041e35687c312d61a7c2f08b0b10d222142668a1706cd009e21986ad0ef6009c2e087c31712111432e4027857a2c4c5248b890886197428e843312d61ab417a82bd16262904157813b14921dec2c3815b0ac6159c21a828b10ba21f43e1802703120c642d4892116ae041c0c74445857a10d449644439886197221aca7914f62c4c21a8a171446136c55b83eb0cf510d6356896b052e0d9c54e8294886710cc21a82bd09122e3c4968c42886b10cc5c186a110ce0af428e87e516322e245898a491142116c0df4433889a0c242df8433021a154c24a87f3187d10ce1c882bd162629045c482af089a0c242df813b187e0ae43f941d583aa1562218c99f04ed10862d48318883726444c6837885af218c16b44178f9e155215ac37d05690fe65c5887904a1047e59b811f07f1104e2b4837d02b504f62b58b1302790fbe5c4858707dd10362b58b130aad101e1be8130880330242ab43fd85e627021fcc385026103762b4807f03d900c6018827280af048406e8272801f004c007805687db1f2c1f643a987522e321d1c3a317110c5650e8314814b0abc052416382c607ec26d43f7916e29021fac587174500e62eb80390bb10a4e2e1829287131acc50a429388d20bcc149430386060e221f8c569029d04160828b9a87df055c321434b8412178c2ce422f8bf2073e0e784e2815f024c1a54045808a02bc11743ed8e7e1d541c1429d853a09ca149c391089a02fc21f426b84d6117c14943e384ea08ee33a823a87c321d433d43dd916a292a111ce0f0446384208dc391023505f62eb86c882f705ec0be874d116100e66108704806300c401c429d81d617d2103c20709c508d614e8dd7046900e601c868887a315ac4f743cb849e0f2c462837d0ad2157a1b1c07f06c50f2e05d80b704850f260db81ae8447088c5c443c58b861a7a1dacb43065d0ebe018894e875709cc2d480eb00d90ea617a88951736142c1a743a588220df41e1421f9c1e087c70843a38b0e190a0a6c58702990e7e4fc82ad0d8d0e6e04081e88717161c1be85690ab2302c098438984e602441f94057971e090c169805687071e043414379855e29020f7cb890b3a07ba1b8c695140627c21b2cb8b0b822afa1b1c56b15810a4e2b3829286bb265c4ca8a4081e72674079434b841203242fd4349935e07ea1a3cb8b031609421a2cb8d069e2ed419140e1868a2e3a06fc0e101be0cd21a2c521066501a65c1826300d10cde5c28861060d0cce5c7858508410cb62388b0a84a72e2c13185a904a50c7e5c28613063d0c960f7813901d20f1a190c07f03d10c7e0ce85dc8633098c12e431588ee0fcc1658b8c861b136c5ce8b1d14850c062e28263017e0bee0c4825c84771f3432d823a845f0c043d241bf971e16140df400d801a08ba090c48f024101467d28fa702ee0142178c7cb0e861dd434142e18f9a199c329823a856705bc2ab429982de0aca101c18713a907f65c2860d060d074e5c78a7d119e1af20e2cb230cf503d607a8bcb01d9069e1218b8e81e72e0c03c80f2831f22542d2413d8aae300c2ae413983d200ac0f741338d462492090c38b05720bc441140f18d5a256a016cb8310e600b2028c4d5173500b65c18a030c2e1ad2005ce0f05f63842001c5510a8e153c2a185c10b7e002c0908003005a014404e885517190146028896b1269014653d8a79170e2e145c6851d05ea2e2c3568b8d128204f41e3894b12422c2c14c8b3110fa0142050c093127501464f5836700a1025e432867a80a3116449940038242002c2df85c10a86153c2a3855100a22bdc01682af170a2e2c5c1892b0d42290404b8002805b153c01640978ef2183433e4051805a2e2c5c186a100a2027449581fd012e2bd45898b11027a028409c8459077a074c34040a1970e2e0c350827709ae04cc078812f0142058c2058081108204b41dd40979706025c0c78b8b013a014414188d1171e02743ec868103a62e143f28c82831f04f413b41398d4204bc4f38477034d03c622c82bb0781025e5c586a1125607f45c3869f013a09fc14484d7026629fc4168139031e11740788b0b07fa025c23b81c513d504e635082e112ee0ff4101813907ed0b865858b370bf60ff41018138838b21f43f84139812a11dc49e4133971e145c34241218b822e2c356800b0b7e17042a1855102720484001854f005a0bb2001cb8b170624ac13f845d057a000c15e8081038a0eea001c00317062e2c4fe88af13d604cc2054003878211644f389eb0816000c099c4710265071632c88af04e904ce3758132834f244449741218a9e00b4090800b0a8615444a04139801617042a1855102722bdc0d38b130271069e49a8b8302e605c45c28b8b0fd614fa09cc17302e2002c2e08b8b0aa2150c0e2800b0b7e17042a1855115fa069c03f8138834f2e145c1817302e22e2c3f588670c1a191c0d389fd0d921bac4f541a7834e0f0467d41c5970a1fac34f886717060b8409c41ab88ea2e320d3c45917d61adc04083ba8273115c1e183bd11762922090c2af148d015e0ac84bc8017002c2d385b30a9e151c0168b87013a143415581a6807f235c360400b8016) (ReplayFast.packedGroup 6 0xdb45248747115e03bc16d8083154910061fa89c6843f093c10f43ff8e0e1c244138b1d0fc5069e48a81a6843f244421d86af14660c120e6c24300ba063a005c21f039a002a099ca030d5e04cc62c89e8826723f409943f38cae24121f5c2cb07ad01e603c83c701bd01ee03d8ca683ab07545c4426784ce097209ec13d17150f561be841107fd0f162e18b8b10c62c1c1e242518ef60a9412843d380fe03021e4c02717090ee6200855a876b2e143f5867c86071644181403b807609ca1ccc6530cce19aa1aec2f5076903165c180370189001e0038b84827f04fc2aa41cb83962e2a03ac38d00e901be1cc80b700dd08ee4b3823a869f267c3c7432b93060b42147cb8b0ef6312a0b1cc4b1715052e5c480b9817210f420940b9921a243c2168911065602e406780cd04860d3c05f8b8313ae052c35889990e121c1c06680cf065623f421b843d085a10944888b8f02c62e3c05f8b830d62266438587090e1a1c1c2128af1051d058e2d188fd12222e0c4cc87070e122e3c1ae856b0f1502e65c5877b08e21cec5c38b8302c602e405e4163955614a40b1435d82de2a9a1a7c52906562e3421689110a961e42195c43d060b15a4210414b82962e1a14eca730081052e0a58b8b0ef62e34566842d1222058e5c68c7d188a041a05ec0bd02dd052e5c6816310f2052c13f80cd170e238c05f8b83198a330c051809f170e020421b84250ad2179a0a5c16310f209fc0668b8711c602fc5c18081086e10b42128911142a2e3432c85690295058e21b8425053a2e3405f8437087a0c14216843d086e033c06680bf170619641dc8b8f022a0a044ee89d712221ac41958a150e8a2e0c330836d06ba1f6458c887710e205bc555852915aa0d3c1ad8162860b2e0c32c840d190e0af4182429d975a0434040829c8773090c4888823057a103464343af8ad232fa042cb85010a182c3dc43a9933e172a1bccb8510e60c1a190cb870312147455c429d8ad20e141dc429986a60cd40f5c9111549072e3238c3b0bc104ee2c083ea815b0a64139407580ea02b2097c017002203ac2c383f2825b15ac58a855681af098c2b48320818315a4072403f915a00fa001cc0b00062e245c68b870276030403b829d04e608b40248547018201f45c682f5170e16842c58bed090d030606b8b83171a000c5c3851d170a17045c580270b7e2e241bc85510a86151c2d385b305ea320c06087cf03d631141d440c1971a2e2c5c38027190614745c4812d018204bc22c81ca825f04bc23b8a1d17a205441e443a9842610420e5c5a108a5035e2e08b8b0a862e145c68b87004e15442a385a1171a147422b82f5188a114a017c3d5075e09ca001cb8d08860bd45c3851d005e01dc03e822d000609cc024840f01ae122a017cb8d170a2e1c28e85c117160bd42df86ad08a20de42a885430a8e320c22e85510a8611446418b870b822e2c2df86ad1712110c1bc85470b4e16cc0e5820900ce000c22d8b8d170e147422c844f13d611dc0488273045a10141e98049005e0ea222dc3b908b5117622e8b8d08ee224222ec9eb08b20ee437c899f08b704d422d445399060ee409a845304ed116e5c6851d05ea1684622827688a7006403386e088a32e142e08b8b170e009c5c6444398160a7615c80170022005414e8b8c86f325ac2e08b8b170a2bf44c089830fd61cec5c1807f0a86115c47682bd15ea19cc5c1807f1716218448e837882d72e7426d8a8d02d50f7e01583de884f0aec1d24421829a2e2220fc583048615621e1c07d133e0f0a1efc09b12160f7a1ddc06100ce0eea1f2cb830cca27f420543df813600ac1dd434b882224e2135c9fb1151009e17a8026848f16142ac413d8fd630e2096c6a1048d009e0138b8310ce1a8409e8b19025a1f9428e8c45088609e4144810683ab02440c7413d9712161c01387e5170604f42448b8f092a1a844338b190a3a3114221849d04f209ac14480eb0b3a01241f28208827b009c5c186a110ce2c6409e841f084d009e1a58c0b0b6616fc5c486ad0b0e009c28e8c45020e00841a982c512b216941a78049052e1194210809107be0a740c281570f5e1f5400181d488432e240368209155223f4628434b8a3a31142268421143a0d2c02484528843113424984950d5a108401382970a3a311427088fd0c0e11421a5c477092a2e242c3834b02dd114e28e8c4512b211461a9810687cb0f941ef8b2a889b104c5c4434b81d602441a5442188d20e44210406d8b4e01b2222c8610e9e19fa221c74b14fe0db20becb8310ce05f221fc0530b3910d637f81c905f110ce3818c2b0df910863f9844d087d0f8e50e86ad0c9503be07783e287eb057c17340078c261b2400385dc87d715d42e84027804e0c661c58b88825b302c20f405b825a016c191429b8b0e1562145c57f16ad09ae2c3829a831f2e242c2815d0bf5042e5c4858511b9041e1fa8b8880e704b402d85a480db140c13540278ef610cc013810d1816125415e8489171e24b453d8a7912d62e2462186ad05ea2c4c2a585450a3a16840858433004e12245c7854b057a24b453d8a791712310c17a8b130aa61474021804902de01cc0c7847700da25ac35680b71242041a0c7c073171201b402e86e10515042e08581070f861f3c0c783eb110a191c136860109150a2e096805b069d042e0c48420801f)))) (q (q (ReplayFast.packedGroup 6 0x2dc1a0884510fa07cc3ea8ae901aa15ac5868b1106c6183a06acb0b0a8a0aec608407182be0e540d78ae108f221145858b8903e61f542a2855312d603a457482c508060aec5e88bdd0782119403884551551033e12580050aa60eb2064c0610a95028e14281c9078e313a03cc9f713d501ce3f7837d128615a2002c00500c3093c226405f97120574655810b031e0194670405b9d9623a476b8751110e143c42d8f250eca26d43b68f3b13b6251c7ce8faf0c4a064418d81cf17d100e64338970805f2e1c0ac87fc804b161409f401b859a0d12003ca15160e0fca002cb85000a01e438d8569005e2e34488877b0036092c0038aab0a5200941e3803900b600140178079000e1dec5558ad50c8a243c486824f0ad21dec4338b891562053202dcb8f048600a419184b105cd00e6030823f00b2017c0f4402580c215a411f805f0271001e0308569000a2e34488801b00f2001c11f84e100be04e40f483c700b2253c012816e805f1dec00d8079000a001c03086af047e3444552845913fa13d42708493092a15a45c6837d00be32c409c81e904ee0f1c02c802e8037018403c8005047e008c00d871b0ad201ca003c8fd026500165c280610ad208fc02d8023003601cc03c8867047e01845c3805b019a033c1218b8f019603243578005000e038c3ec888510fa00e43f3407380be07ba01cca0700e5001e011801b06da0abc0f7853d0b41001614380050072211c41d8006807300e40cb817d170901ce612881d09b5016e030823f0ad20e1402d8139013e21e408684470785016e06680cf04862e3c127811f0496016c14481d301aa09da02dc43b171a028c1c28569019201e435780e701be14a4051838500c215a4064807900b632ec03c405b8bae016c03980cd019e05bc41f8cf081cf039c22382bb078e12e206ac15f01a901ce03c85d701920184357823f058207d404086cb0c2a07a413c87e700bd016e06586af047e043402d807310f2013404f839b1a15037e05180cd019e01841c2856902de01e411f80df17122e341798cbb1699037e06480790d5e175c07d80c900c21abc11f80df058202040f482af00be268c1fb40fb81ce244455640e78bae2e3422383c705760cd45c28b4310ce07d206fc83f1555028e06680cf04862e3c127811f02de2e1c12582770506028c43c8d03022a037c0af8b8d0086039c26880e30ba9037e12580cd019e05bc06f40e78a52103c2be832281c703340678243171e032c03c86af01c61f62051c0a301bd038e50e82b681bf26c456240d5971e233c53e86bf1361017e04f8b8700c2092c11f80df00be030c08080fb021226ec681812b022a15a40718ad901a9038e4cf807d07be02aa06fca1d00f21abc47b88fd019e033443c837102de0a044bc82db19e1017e04f8b8700c2092c11f856900be109421b842d10f2043408a83c3171a33fc663405f80be15a4127807908b2304c21040d384360c3a02fc0610ad20abc03c824f0d5e08fc069827d00be016412280c103da320c15e82bb07be09dc1418a4501be017c03c824f01c60a0c02f8a1d00f2093c357814712ee039a0a3c3d900be2874357855b12420e0c0af8ad681c7304c1ec855a81bf28744c78a150d56039c68840d380c2027c03c8b8704961abc11f8d0301a609ec014802506fa129c2b480df05762e341a780e281bf0f0c19a80d581be2e32069c09f0192092c06980d5028e2e3467f80a481cf0ee45c786790fe21f6443e82b681c7039c26e80e281cf037c19840e3855e33fc484840e81bf33fc1e340c980f2018405d80bf016e039c071871b0ad2035c04f827301d632ba03cc061170601e404f80d680f32e0c05d80b704e604ac086807912c201fc2b4890280f32e0c05d80b704e604340958d03017e08fc030824b07c6089c22c82990ad22e34151807901be33fc19280c902c10a8e0f482af11fd032606481b0853301fc2b48cae834f2e3476582a30ead020e3a787aa80c301843e687cb107a212435781a7092a124c43c85a91706287404141a7970a01843e687cb0a4505e652281a50fb1020e0fe898e80c3092c0308b83017602dc0b78243171e28bc5c68cf102f220ec5c3808300c22e0c0bc8b89107602ec05b8243171e28bc0d3824f12f20b845c2874f034a1f64523822b8ad60532041cb85066e1d3c5a88083034a19fc555890d142a0314294827f138e188420085a902be29441158043025604340d88405148a291c45e81b90ad60a2413b845700d5087e15d829882f31abc12a8b84817303a44844061943a087c11a80610172092c3578b8f05ae218c1f987070e1a19e43738b8d05ba05e44e3874702be06c45c28cdf16422c7454542dd931e285416186c313d108d65c38b89039a20945c6421f81721abc3c08783041b28741f9898e810b08d410c80d880c3287405c86af170a29bc3a7887d110a0eec5c2874f0ef602e43578a1d11ee2e1c1f9821f10c6092c4868a15171a09fc4e3815f03620de404282dd0cfe2d0c0dc81c1041a03ac0308277078e0a2415d8279066a197c22b845905f90eee5a887c713d212244fb8a05171e136c5678a47163a2e72106c15f049600a44a283f50a5233a2030c71b041a0184032853d0d01018603380610e360eec485420d8bf6083429e83de81732e2420680b91709103606680cf02de29aa202cb250476) (q (ReplayFast.packedGroup 6 0xa820eecb0705b609d420040e389320df42c180e2810721843bd808283a711243f98309187d05a60b48f0c810b37ec0428b8882ab2e2451781d302aa1f3c1c541d380320b5a080c0450201072e002825c82df20d40b741758ef6072a0aac019170a055435082550f9a148a0aac7cb0f020b5a00cc01902aa1f3c18c41558032210c3e687cb0da504be14381b90f79031e50188fd02a902e635780050d3d022647e812e810b2f640e6407b833a065c0e8400b80160212038c9b703f50066431804d0d422e140e98911011224343bd8b93171a221443e86e70dde2e2400c80710032074c04486ef110a1a84486832b170a1dec13a84290e860b7c5fa8c9d14a20562038c5870e9e0b7c18f830f0c5e085c05c81750cae0b444e9840b0ad2115c0a6807b049a119c566807119e902e63a78b8d0ef609d45fa82f10482056467a815f0eaa1ef41a987d5183e02e2038c0a9078d00660268b8503a62e243778b8d10c61a845c98911128a031c28e8151003210544ac8411142a161c1e383f305a201c41c0893a8017002c57641d3970a1a844318b9303a6170453541d394d6218c5c286a117261dec1be804d0e9e221443e8b890b0e2a445c7819119ae291c1b087f1029e1fda069c0d30c3d073e1c2844707f907367018698827b01fc15f40d581aa04f20e4c7811549071e2d5826680fb15ac58a807c837f3afc11c41b5971e1a1c60481f083672c8450083e0835702441bf8a1a83432e9413b419b8e9e2c8452041918ad62c542ad418f8aea160444a418184f21f641ee416586fa05920bec445170905c649188d882df07fc4de89b904f105962c280e28147028c5c6405f80be2e1a042c36f010905866708b8680f70e0403d41598482078c4bd81e704522b8a06ac6a701a9025e590809681eb03d45c14155943a25cc4f8414f84c6170417d8138828f25cc1f1403f91f225d401f413980522e32099c29f0e65002e1118619157a002a097ca030d423442095c29904e50076011801c8013002426d4055970e062402a411f86fa0d2a08cc0370cf9038e2b480e3000612242af410f88ae32ba084cb870096043a070cb8f059a038203cca1300f104161f58b8c820301d40b7409b970a05cc0b88611076901565c38b89171e145c02a406b81861b7a00ec01d058a0f52015c06b005614ec104402b813600ac1df40ff88ae0a6207dc2e51715039e00e842681c7156c605855881b724442b8895081ab260c1cc402981b62e1c28e80e30052092c00280db08ee24bc5c4835101a9038e17a80db9712161c5628529170e00a41d840d58b0e035206cc527051503561be8bd080ab2e1c5c781bf0666015402f40af88ea024c165812e80f70ab403d40ab815e2e2202dc45700b5003e5c78521001d01f62c1814e80e734444f58979142901765c682d30b062b4402e406186fa107a02ec4910486340c328405b96260f42014cb89005101660b7841280532e145c3805b05aa00141258b8d005211a421d85df02960c4a014c06100b60794357805b170e01740308b85171a036411f824b000a035403986af049e016c5c3805d00c22e145c680d9047e092c00280d505aa147417a8c7713960c4403e802906fa104c2b4816f00b203044bf407d971a0bd45c3851d08fe251459580a912b206d4232848706ae3434045807d042a15b42b78105015501ce06d84670086298c28f8ce500e627aa06fc37d0ad2320a06dcb8d16a2119c48885290622256405485691a19036601381b281ab2e345c382d519d6192c24182f5004e0802030c24f060901760aa8b8f170e2e2419d805d171e2e34412824280b7018402d8b8f0469033e2668b9d161a2c2a066c2890bae0e5200ccb87171a147400c801d00860c842be8958819306ac644405b80b6161c5c4405b80b6093c20340bf91fa09644f4407181162e2202dcb8700b62a040388b4f017e14da004c0090e220be205fc07100b603fa038c06100b601c40d0806100b601c45c38911171a0cfc064805b14fa29fc030824b0d5e02fc1e58164817f016c53e8a7f0d5e018406488fd170e2e34038824b0d76057c5498b83170a1dec51080d5071d01c62a5885e80b70184125807100b602fc02d8b87169e2e3423482f314722e345c4805b00e22e1c03087ec817f1af453b84ad095e12d44d880ce80b701c4030824b171a12cc03080bf171a01c406686af094a29847c98b4f0a523d0c6da859904961abc11f8b831a3e02c405b84571a6623d4506861d01b62d2c08c8c571be623646fd81c70686001429484571d6a060439b873d170e3c647c1824f1e0a30f46fd8b8908123ad46f282190dee036402d85e8819b1af412584b5166600a45c381cc817f01c435780bf00c201c45c38005019a14bc03080710496037c29489b1019e152a06fc005154502fe47b846b0c9623f43ee8b8313ea28044c183cb063901c65c38061000a092c357815f019201c405f8ac3017e01840648071085d02fe03080c900e2057c1258b83017e02c41e586bf171207cc3ea837701be211c5158ae9174e035206fc29502be1abc37d87010336013417384e9090207743d189eb12420c3c11b862f0a121eb427486af01be27ec2f240df8a8a2e0c0d68cfa81ab0184314407182be0014127824b0d5e08fc2948acf15aa29b452f8d1313620b9c5c6802916ae0e5406780711706) (ReplayFast.packedGroup 6 0x2f7a043c09712d6021a04bc55b03b61f52043ca99161500de0028b8b06ca002404680870b861d3c01b896d11fe1b1a02dc05b0eee33c2043c005120d016e678877f073d00de3a78b25101222bc5258aad12d2293c3604009811a00145c5803717120d943c980090a9e257c0c588e30502043402d874f012e291c44b8a51149a2a6410280a8801300141be803717122e2c3c98587010e2e3418285b70a82026c0028b8b060a170c01b85410b6e02341be8b8906ca1d3c2c38b8d010e33c447e848100f606cc24182a515aa25bc20e8939014224ec15e810d012a291405f81571a26096c358819d00121c0c6478d04817f00145c585a904b5026e22b82f701362e2c3c98b8d05ee060c095409b813606dc49a409b8362055c0a8827308820434463811e806f00145c58b8906ca1e4c3a7809b162a290415e8b8d017e026c0028b8b17122e343a78b1514820af43c98a37006e238c0ab87af00ea26c467f8543023d02fe2408097155a257c4888457006e150c46387af19fe047a054cce51615026e5c4858707e1025e0c48c80811b2e3c0028b8b17122e34007800d06520752043c5ab0aca156a040c9f3069101ee50e88fd19e200fc40487770d4e192c678877f12e501465fc812700a101d65c5818312bd01ce4fd8875038901a65c2874f034a2aac322886f10ea317a02fc0450671015e7f2820e80ab3f9410540459fca081a01bc44103ad00ae290805e804f1a54063401b83de2e1a006cb8f091e0382002c00d000a2e143bd8b8d16a2225c4f1890d0526058a006c0050b7e00342498005092a0e140e98b8c801b00145c4800d0f9e046a006cb85000a21843bd8301100500165c280050ef623f45528b850ef62184183800511fa1d3c04d8097029e003401f87c702ce2c1c56a8a1d0d5a0f8c0ce8d1112f224640f280bf173a2c74525400d970a0014430874f01361dec0a78b8f0912051c02a87cb1005001e5c4815d0119001651786ad000a00ac486890f160e053c5c288610e9e09540be81a5110a21f40038b2512c2034c11d80ef044e2fd44e389f3048205640f18a5114be2e740b78180800f006c3568005005624344878b07170a095443e8911171a053c43080b9066e00dc14782030e9e06940be8a1d08ae346c0138b8f0c8a01140aa80070d8a09fc2198095001a04aa022cb8d006e115c68d80c50c3e0874097804508ae01a2022c3c704ee0cd40e082bd18aa1ef2013c6ad170a0a3c3a78861029e28745838b890b0a1484090805f11c6009c13e815503c1006e356800500562e140be8861121a243c583885903f224445c6814f01720cdc01b828f00362e3c5668645182e1d3c0d2804b1712115c10f8045000e10042b4824d0299011622b8037171a012c486890f160e053c062861f043a04bc1e780f501ee020411e890503b9006e5c6804b171205742908109035206e43568b8d0a422e242c2815d051e060c0c3808d183e09cc1e3801a805700145524027847a061c0c18056800b00145c78489025100165c6800500e601145c2802708ae1d3c43082f5171204043bd81190cfe346c0158b8510c21d3c3bd867f0096147464580a9081e03440e0812d04ee0a1441c402b85ea115c68d8b8900ea012c022851d191602a420780d104e6070415c802a80e700140228b8d030a03445c4810100ea08b415c85f480572e2422b8277010e00aa002cb89031a1ab40a78a1d171a2e1422b874f10c21dec18386790cfe069400285c109ca191c5c9835d10fa1f2c3e682bd00e623c44c7824102fe07b2002cb8d170a0bd43a788610ef604640a786790d5a305c1838a1d08ae147403d8173000a072c0e3820304c204ec17a849509c203441ae894f057a063c0c8898a827704fc27f818f027623bc14682bd0336065a0b9c14f00f60bd45c28d1b10c21d3c3bd81a50cfe19e43568a1d0a3a05d45c9887d0f961f3403988f1131e09041be817303da0af419788ef09c20d54096841719be04ec14281bd189907b63a7819b061a30c411b81ed0fb10636356814f143a2e345c2845710c20a940c481f10d3e27943e5897309fa06340c280d1054a1d3c03d82c309ee139c09686cf06b907c65c28189054a1ab443081f10d5a21843e58b9283e31a7c3e68a148257115c068812a83db19bc21941e18fd609d41da86830d8a0ddc2194007921a001a0a7c14f03e612241be8b890b0e07c45c48b8503da2e3c0a781e083af075c19441f39712104c0f8814f0b8107c650f81ed829e0c6203dc15500f507365828a950399053e5c681ed029e07be0078b8f17121974247882503aa09ca0a7c1ef170a1dec4308b8d19d61d3c5a88acd023224444e58b890fde161c22b814e83df2e0c5c68b850ef62e241be874f16a22b343228467112e244448689cb15aa2c1c16b815510fa1fbc2c3896f17a2038c13b847708ea02542f784d70866291c3868b1d16422e720f6cb850ef61ab444b8aa503d3243414741e78b8626aa0ceca1713ea27a20a7c0e30116053a0cbcc31086a21f426d414f843e09da04bca01012d038e1be8c6a81a721941354083971a11dc5f982e280f701ec0cb819d170a020a03dcb850e9e218403d8b850ef619f40bf80d3018901ee03d849881ab2a54701407b970a21843a7807b01362e240718b8f17060df42c38191148222b458381310fc6053c06a41e590fa))) (q (q (ReplayFast.packedGroup 6 0x1563db802c807f244467a402d971a0bcc03a8b88803314a45668aad02960942003cb83000e2e143bd80ab16a22434583802d0d42015c5c6801900d208344e3815f074500665c38b83000e218c044800d0d4200b433c8a1d007e2e14055877b0c8a119c5a8874f121a069458383f30072263c167801910fa0fb44e38b1d196a29445ce8827148a27dc118807080572e245c18585019a00aa01fc007007e1f2c3e680a6807f00fc0168385088e2e340038a6b17060bcc43186a1121e243454d83c5017230fa01fc007158900b6003814f170d00767c184091e3210644da8829168e025a005cab50ec60152003c00700162e1404d8b83001a00fc44f40079716002c01685c31e862e345c38b83018e01f40038f93003a1c6c782401d801a3b2c75a8e271a3a23546da8b0502e22ff458b863d151e1d5c2cc8f831712006c40d8da30222021430c8587012611d400e810680fb00b40068b851d963ad47138d1d11aa2c140b88bfd162e2e3431e8a8f0eae1d3c06385991f062e2c00585c31e862e245c38dfb170634cc193871b039a3c1440d801b1f26022c03e40078242001a040c475018626ec22082cb01020f52063c00d1716002c01685c3170625dc48a87d10fa628540fb402d805a0c1204cc91108822ab44288098812f276c02f402d970a002c4bb800d166e2e0c4398b8d17122e2c5c3874f0112245458a8c9d02f632843e887d314f629e45758a1519d20a0446b8aa510a214a456a8a51068e1a5406381d9143a28cc1fc8157035e344c2c68cb50c260742005cb8300162e1434a802d013633a40068ad5159e2e0c0d983fe8017034c7138d1d11aa368c0ca8a8f1d6a05c45fe88c9170a2e3431e8f19081200345c58b891d962c5c20c8b83170e0c9c1be858712de3e0c3a78db50016206c4148b4706e601f47c9805f13b63d0c48f809680fb2e24290815d024220940ea8b550486032c471816115a601f426b8a46801704440ca8dfb171202140058619014234ca069c00d1c4e347446a8da3032a2a3c75a817117fa23245c28b8d0c7a3c642048b8b17123b2c58b841906fa161c4b78b8717061a544398f83162a36d46508c9d02f6044454085d70bde0f944108f05010a2a0c40d8b47178a0dcc79082a7012e3d0c4d68763011a3e4c41281d504862b4a04bc5710b86011c55688510a520e8202fcf830b32017a046cf830b32023201bc0371f0616644ae809681432e241be85870141025e26984a1012d02a60df8168800f2e245c380070151031e5c380c31376238c054815714da1aea006cb8f1712059400640bf93b6198c5a4808d902e3eac3b885050119006e4148bc5016622ac037400d801a2e0c34a801b00ad022659080c680af2e2c5c280ab03d22d42006cb8d170e2e240448f83001e2e3c006863d1e3234740818d3317060c9c6fd80d311aa2b6c49188d9043230cc6f289d11836006c7128b45091a2e2c0708899073a28ec7ca84090832102478c8ecb179e20a45a38373008a0bfc05f40459e86276c02289ad1e422f141ed8f0500ae301a044cb8d17122e1c0818d1d1a662e0c1938dfb01a6235456d892311b208646198de513a2306c00d8e25168a123407480e111320e7451d8b890c7a2e2c5c785851f2a2e0c7658bcf10520224179842b1712057460f85a107d102267a180890e363ad46038f0502d2198c05988ab13b60ecc02240e981c22e3c5c48585080d00962c28131071a0092070cb830d2a006c06ac2eb1709006e00d8b8c81a72b6c06a409781a63eac0708338811b0384069833880df26d44ed805e804f025c47e81c9004d015e03788fd012e0232022cc0d0ee2015c19c80450375017e5a48ab500ab0154269805e80172cfc005405b91fa016a02acfaf00a903867db822e80af3edc02b40d39f6e0842050c0a11711032e1b58b8c805700ac5c340698b8601a2063ca050cf500c6471803080d70e3403540c58d0e05141db40ab970a21cc05540a981522e1a05fc2d308d20c0a055c77f03f9026e5c188730c2e280c04d40a991c60422050c47501562f4204dcb830cae048a012c243004902660ab8a6c812f1e0c4808aa4811b0724156408b971205742c28c1e8077110401d4031888200c2043c2d30b061322040c35915b101d62c3809880e72874577406f8d422ffa034c0cb039d011e0a589aa806f3e245644005800a2e12004c2ab1905001601b8911000a2e2c5c485870012023447e8b8d0e9e2c941b6898b15020af4023818302ae06c460f87d50bf603a41e3806f04ee115c46340479712161c5938005171602345c48365006e24445c680690b6e16ac00488fd0e9e0db45408b2513160af4023815105260f1c0398037171a0024046874f06da2a044888529139617bc13b407399d209f4353896d0652041447f89ea80df2e34162806f05dd011e5c58b8d05260d942c3811d183e1f542fd83290596011c5c68b8b03162b344e587ef078e01bc5d840478362011c0748221020a2b641748bb11362231c67489ff0d4e25b44f5406f879a2b62034c08d00121d3c1b6800517162e241b28b25006e2e3417b890f121a161c4af8075190203ac5268087011a00145c48b8b06ca257c6408ad5006e2e3417b807501d6062c004874f06da29ec0398b251222161c0a881a319ea0d6c1e3828500de022c24e82f90652082403483150102) (ReplayFast.packedGroup 6 0xe343bd80548067013422b8047170e000c116805900962e2c35680f1143a115c4bb804f170a00ac03f8b870a3a0124019840f1a361dec4908cf3070e037421f80ec80ab2e2c3568457005601fc4908a1510060e1c13483af02be0a72027c00309ea104a026cb8700962e2c1e4404b8016000c025826305f62e1a025c13906ca2e1a023c3970531011612180868083034407f402180422e1a01fc135027900e6230813c804300ac01c8007004220845c2803f1711008623981370c322e1455e816d0072001c6e380210f0e0db4523856b035900860a18619170a2af40b68021116600e40208b8f171a0b1401b80071b8a371c3dd81bd134a220c2cb8aa5112e1edc555891101922b5417b8ad9062e25642d28b03033210e4486891106da1d1450a882b055a070c1b380a3052221145cd85ab12bd010601c80070b2e1864020807f0822037a020c58303be20841648039000e37146e381bd134a165c30c8b8d0a420bdc1e3804112220c5c1858b030332067c02280b70796090c4af84c90b560da2020c04103be371c4418b851b8a1eec01c8b8d0a422084164800704c611dc50e8a23142e020c0cc8aa50ef61e1c3c4844b04d601740b5836c808b071c26f4041807200dc0038263052e1ac43568851089500fe13185970c320084447848514ea0abc2b58232807715a41be83bc8073002c2e0818904c6229409c825c802b00541294005800a106c06b4037805a0a4c5c6403181f600b65c38007171a1474016402b800a002a014c04f01e609da013c4571716044c3568041172500967a18757103e108c407806e800b00145c3401d8ad20ee2005c0070016000c18c400b9712161c0038b87164e1fbc005856908260df424a8b8d05ea14741e389cb18ba25645d1897f17da012415d80770159002e5c38b89000e2e145c1869500162eac58c8b8313fa1a5452d800d093a08aa005cb8313fa1a5452d800d000e2eac58c88a0800f2e145c38007171a002c5a8877b12221edc5c484750b0e3172005c007170e2e345c48b8b00d60d3400583ef0881002e5c48587171a001c5c3804b13520f1c67a8007170e2e140058b8d171632045c489a9078e01ac025809308ea0fbc5e083f115b2020408381150075002e5c48007171601ac5c68b8701322e1c3f78b890b0e00340058b37171a001c5c389a9078e03f2005cb89170e001c2c387ef13522e145c6804b078e002c5c5801996a200fc233400b8fde023c5c68b890126161c1f780af01420204018400797122e1c01c8e25171a007400c80071bca34746fd8d3317060c9c1af821911aa02d446c8adb100230cc572839d001a009c75a88c9183616e401b8b851d96206c0148da30c7a20a438d8f05178a22ac1fd8f4313b60ecc6da8467143a1a542cc8f8300be002c7c9866302ba0094603824d0de2344c40c802a80732e3400e8019000e379468e8dfb1a662e0c193835f1712086446a80b511b22b6c4008c3315ca0e7400680271d6a232460d85b9006e3b2c40d80290c7a20a438d8f05178a22ac1fd8f4313b60ecc2cc8b45180e198c0384029803200a201bc00d003a006433c8b8d17061a544368977170a0bac5a8877b112e24343228471007221f406780790b86011a012c825004900660038b890432347446a8de5016a23646fd8d3317060c9c56d880118662b941ce8e2715da28ec00e8b8d0c7a1a54006859906be2d1424680191e861c6c0318f051d6a2a0c05488ab0166276c1d98c070cc601c40038b890432347446a8de5016a23646fd8d3317060c9c56d88011866389c576835f168a12345c6863d003a006438d8f0515061a540318eb5015222ac572839d147602cc7a189db076600342cc8c07170e28cc609891108b23c142b4837d0fde32a44a183c70086054c7c98f83017d00665c38b8b171a170c5c28019005900765c6863d1712001c68e88d51bca02d446c8ae5043237ec6998b83064e2b6c4008c33073a2e1c0068f190b0e102401b835f183628ec00e8e25168a123420c804d00aa0fc45c28ceb16a21dec75a8c0712221edc13881bf07b6272c5a382a7020e0ecc2f7804509563e4a02acb83003a1a5406a404d806e00a65c38b850ef6015200ec0071712086468e88d51bca02d446c8dfb1a662e0c1938adb100230cc572839d006e0d7c60d8a3b170e161c5938b8d0c7a15a400680290fde06ac1e381e71e863b2c479804d170a33ac5a884671d6a244467a881b009201847c9801c809b2e3401b802903ce2e1c5c48587164e1fbc1e3837d0ad22e0c34a800d170a2d443bd846714422444487890d19ea272c62e8471009a041c0718477051202544d984331286175c4f5837519c900de2048f19171a18f40038b891a3a23546f280b511b22b9410c8dfb1a662e0c1938adb100230cc1ce800d0b32389c5768a3b06be2d14246841900ae3d0c7658bcf10522d1c4ed83b3170a016c0038b851712086468e88d51bca02d446c8dfb1a662e0c1938adb100230cc7138aed171a0d7c5a2848d0c7a015c7658bcf10522d1c572839d1476102478c84191e86276c1d98b870fde1a542988c0707b63c844d68b871712161c593800d17063e0c01b8763111602344b58a2901b601a202dc071135a3c845e283db1e0a016c60340719f06002a034c3e91f25015e5c38b8b0fde2e242c38bd505e6170c4e58b850031)) (q (ReplayFast.packedGroup 6 0x2e342b48b8b170e001c03f804b0052115c007809f000a244447e8019001a003c5c5800704c62e1c5c680010022095c00289110ad201fc02685ab0b6e089417b804b013e034401483d7022a09cc13e801500ca000c2948ce9170900360078b8b000e098c5c680010022095c002856900fe01342d585b7044a012c04f856900fe01345c382f701a2005403288fd1222115c00b804b055e115c0148263001a01fc2b4801b04ee286401a899100910066194810d006500465c382f70096027c06882af08ae00a4131800d005615a435880b71a0616a4086811507860f1c47f8011131a2644520401187ae27aa007c56906fa00e45c440059716001c02582af0002003447f80050d8d003601b8b8b001216fc5c485870722003a001c47700060682004cb8d170e28bc00487ef001a010c1e381eb19ea2b12006c009000e014413b4009970e2e242c38b2680072e341ac8c6480032e1c5c280010ef600245c38b8500021dec02a8b87170a00045c48b8d0a4205742c28569000e01fc5a884570082000c5c38622801301545c740038b3a042a000c007171600ac131807f0ad200740118b8f06fa2e1c22b8011190600b401d8001049216a45c68043005d00067138031005637946d182b1016a2a240018eb508fa2e2c1be8569000e01fc6418457005a006469988cb11b22ff4464802904c600ec01a834f15f63e0c0118f95171e00742d585b71e86008478280f9024a00347658b170002206c1f38a9680072e341be8023171e15a40038b8b000602dc05d803c80073b2c018837d005615a40038b8b04c600fc01888fd170e0df40118f95171e2e2c00e85ab0b6e368c158802b1bca02d42b4800700fe098c06e80290042389c5c28f051e3210242c18db5000621447c18bdf139a34cc1548afb11b2045c6078bfd07ce00940bb8008807f23f4003807f170a2a943bb877f12e601cc426826e8047368c15880310056379405a8569000e01fc5c5826301ba3d0c01480211c4e2e147828599170e36d45c68ecb139a23643718bfd007e011c03d8eb508ae18f417b8b171f06000440d83e7181e34cc05880530046172c0c180d10059011e01f8e271b460ac4018802b1bca02d45c58021170a36d44e688d917fa1b8c7658b87000e3d0c7828f190812015463f83a71a66303c1f3881f168e276c1d98046807f3e4c1be8007171600445c68569000e01fc5c4803f104a12441d5401d800e2e2c025802906fa013c00e809f014a050424d8011092d0156003807f0ad20dec5558529154a24444e58b890b0e00ac2ce856900fe037413681930412168413b8457050a019c1db82bd02f1014622b807f0ad2005a020cb8f05760b1c062400396a2000a011c56906fa0f7a00bc02301cd005605b87a88023004400b80408027004c00a402984c600ac1e9401b805600a2000c0010035000e0018b8a801b0144006405384ca2e2a00ec0010039013e00082b4809b00ac4e1404b8056035a024c6cf066900362cc800c804b000401240478002017a022c001071500fe0008246807b000420f403980020a6a013c0010565003e00081308007001c28a40018006001c0008b850056000c003807f0ad20abc3a280d717162d44487890d071224742388b928003115c0018b8500022c4c4b5802b0ad2001c1fb8a410c7e0db415e800f0002000c5898b851482001c1fb82bd005625ac03f856904c603040138911171a00ce46383a4801f2e2c5a8877b08ce2e245c68911121e1edc463832d149a2e3c01c800f0c0217f426c82c716c606d2013c8ff000e13b2007c02b0006001c1e94001806600ac00180070ad20df403f8001001e00b41de8b8516a2243c48684710032009c01c803b81ca10c201cc003170a2d44487890d08e2001c356825e803301fc2b48018806700ac00180070ad20df403f8001001e00b41de8b8b0033098c06080b10751003e0018457000d00065c6837d000600ac003803901ae0abc0008af708ae04f436740018006001c22b8003000e00ac2b4837d0072098c03f80c1006600b41de899f04ee00d40008043170d000601580390ad2000c003826300fe0df41de899f0182043c09e80d7005a09dc000802b0006001c01c826300fe03042b4837d077a267c6f28d33026602d400c8e271b46232c08b8037027a0af406b82af170a069c76583c7021e23645fe82ed15f63d0c0108f051f0614c475a8b17150600ec78c8b4708460dcc4ed84cb170e36d417b8c0f07ce206c5e281490ec600f405b85a9013a003c540808d1f261484022403d84c6338a000c46101da16a4029809d000206c2019c02b0d621a54019403b970a001c5198c13121a1b5c36886d5120a0b6200cc02b0006001c2b4837d00fe00b401c826301820ef44cf8277027200d41e380f9007a2e1400c40399716000c5358b8b0d5a00e41be802b0006001c03f85691222243c4868471170e115c641825f005a267c13b8b85171628844e54039971600ac001800700fe15a40728b8504da097c5a88577183900ce03f8038805b00fc1de4003971200cc0168003089215a45c68309005a0e441c98c3f017a056a019cb8d0016000c02680330826124c5c380d9009e01fc28e803b06fa161c04882091276084c20889ca807708b402c8049081e115c01d806d036d00ce5c2804d170e14740258b8b12ee0cf450e803304fa) (ReplayFast.packedGroup 1 0x3970a2aea000c001001201145c4400180162e340008b87171606242e0856905ee004c1be80268003))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 15, ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x40018240800400000404000800000000004001000a020004024100000000000, 0x40018240800400000404000800000000008001000a020004024100000000000, 0x282000000000000000000000000000000000000000000000100000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40018240800400000404000800000000004001000a020004024100000000000, 0x40018240800400000404000800000000008001000a020004024100000000000, 0x282000000000000000000000000000000000000000000000100000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hg 15
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode0 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40018240800400000404000800000000004001000a020004024100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40018240800400000404000800000000004001000a020004024100000000000 (by simp)
  refine peel_all [44, 50, 53, 62, 77, 85, 87, 100, 114, 159, 174, 182, 206, 219, 226, 229, 235, 236, 250] 0x40018240800400000404000800000000004001000a020004024100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 31 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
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
    exact (j7.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40018240800400000404000800000000008001000a020004024100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40018240800400000404000800000000008001000a020004024100000000000 (by simp)
  refine peel_all [44, 50, 53, 62, 77, 85, 87, 100, 115, 159, 174, 182, 206, 219, 226, 229, 235, 236, 250] 0x40018240800400000404000800000000008001000a020004024100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 31 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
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
    exact (j7.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveNode2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x282000000000000000000000000000000000000000000000100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x282000000000000000000000000000000000000000000000100000000000 (by simp)
  refine peel_all [44, 229, 235, 237] 0x282000000000000000000000000000000000000000000000100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 118 ≠ false
    have hv : Q7.OrbitH7.ext p d 118 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

private theorem collectiveNode3 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveNode1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode0 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 (by simp only [e0, iff_true, iff_false])

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveNode2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveNode3 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
