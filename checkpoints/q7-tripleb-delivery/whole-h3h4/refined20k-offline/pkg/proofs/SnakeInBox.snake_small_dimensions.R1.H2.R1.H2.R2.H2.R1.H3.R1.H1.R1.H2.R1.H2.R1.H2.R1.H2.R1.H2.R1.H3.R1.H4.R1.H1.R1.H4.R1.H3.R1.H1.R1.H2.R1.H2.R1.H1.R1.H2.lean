import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1822f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2744d81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x14624c41803) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5702e)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b45282d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023045c8a1)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b897)) (.fork (leaf 0x10f18d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x63e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x114195) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21d439835) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b81f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19626c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394718a5)) (.fork (leaf 0x1762744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e434859) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11718f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a895) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xce19431823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da334658c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239454869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c2b837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2f4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x122894))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15e27c4788b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca19431825) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023c470881)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x16228448889) (leaf 0x133836))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1422744681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0x15224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1b432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1101df)) (.fork (leaf 0x1722644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3646b897)) (.fork (leaf 0x15e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ea1d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc558a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xda19426845)) (.fork (leaf 0x17a2d44a835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b9)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1161bd)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19e2bc4780f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de344678c7)) (.fork (leaf 0xf21dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1181ef)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422744d81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x20220438841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x85)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437869) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1161a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1101d9)) (.fork (leaf 0x13625449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1021842e859) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x6704e)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c631461883)) (.fork (leaf 0xfa1b435865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x11318d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xda19416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0x1c61ac33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822fc5789f)) (.fork (leaf 0xde1b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3945686d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15222414809)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467851)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc70881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722d44a835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619431843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1101e9)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b635c69893)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x110a1f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63897)) (.fork (leaf 0x19e2bc4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x112a23)) (.fork (leaf 0x1622b45588d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13a2540e815)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea39452865)) (.fork (leaf 0x10d19b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466851)) (.fork (leaf 0x2022043e841) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20238460881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x105145) (leaf 0x1e634c59873)) (.fork (leaf 0x1111a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23a472869)) (.fork (leaf 0x17a2744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0x15226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1722844c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1da2c45682d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14e29451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0x131832))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xde19c17827)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1131ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc3783f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1181c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bd)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10e195) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da374688cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e636c698c3)) (.fork (leaf 0x19623c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4578a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239471865)) (.fork (leaf 0x1762744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43a859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1171b9)) (.fork (leaf 0x1ca1d434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x117197) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44680d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14622c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d236464889)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1181d9)) (.fork (leaf 0x1a625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1021842f85d) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744a88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x5b036)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be33c6584f)) (.fork (leaf 0xee1cc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2c45688d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be3646b857)) (.fork (leaf 0x11218d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b899)) (.fork (leaf 0xd619c31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x115195) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3946686d)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1962ac45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c457891) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xde1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234467891)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc78881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da374668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10ea1b)) (.fork (leaf 0x15a2944682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a899)) (.fork (leaf 0xea1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea39462865)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f841) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c460881)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x10f1a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619c32863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622a453889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19224444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x116a2b)) (.fork (leaf 0x1b22644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622b44682d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1da1b435865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3646b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c457831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f470881)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a859)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x16a2944a835) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bb)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619431843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1171bd)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4d81f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e635c69853)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc56831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354648c5)) (.fork (leaf 0x10616d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x111197) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x12622c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d234464889)) (.fork (leaf 0x1021c436869) (leaf 0x12581a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1141d9)) (.fork (leaf 0x16625c49883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc59837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61dc39863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1101a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422744a81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xda19422825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1422644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844f821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0x11518d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0xea1cc32835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3646a895)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457891) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5589b)) (.fork (leaf 0xee1a433827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234467851)) (.fork (leaf 0x104a07) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x20230440841)) (.fork (leaf 0x17a2d452895) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619431823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3346588d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1131e9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2b44682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1181f7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x118a2f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x114a27)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2444680d) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11219b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233448851)) (.fork (leaf 0x2022043c841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1131a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc53837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xce19431843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61cc29833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2ec5683d)) (.fork (leaf 0xf21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239464869)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e635469853)) (.fork (leaf 0x19226444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2b45288d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15629451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca19431845) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d432835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1ac2582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2344580d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e460881)) (.fork (leaf 0x17e2c45788f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235464859)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bf)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10f195) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439865) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c69893)) (.fork (leaf 0x15626c45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219c31847) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43a839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1aa33462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11018f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2cc4a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2f45d89b)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1422741081d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x18622c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x5602c)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d85b)) (.fork (leaf 0x16626c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcae4a98c1b12a10ca64968c47125507167f781c51fe10c9e3ee87db03390c8e4398c3d10f10c864ac8a9d125d0c765968b96863720ac18943198fb21f5c0ce43179706204c61d880a862b1e1461887868627255c4ac8b9686232dfc3ae8c310eb50c3e4738948861b2e144a58c4712910c2e46e8b0f14f10b7616e8b86860711d45f68476860326740ce42fd8fa62e2a17dc6ef17110be65c281a105ce23944a842f78c322e1a17acb8102a2139c0e742d986520b62179c4e709d21e12178cb7f0b6a1e5c3b242ef97062cbc40442ed82a211ba175c7ad0f660b6a0e9c1d317010ba641882e792b625540d042e58b6a256c49842e3883e0b862a2851085b7277c16d42df86ee0de40c942dd859e26dc16dc9e303410b66191819285af03f407f819e85ab2f843f642d386ea0dcc0c942d1929e2e12167cb87136604e44db42cda02240820f8c1f11cd10b2e0f88e66859307c473242c783e2398a15fc1f11cc1072e0e58d7e854b072c6be42a3839635ea14fc1cb1af10a560e58d7682ab05546b8428982aa35ba13bc1551ad909ce0aa8d6a84df05546b441e783ce354a134c1e71aa1098e0f38d4e84bf079c6a6425383ce352a128c00b1a85089e1138cf6849f089c67a424d844e33ca125c22719e107ae0f58cd683e707cc663424983e633120fcc1f9197107660fc8cb6839b32a40e681d91935091e0e68c9684872df4382424196f2186a11fcb790b7d08ee5c0878f18361e3211cc36f032508c63c986e70ec508b636186c5172d088e0d9860d130e180a0f8ce5d0002397a0f7ca0107c60f520e7c1cf17010086077802101e9079e6a381b91a9105566b28d6702a7054c38181551705054e0a98b8083a335545e38d56839735cc0df8d74839334d46998bbf1a19002e67d800b044a089c69781c919ce33dc683800b044e07ac69781c91a62346468d8d0d1a0633d41168ce48393348466e8bbb19bd002e1188239044e33e41128ceb0446336c0f98ccd03e2072c0e881e703de0724005901f203a3172005c00b18d507260e48c7883df07bc64141e783ce32420e8c1d11941072e0e58cb083e307c465f423999f6342a118c227044a07ac68e8d1f1a1a33ec6838cf719d208b666b8ccf176a33420e6c1cd190a06c464341cd839a3222113cced037a33ba112c1eb044633620f5c225044e07ac0ec81cd195632b46528c991936325464480a5190d089e0fc8cba844b07cc6644223844607e40f88cbc844707cc66541f99966000c65a41f3998206cc66141f1839607ac65741cb83a2072c64f41d183ce074464741e783de079c64041ef83de07c480e901b18b507c60058c6883df072463b41eb8396076464e41cb83a2072c64641d183ce074463f41e783ce07ac80d901918b107ae0058c6683cf072463a41d98396073464541cb83a2072c63e41d183a2076480c901718ad07660058c6483a3072463941cd839631ec0e681d1202a404c62941d1801631820e6c1c918dd072e0e581cd202e405462a41cd8016318a0e5cc7103932dec636400b96ee317a004c0091822002a0e3c009181e002a0e2c009181a002a0e1c0091816002a0e0c00917fe002a003c00917ce002a002c005174e001a0dfc005174a001a0dec0051746001a001c0051742001a000c001173e000a0dcc001173a000a0d9c0011736000a0d8c0011732000a0d0cb7d16f22e4a0cfcb7b16ee2e420cecb7916fa2e3a0c9cb7716f62e320c8c00b16ea00220c7c00b16e600220c0c00b16de00220bcc00b16da00220b9c00b16d600220b7c00b16d200220b4c00b16ce00220b3c00b16ca00220b2c00b16c600220b1cb57001505865a0800a82bf2cfc005415d9676002a0adcb3900150566560800a82af2aec005414591fa001a0a0c8fb000d04f647c8006827323d4003413791e6001a09ac8f1000d04c64778006825f22fc005412b9172002a091c71b000d048638c8006823f1c5c003411d8e2a001a08dc713000d04663888006822f1c3c00341158e1a001a089c70b000d04463848006821f1b3c001410d8d9a000a084c651000d041e326800681e3192c00340e78c92001a071c645000d0386321800681bf18fc00340dd8bf2000a06cc5f70005031e2f98006818b17bc00340c18bda001a05dc5eb000d02de2f480068163179c00340af8bc6001a056c59f000502ae2cd80028153165c00140a78b2a000a052c5930005028e003859100090286003858f0009027e003858d00090276003858b0009026e00385890009023e0038587000902160018585000102060018583000101ee0018581000101d6001857f000101c6001857d000101be001857b000101b62af800880d715740044069880a0022033c4030011019618d800480c70c6400240618622001202fc30f00090166168800880af0b2c004405582ce0012028c1650009013e0af800480970574002404982b60012023c1230001011608f8000807f0474000403d8156001201cc0a7000900de0518004806702840024031813e0012017c09d000900b604d8004805701bc002402980da0012013c0690009009603280048047018c002402180c2001200fc05f000900760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x4960dc818302960492226cf1f1e420ff4226454f970e2c3c23e45478366181c3014419970e279c20c453d86e20fcc1b44077836601f403b453b8a86110a1fcc3f913fe0f5229cc1b3012201da207c1b3081d0d8e0dc83628a6f06cc04a80768a6306cc02e452f83660d02118c23116fd0e9e5c58b1114aa2be2171c2e317150e8e1d28bed074d088e33787c7044506ae1d48bb9074506a65bf81a9178606aa28cc51917150d561aa80f686570cac5c2452d8f122e02295c78f170114462888b8a8a5320445c14527901a2e0a291c80f1705147e4058b828a37001c46145178f162e0228ac78d1701144e3b28b7e8a1b000446541c383862b0a285ca7b1711142600288fe8a0b25245c241c7838e15a2281c1bd0ca514064dc8b8689ff26d45c3424382a6090a27ec09916fa18da27dc09916fa18e227cc9b7170d13ce00185f48383070452944f192a62e12277c951170913b64a68b8489d706e4092440983821022270c1bf0e39137e0d9807683ab07545c044db838614020d7c1af16fd13660d48b7e80e7000c03941a5834a2dfa26bc1ab16fd06b60d68b7e89ab06e436d425984b22e0a12dc25b1705095e12b8b8284bb09745c144d394fa2e22266ca7f1711132e3b08b7e89931d6c5bf44c78ec62dfa262c75d16fd13065408b88897f071c5ac44bd95f62e2a25dcaff171500260048b60896f2bdc5c544b594ee2e22259cb01171512c657e8b8a891b2be45c544878366180a131c0090ae10936243848d1729010e02185bd16fd07e613181f91a7a34d40828d3283f312c41268cfb03f2344c67e824b083a10ac12481d90876091c6498bad192912c61268d0d1a2233ec0fc44ad840212ae1598282894f21c461a8874834f069c5bf44a3865a0cd40c944a1857a014c077449f9b6e1e6c6dc430b86162e2224ec1b1120a17542d2449b8206033a24cc9e913e22e5a21dc43b194d10be2178fe4892f10bc7f1424d849a34aa215c42b19a5107620e8ce0890b05dc0be823889072e0c04b82bd04a912065c388dd145626ca23fc787170111f65c383e308f723744dd435d9d9e0d74768446b9c0e207c70444679e3e2794790445b9c0e20947044459926a24cc550804316fd115e5c088ad0b961e3a22ac7a903fa0684002819e88a7390c10f8e4088a3385470b8e071c1237ec5f18df2889f3b3c4ae8ed0889b27ac5cb444b81320254224c8091705111e456886e888b220c4384443860e11e2220c15108ed10fe30a8a2b082f0b9c20b81a083af075c5c0443d829e05345c188a717010da61ea8bee868712e45f842fb93c227745cb42e192fa2604162c2e11715094606a8bab01a108965c1863505dd08862d6892c843f0b144588b8083d7088410f819283cf0d0c5c541d196fe04ec14c81a6839706c42d2413b82760bec5bf40f9930e260c0ce40f381e62ee407c41559d9e0da4768400b83a210f40e5815503e6358c0f3800b19f607ac681825103923452005c2510392089468c8d2d0016351221ec17f1b1907466d08d9f087a363c0e88d90887b07cc6af8289054a09a60bf8d8a83e709a421e824d1a5a07cc1128d1a887b35041268d291a4234fc69a8bc11a6509360f98d1719f607e60e68cfe83e707340f58d04839b093421e843f03e607e421d81cc887f10ac66a443d883a338a21dcca300b6329221cce4f000e394221bce89000a3a2a21ac43506663a6221acb85120e3a62219cf5508023d4a218cb891f6e2a8c7da442f9fc20fb47ef424fa002071c8014227a0120024805422583d63424113841d044a339a0f5c24f085e10ac0f5442f883a3392215cccf010633420bfcd8102fe36043948d8282ff2dfc0bf8d82884f39f41848e7a84ab09545c141d39702078402681d284f7381c13d8e08883b337404c8cde88373b2476e8edf1d9e3b447618bf71d71106646d89ba882f235c49a4415944e28945cb4413903620641734411970e18544fa840a881f26343058602881b3e642458f9a818f2e043c48113018e0682205cb87080a31344dc4407880620cc189440593622e1a089cb810786044c3c44403906a20dc17343ff970222cc38083c287fb3c7c79089f3170d0dae5c58af7189a2bfa11cc36b04710fb61f68b8887eb0e7c02f83a482331d7c5bf41119702044408c878687db2c4c2958b8a87cf1adc0d043e5840608140c9429d911e0a745bf43db829e095202ec20500ed016e02e805b17010f66216842b03250f5e26184cf17290f4e4b6897703410f465c388dd1432261458783cf93662e1a1e4ca791711099e133819e878f27bc4fa81a087871e145c043bf89722fd21d7c479179a11ca1d5ca2f14762e5a02ec05d0bb22e121cec2ff076a0e821cdc7b70f662e5a180c99f06010e66484819c871b222c1c6439791521f4c43a4393911621c21c6c7210cb222b4191438b90562e5a1c4c2e712610e166de8dd28707381c1358e0886ff28f450943798c52203a1bbc2bd01f50dce390887886cb26ec5c3431d964e0c721b1c6e30db50d7e7e481c31f950d6e0d0835991ae26ea1abcb27165a0c4a1aacbb701e50d4e57d8c3d16010d467798f06869f3d7c0e08f60868b3fac1a2434d91ba2e221a5c41f0a210d264098b82868f0b9c49941c5838a3fd21a2c1c51fe50d0e28d8bdd0a210d0632a8602867f2dfc3c986dd0ec90cee3ca8799172d) (ReplayFast.packedGroup 6 0x1b7660b893286b327bc1ac42f785ee185c06646db89aa067236cc1a105b623944ed46d7903a2e5a36acf171e5901e603c84de8da73cb479f40c7813a023c05b80c68da32e1417381a111ca13c2367c8d912611b3626280c1098d1b2655082e48d8f24ec49e80c68d8b30a408c46c38b423dcc3588f810d6f3e447d046b18b5e10cc0e2857304d20d1415246af9036068215cc2b917291aae6f28dfa8d5324bc61f89308d3f1834243469d9036148a34dc61513791a4e1e4811d09811a362d381ca8d172e0c37f88190a511a1e09181170a510d6e46e80c5925a031449a42dd970e0b7416d861506b51a165c388dd16460f3a341c5b9154224b2324c88b0c9119fe5c1855102a2120a334cb870c2a187232fcb871646120232dc88306e5195612c8bcb04b5194e0ce863f0395194610e821b0bd5193e5c185290a461bfc31482e68c9b1bac54884b48c97220c324c72110f5179e17388270bcd191e397817b10dd19164378c3310e9190e10982110bd519062d581ca853b0a7414588748c7f1cb4395819c8c7b05dc0c9463b919e2384286463997022abc3cc852c8a0b0ac414141358a0a13b409a80c68c6f1c9c392819c8c6316b40e5462b825a18960a684ea8a630dbc2984623970e1834591861d970e23742f0461b91a6143230cc18502e22dfc441872910f118460c983e50249183e3128546872706140b88b7f0e520e4a304c425083e2e24588848c8c07228443f83228c0322a45c145ff9716152428885fd843a086c0c945fb853201f406645f9834a2f440d345f783ba07840cf45f585620a3c0b682828a63025403e85308be72dfc14c85f1825a069a2f7c667090d17b65158b868bd70cdc19c81928bd3295452b819c8bcf0c4c41082e68bcb2954473850c8bc73cbc7898ef51dfd17865c38a19079d177e390888310ed1776396867110dd176e2a8814f08dd17667bd8f8a85933dbc7a582c88b933c9479b45c79df63c522b8cefb1e1d15be76a8eea8adb3aa475f44399d523b1221ac439086915ae7068e208ad3383471345678abe37da229cde11bed10de6f08dfc852b0a546e9417f82fe36ba213cd951b5d0afe0bf8da884ef36546d4424b849615c4793424b849615bc788424b849615b477e424b849615ac776424b8496114c76b424b849610dc760424b884e092c13b82bf1ce5109e2138eaa8497159412585691c7115962b185671c45158e2b085651c1d15862af85631bf1157e2af85611bc5157e14a855f1ba90a5613782951b7d09be0bf826f1b5505fe129817f1b2d11160c28171031211145bf45c58802291a22ac7a103ea11522e1c72d115a19ac4374341933218240d987cd0c620d022dfc8b70c7916f652586228b6f2adc2e245b1966a18ea2bccb55149110c65aa89f8885f2d5438342cd96a618720e6c1cd0af1091e0e68d25048e10c469d4253839a094c1668d2686bf0d7c217443b887610ba2bac35f0ae916be21d85748b533e5c7d345a59f2a3e9a2d1cf971f4916867ca8fa48b3f3dd47c3459d9eea3e122cdcf430839166678e8f328b2f3c6c79945959e3a3cc22c9cf1b1e6116467798f088b1f3b2c770458d9d9a3b822c5cecb1dc516267668ee28b0f0b1c75a41f19c5a07c22c2ce2f03e1160e7028e188b03380c70c457f9c0a386a2becddb1bd9002e0058dca8af7002c6e445799a4a094a0e6c579039a34022bcccfd1a25089e7fc8226854b3fdc11342899ff23ff2134cff71ff907ce0f98db2849307cc6d8400b83e6002c6da41f9849236620f9c57904d20a9414481f903e635822bcc2491b3915de1248d9a844f3fec11341c59fda0712217cfdd085d15d67ed842e892f3f6424b45739fae125a1afcfb306bd10ee7d8835e88673eb421d442b9f5610aa20ecf5108390b2e7a782ca869f3d341a784331eb10d3e1a78f648ae33c342b7cef90adb3ba42b5ced308a73af421bc4271d4d0b1e73c82c6854739dc151429f9cea0a7a21ace7104ed109e15f8435086e39bc2138e7e886f10dc7464435886a3a6a0f8ce3f03e109ce71e827284bf38ec12f44399c6e092a15fc569057e10e471a84531c8910e621c8e528ad3387c2b3ce0b0acb37d42b1cddf0ac337442afcdbb052b369c137c17f1b25094e69c824682ff10c40bf829504de356469b825282ff05fc6c244319a460b3667e8d0e83b332540ec424f99260762113c2cd044e093c8034227844e403a166c2cd0862093c8024431844e40321afc35f1f8e10c47de435f86be3f4221dc43b1f8a10c47dd443b86be3f3a215c42b1f8610c47dc442b86be3f3220ec41d08663d7220ec34f1ed10b2e16584331eb50b2e1a78f6685930b242198f5685930d3c7b142c7858e0b242138e86859310dc74a42c7886a3a8a151c2a3058e109c74242c7886e3a4a151c4351d410a7e14f82a3084e3a0a151c4371d210a7e21a8e9e84ef09dc14f84271d010a7e21b8e8e84ef10d474e41f183e209dc2298e4c84ef10e472d4273859609cc2298e4a84e710e472c425f8592097c2298e4884bf10e472b424b858e092c2298e46849710e472a424984920a8c0fc8d5d04ed09260bf8d88848f091c14f827304be356a123c17f1b0d0766125841d085609240ec8247087515767df84e91f81156e52b86e50f9613522accb8505ce0684499813105a1155e0d88193066d01760d9809100b9))) (q (ReplayFast.packedGroup 6 0x113c5c245c99d9e2fdc768436792ba0d9c5c242c98b920b2246dc721114e21da1ccc90b073113b62eb84ec91b321bc6118876919f148c617852686670ccc4838b84919b2e0c6f8846b119737ec708447589ce11d45f688a0904f3434413479b88361e6a3adc75b170d099e1328266919311bc0308476918f2e2437483c88a2b2e043c986ff0a2923165c186330fb20bba417c991132a067222dce071c12116c4178b9691872d440ce83270cde21ba460c1010206093416b44519c2e11446f88dfa88bb117422f839e917f10bc38c81a0917b12445ca47238e4612721edcb830aa20f6a45dcb7f051e13620fdc1f703f62e5245cc09309bd22de7968fa11e7e3e4416588b1901a3e02452c887153e12fa451c4e708dd22862738476913719c4337819c912b020c2f0462583061892432c67110c9223e09d84b491130c240d5486580ea01bc432486390c62e22439c0970749217e5bf84d110bd219e0348003033d2196441863710e1218e2858c2b0981218600183b5033d217e02081a690bb27bc0d04857809a067a427ca55109d21565c1825d176e0962429cb8103aa2ebc0eb423d825a0a6411e484f9212186a422c21f114e21145c14027804e007c0ea4847843e0af43e586448ebf2e240ce85e90ebd211604b8254908718fc43745dd914e177241fc8a70bbd20f60a1817709d520d641a802107ea067a41dcb85089e3b6209ec935018a04f40d048378bda1eb45148b86906b03f404680f4806f033401b80ce906736dc6dc81f503fa067a35ac097073d0f9e35a83e6809f069c02784d888e7054c23948318202040c5ca482d8252050c275482b80ca067a413c76104a5209633587270ba618c23c4c1bf034100fe01f846e8eab17a430d46f7970e1d5427f46b18cca2d44253455d8aba3e4c2d487bb0d610afe32c8878852b1e1c6d181d91a1a0afc5c083850ede0a52361c55d0dee1e2476f8ef11db21b0a0fcc7871b4a2e045bf8d910e7e07e46d68dc090431574358443b8aba10ea2cdc6f70b350b263c486f7059110ae2ae842a869f1bdc1a745778f0e15da21ac6f508690a7e37a829e8ac71e1c0ec85631c4d0a8e37a82a28b0f1bd42c342498f0e092240ec78703f105fe0ec878702fd07ce3c381f28acf1e1c0ec85668ac31e1c0ec8560902b07643c382be8acb1e1c0ec8564902707643c385631c4120463c381d9052909be3c381d904dd094e3c381d904a507263c381d90391157e3c381d90abe37f22bec00b0af916be2ae85ae86bf15741af45758aba15d2219c55d0865167e3c4859e8b3b1e242ce42cb8dee0b2a20ec6f71e8a1072407c7891ee120363c48f7290171974330819c8a9b28b425f42c18a9a138c1fb82c104c5202607f803b01a920160a784ea9007064c11c8801860a0e7a3ffc1a7004e06b23fec15104b91fee5c3819d0fce23441e747f5831606340c947f3870638523f7cb7f051e05ec0d340d381a62ea406844f989fe30fc27c47e7931626340ce47e589ce05340e747e196fe144c61581188eb728743ad47df9c0e09e470447cd97161f4c59784b68f971f4c5c146bd9a6a1af469947bf970615440a88256872f1f4c1cb88a9186621ba295cb81115a14aa3ddcfa31f123e323dbcf9900d23e6a3d9c1d90f0e09bc1c28295093e36923d8ca3514251ebe04183ce8f5b033c5d980d28f373aec5c28edd1dbe1e3e1ae878d9d863a94756477191521f440e6457b920224140ce400b8f0e15ec3c68da30f161dc4005478d8492002a3c5c73f1b1d1e267b584251ed91e1e6aa813b1aad1bd637a8b868f0b3ffc113477183f207ca017c02f005a03423b7c49f1b211dae183876989ca11ba3b2cb810dfe1e8428a406995222a3c0d0406780d2019c1d24763970a0b4408982e68c9b19345c447619a6a041469941419712236449a814109691d7e46983c88ebb0374053819c8d772cbc2a983a88d3b2e0c314869c8d731ae435d8b968eb7185c1e74755983a0d922ddc933126a16ec36081a68a5f18bc29746c195462e22188cb7f15421bb41884315862a2e0208ac11508fd022604480788d7f1b0435f8b968d9f0b9c36781a080ab11bc23b82ff00aa067a3a9cb810f261bfc11d46ef85ce1bba361ceef1e0a3c5c361475185ce068446c89348dbb1b7449a474d89d213b2381c95b0e050d861b0819e8dcf151428e423196fe1e4c3738231182e144a043c08700f11d263c981a08e8f233428641ed9b6e07b46dc442f9c0e20a47044379893e369413b424797060b9c2098378839b18bc22441c9839a07241234243885e090a127c0430b7203320ecc24f008607623a2cead1d851d0e6db87b11b711d067cc8a911f351cfe6db81e51b711cf678f83bb1e411cee7be8f8c8e7336dc3d48db88e6f37746f2473597022e0c37f8515023e0d22394cb8117061bfc294811f0a291c761f980f70e370fd416b47199c0e20b470443c79e3e0f1c79047178212039c27c47158a460454224471386ca03c41e74711860a11ba387c8d10a1913de27b8b808e1b085410b81928e17082c10681928e132e2446e8aa301891c1e5c284ed188a0b42382c5cd09d91c0e2da8aa90d511be66db87a11b711bde7a385ed1e911bd673588df1cd91bce16b80ce8de32cbc31a8225022a148a361c5990bc6166c79f859d05961b0a36bc8170dad1bbe0d0841711ae) (q (ReplayFast.packedGroup 6 0xa2c438482799f6209a3c2c9e50f0915764f289250aba26423f9c7f319f623c20ecc96d0fe633ec0ec47bb93ca1eea361c96d13ca1b0a14accfb0fe60a523d9c7f319f61eca410c9e5104115be4b6856e8ac733ec3f985628b2325b42c8435192da0d420bfccfb02fd159e67d87f30acd158667d87f30ac1205667d88148acb33ec3f98564902733ec3f98812902333ec3f9881084df33ec13741c999f607221c2c7f30709157e3f98cfb0abd15f63f9857c80171fcc0058ddb1bdd07164f281c4868b27941a24a3f92da3bba51dc7f31bb128e63f98dd6946325b47784a2d8b56127234cca290d09101e173870685d3101c174831287cf19641f386988d5f206435745f58e1a17d2511c3831be1288639a81bd00d1286e21e8844942f001c5ca4a159c263774229431d82560c72506c695125928265878b86940f15444514a058dca24a2500c7f319f620541c2878b102109c61388b948ad315a412f49ff82a60f0a4fecb8b1622245a4fdc8dd101927e65c58985123d1f2e2a185510f962e2a4f9ceb90b923aea4f2cfe70aa63fa240fce0108a109e61738b85065d09b640f826d170509d613c8275033d1fce6e682091b9d1f565c18df31bfe1fca104c7d504122e0a3fcca290ff127564588f908c7b05f431e49cf8ada272e2b58434938f0acc0bd828f0505271667d8d210ec209ba4e0c5490905094e67d8253104d26566f38dfb132926fe3d38ec693772e1c514861708091f1e20a89348d7b1f143e3819c84a7094c0e486bd1a4120365c38a1906c91fe62d589328b7f020c27f44fd82760f220aec0e10ff2057427e8b330b7e2cda1a7c08d069d1e261da89ef0f111e1e02180411265198e2ea86628d6b154435a46638cc6190237ac885094d11c612f8e111c490d3e1dd83a280a301440cf424b970e185c23841d9901a0d3c3c386f503b2092c79e425f901a097a21ac80d086909ce40682728b0b20342c241f1901a07c24dcc30706551bce02786f288e32e1c58a83ce87b7054c238421587b608545c147898f12067a3a6c4e50e9922ee01d81fd1175156e380855a80670ea4019839e936f150c2a984ba8a0b0a2c28249b597162c544be84bc8f373b243cd49b384260dd44d8c09300ed1e1677f8f190b3223d42d085af038a1e141a2857308663e847c888b1121a26be79685e3135b119c78547379c2a1144235873693572e2c3e98b4d165a12c24d4c2e7082e16d435449a581e226ac4d3813c8e6b124c24a819e8a2f2e042e785168e532e0c39a8c210e51267e5c188a70f9e067438083488f7336dc3dc8db893372e042eb88ad022525a676789691da126561c18e1093233ddc7be425b892a096a4c7c525038d26264d689ab09690d863de88a7107e309c32d41559d9e3b440aa83609303144c263cc17098d25ee43f888d172d25de2e787970a59219e00281a084b7124c433404984b6012412a404b8ed2139402584788e3f01c403d871f0dc61c044b249758132149a451c151114509965c18265029221524b9c32710dd0f4e76783d31da123be07e88ee85632e04158818505e925c604b83f3073d203671982a11c6107ce40681f312de36b20f9c1f31b8925be6db8db91b4a2f646d1496d9dce0dc477249678cc219024b2c5e90db5258e145817b0959080e10184231009257e5bf8043053206ba300c21f050608043004953914e1cbc43742ed8a8a0bb2266cb890a16310426649518cce19ac0ce41e383c6077c5ca494f8c16121a4a6c185050500861f98020929736442138b7f1b82370c39f8da304ed143646880f90a1925265bf813303ea06b2282c2010a09251e47589459e523cac2338f0b0ae1250e5bf87930dd2131a495c9851255250670382751c1124fe5c4892b961e12ca2c1c8a910dd15fe2c1857f1c0e38246ff8df317c637c2494cb8916220f22493ca19130a284a2cfc28d0b3b083c14144b39716123461d84b28b37166c2cf441d883a167a14fc41d0b39097e12f829e849309246e2480d83e6371a2cfc80d0b3d24964068f82858f0d3c7928f3c85470a8c37a82c71d6d203e1518eb28f4f0a8c758434f869e203a165cf41059513de5c383c70f4e1e8c22644f589ea2e1455984f68eab02043aa4923851a06142824847856e211a023cb8b0f920e9a01fc047095e00fa41ec12710790afe45682be8aab2cbc5c185550ff91f960c187e48de31bc45c145e5932e179245ec7c70c1a17ba315c16b0c5511062a28440909f267442747238b5a1c8a312cf991f36103445e46058846189227cc4f9170d14de3e086050c4e121a10bc21706de14da3b8c771170509060418240884f15dc2134921811603d248fcb150961246e59784b0923310842118192922f1f24246431988461094210841f03262e245c581b1161e0c6425e49158b6624ca489cb0f1715244646e8b231379243e2f484bc921b3cfc16549078bae0f0a47fcb81114e04d247dc70111f523f64be8b8a91f71b9426a45178f2e145a47cc2190dcd1a0e46e868291ef03d45d780f691eb166c2ce48f380860352478c26f10220e1439f8da291df01fc12848ed9e5223ae4078f3b069d23a65448f9a8cab19545c147498f2e1d22471c8a910f51f3e3e887cf0339042e69a810b1a651eee7bb8f7d1f2616a42d781c50f0a0d142b987bb08651b4e36982ca86cf3b3c1b38ed091bf) (ReplayFast.packedGroup 6 0x114c4e587df14612ce644282be845f0a6411780cc82db0a3c0b68b3896e3072413b4b079d8e2ba676e8a3a957b0db45b842c585be0b122eccb07157a38441c2800515d10d7e7bf8f8d1f4610cc1af82690bb20a925a1cb431dfd2bfe7638edd0b22164c57f4b7580820f7c0664b738a4220c25b8c5430a21297e0b68a5e95ff3b0c51d86271e2e2bfa2eccab908563e7c7bb85d896df171c4a341fb852e013c0fd84d896db035406780830cbd2dae337889b0c7e156a5b4c09301ed2d9e6ee8de5086e2c1a5b2c2e708b123be5bf87611b2234343f98ddd08a620746d6825304ee28e46f38437160e2a5c14c8ead1d5e3a944778a3096c73c647964b5d87e62d725b0c89b0f612d7e18483ae96bb025c47b4ad58872189c51f844f1d7615b24a7c10501a1204e6ee85611396288c40945019432203460f85008a3314cc290851884f719744a742719c0e382413d8270946336445bf89cb10261c64484cad51b6d1c7e7cc825b1f35195e6db87a11b71143648480850a19190648286570c81161604287d70e3d0a8e2c282a283e307c415145878b0a161a144c1f10b0d07160e2828884d3071413445919462164259eca311e0928ee5188f028493092451d41f383e628ea139ce2b04e528e66e18a38967728642008a2b07a929f659d8b8694932cf45c349c794922e1a3c9c79316fd270653e8b86925727045c1490b8432271a331c90b0cc522ee45d8b7e869b1344360834d0651248e4958b8a8eab01d43aa42018402248a44bc2a1112d1a6634c8b86904b2414412483d884620f23f2c7e51701158e2b18a1494f329e45c34995932a28522b5c03b01fe07840268072886b15ac21a47b194321ec25adc07d0a7105ae5bf816b0be51a7e319869e8a0b05b42824813902610d25acce1d152d097612a803104b92d5e1b68b1c968338442b446d39e321b4a2b1cb411329097e2b1825e95273cb45494b5581ce13e235bc5a10d6d2d4e1c284369697114c5558384963316a458c456b8ace0e0c2b545d18ba20f0a1a2c8b11efa3e447c68fa11f3a10cc1a24a1791aa285c22644d7835a2ea426b41f983f228e24a5c94b147128fe76d8a3e95ef19644548af6968b0b5c47b4b439d5a2c5a5a0cb2b1c212cfe17f81aa892f0bfc0cf434586be10ac0e2849705120d1411343fb87f60dd259ec8d713de203259dc61513ea13e259cc2b70505160e4a88582917b18bc45e4b3791ae25544994b35962a2e2a599c44f15512cae2358df296372c6c21a4b25835e04ec1e44b2187e621ca077c097057a03ba58ec3f307a924964928f90850f0a1c1414b1b957e15aa58ccfa1104120ee6c88b7f1702369439f8ad28b9328fc2e4883a962f3b0c3134b1385562c363858282960f28541c18e10959b0fcc5664b0583e2161c5544b019e3e3c841d8c3b107722e52552cb851d72113c55249e59716150c4f241f583ea067a57fcf2d1dfe2434789841d11da157257ece2904e52bee0d981ca95f33e6439a8f9a95ef1ef444288748f130eec3c448018a86064c169880095df370451c4ae98e7222fa570c70b14891eee290851c8593218416447859eee3c2c78b859911ea2e2477f85e31e2624347bb878511623e647cd87410f76125443088ec86eb0dd45664ad7811a0eec1d04ad588aa36e2313ced9147d151e313854695a709dc1c242138422084c0c948278392209c2978d20959f010c020892c83f73c7c7908a5307720ec40fd4acd81260e7a3b2ca290ec9095e5ed825686d30fcc1b44a93921a2a4a564c3851bcd2b0e1fa8266958322b44834abf870a114a55eca151c220e143ef883295773c7c790873d0f112ae624b8344939f273c2b749ff9d5e3b0a3c4c9f50f1109664ff8258956f114c4e54ab59e262ace76c8a3f1dfd29265878a48955b09d400288be955736dc6dc8833037a1e82554cf0b1bfe1cdc71482730f4e37ec708858d1d8e389476e825f14623ab42c88aa59d861b0a50acde71be223346fd8a1495472c3c5814a979c4a097a4c7c3851bce37ea415c3a9006620aa14dc29b131d15962b28434952b024c0774a938b4222c435bc6b71041297e145820f14bd1d9617387648b6716cc4974a81970a0b6c36881a105ce311446b850894ff2e04453875294fb2374587871294f73e645108f9a908b087c453884517062f6c04b82568f271e4c37484ca92ef25dc5c04a799e023c4c77a8944817302e405a804e8807023447b41cb92a206742e981ca85d3100c1744a77812e03ba53ac28d095929ce307819c94e30d747524a6f87c22e52536c56d0add04c609b813106c929ae4f184f8922f2e2c58a891684db381c1368e088e8f23843a34a698fae299e38084d494c72374202494f8fa2253a526cda3149a2e024a7c633129d297e15b8282949b20545264a5d8baa072a34cc6170d31296651488dd1259294e39e819f14a33c7c1da8f20949f08445224a4d870a1dbc3f943ab8756284a525c71305cd218678f8f210e7a21841e3452f8c1614ba524c8dd079d1e863d087a90341291e096820284eb381c13a8e08948b04b427549e586da079a3b2c6a90b66105a28ac7650a2a06b24c8c1bd0341045608f81148e2f28cc5cb42cf859e1c5c0d047fb94521fea46acf1f07623c82278cb8505a2306427846418ba619023adc8d50eb515ce2b9834492db239c19548f18542)))) (q (q (ReplayFast.packedGroup 6 0x7665c587d3114e2d4449185dd14ae2954461411197122ec45c18b8b0fa63e245878b7f11ba2e04603872d0e5e011c14c8ddd09ca3ae45c28fd309d23c2c0888e1d10d621a425984b10bd2154c0d981d91432240c30e88951426182c2008a4701b507667bb8f0b1dea13945c2844f1d722e041928ea51b2220740f9800b1bd215fc6f88dff1706368c6d687d3104e09dc51c87370b0e163c1a88b7f1bca37ec2ec82730f4e3b1c76e8a3b1e2e165c0d9872f05323cd447a84a51f52301c5bf8337067217ac385812d09d620b43ff846514a63e6454941119dea2e0c5c587d3161e2dfc46e8b81064a3a943968d91103a07cc0058ddd1bd215fc6f88dff0532113c7d48fd31b4636b4144858f06a2044479a8a1916a2240c30e8923112a0dfc2f48d21104e182c3b082771a1a0a544778809147228c44ca87370ada2b54139856f0f4e29e42b8841b14763c5c2cb85e3059610742ae82c71e3e29445248aab04ea0762088cb7f089e2e041928ea51b2220740f9800b1bd215fc144858f1dea37c46ff8fa91b4636b41c48b7f089e2e041928ea51b2220740f9800b1bd215fc144858f1dea2c3c46e872d1be237fc7d48b830fa6229c6d18dad0bae3ddc125827704a6209c68685e9145204444e082791742271c3478932871334840e482771eee092a16cc8bf000609d206dc33706720f342f5870b050620b406d871a84970d447c48df1170628e46f287371bf62bf42ec87a7152e3b1c3298ead1e3e3c8439e8ec313ea1c7c361415d80b62da2023c047171104de514824a808f2ec45c18b8b16fe23746f88d91103a07cc005846b0b022c542728b85089e2e044538eb91fa613a46d18dad0d3234341298277147237ac7bb8b19008e2dfc0bd828f0d322e2c3e988dd162a26ac2728b8510d621a4425872d064a12cc25885e90aa6183445e84870a6e197c27c809902ba0fcc1ce87ed0666129437986eb14c2010c1c44047864a0b6479a880d16a2240c31186691246011c2f48b6b0baa1a3408981370ec50b667bb8b8308d637c46c8881d03e6368c6d686991a1a094c13b8a391bd637fc70a8ef51f12002c2c084e5170a113c7d48eb91e162dfc75285870b1e0d4416c84e5170a2e045c188a7180e175c1798153176d0b66690876107e60a544ca82730f4e3b1c3cf8f1f1e421cf45288a7d1066159c2b48ead1d861b0c7cc846105b12c665c1846b1be237fc70a8b8b0fa62c547d48fd31c3a2bf415183251d4a2c6479a8b510c462ed4491479f9b2220740f98da31b5a094c13b8a391bd637fc70a800b0b02161c2c7835104e61e9c7638edd14763c5c2cb88f51f122e045bf8aff1e5a3ab448685691162159c7c88db71b721ce43cf4bb796fe05ec147833706721c2c1418a4501d217ac11c8076976b17742f44b198b1e2e0c2358df11bfe385457e8ef51f123c2c3d386531e3e1cf45288a7d10660e146f3871f1551194e7638edd14763c5c1a88f890b2623d457f8ead152e26547968385121a36dc6dc8739116207f47c88a7b1631172e5a3888710ed089e3148348838b071411340c79702229c06385cb07fe14b4060893311a225443294bb3910a19945be4bb185262e225d7c21f02252eb63d4847e96f32e0c45387bd16f12eae5c2895b0e0e2ea60578932853b0db414e429389ce301c1494ba7964629aa595c5691656097a439c5d512cd0a4e1498b7f067a14c42f5476397021d5431f8762853b0fcc4394293853a0a4a5bbc65f16ad2cee3c483a294d71854535429389d213945bf836d06662794587854311ba12bc321851d0a4a0a4c5c187d3161e0db45c088a7170a23745978b770e522d5459d4293852617b45ab429386ca1ebc1494b3b97322cec4e1836496ab2e0c31689e316aa148a5d0cb810bae24045d04ba58e2604f41b24b9393c6181c27c4b77836623145bb85ea822b045429443b185b60b9c5c9429386da150c32184a5095e138c26e8b7f07e60d3c5d1812d149e11b40d583b507620a4c3ff882d033d2e8e45c85ea974315ec31f83fe8e532e0c5c088a70fa6179431f872886ff19b41bf4b9f9e520b2a14ec4e7053917465c088ad0ba12e764078ec697373cac1654539840e10b41ec82df16b508761698801043a14e214ec29d16fe0cf429885ea96f32e0c37f881916f11a6e4f1869a97332e1417386d11727173c3834b73823e068236dc63f0db50a766038b7f053a138c26e88dd17262c3c44a836d0a86291c5b9851d0c852e4e60389e496e714945b94a4781a60f1235dcc2106910a76272829d17091ac634886b08cc705dc5224137826e068214ecc0712062e045c188a70cca286446e8b7f053a301c48186650f622d444f2429d86da27945878b510fa6271c49389c113f6191c14e80830c1610041a786bb14aa17a431f86628d77301c4f2836d16fe2c0c2f883370672190c45c8193025a20b452787ff08da067c1da86ba8be31b0426884c10792047409e44638d8224d219ec177148d0b667cc8f9b08c62b5c12d412196fe0b6419e85f082232e0437f811108fe048426648738a9221ca5c8c2a1051e2df2152c7bd0d5e1fb2134c26905492e3e21889f6971b1f2444286b096fb1ef4453887896f7182c1e74b79869230843454a2d84f6202c516819c9043233454b479f8b5207f44108a7b1f411e763ce879f172d2dde0a98a4e9463) (q (ReplayFast.packedGroup 6 0x76e2fb81da897f048c35d86868573223425f42a985520ae2496c615054903e607c8ba491df227417d47b58f6a1e544294345903a0d14577825311de36b2463c797099504f646e8b0f06ba04f42d685e9118d144e4bd85128233278408c468394521a0a48fc14d0fca015c0ea491b971223ee55086ed061523be6d2838d1a1923a651485b906510a565c58b0f0529232e0a682388dc72e2455086e314ae0c2a45dc2bd170522d65c587d3123522560a888a083d307a40cf44bf944e12fa248c49109162e5208cc9dd05b616d408c487197161f2448f44bf968e2c2c25f485f91161964191469b92f21a6a425c2bd05e9167e0c3859e8efb054c3be81ce904f2e0c15e8762901b084431547fd868a149e3c58aee8813227443b4103820610221cdcfa9086504661cd81188a3f147c2938c3917051e7e4748f988a8301fc06a42218a822e5207ccc4b130e03e41cc82208ec72e0c2a2815104a91ca65c185450ff91af644186bd10e10de66f288cb152d0d162138aef06f228e2165cf0b14f2178c47582cb0689167e0c18192830b061415b859e8e370af404b86fd87e620d22c5ceb9170a163c2c58ecf1da225a476389610f4e22fc379ce1104e51b0e5148a0c8cef07241298d2115ee3432334c7a7160d194e45e8d208bb33b1c2ec46338dfa1b7c4b2460781361bac15245d99e160e721c4c2530711010602083df019d01b67898eaf00d916c631a85228adf3874554451587ba0fa41ea44fb84a634340648b1c89eb1c2c4a6404789ce011a232cd0d1389118662489ba88373b742c843eb9026159c23589ca876323745c4439d970a3a942278ead1dba16445524389884e2bba1bdceb9170a37c45c18ea516650da636084d106bb2374496431b91ba24da179cb7f0532217a125cb851d72113c53641138e321f7c4844111914e0a845c88c2710ed011e089804702220dec2a18c0703cd07661ee83eb07a9044e023811117022e0c45384f5130a25f457a898d13162bb4572863f09ca301c5c281d911b221bc08982f316fe054c32189b304950bce2728b8505e614a422485d501c213ec33985b10ced092e33185ea83b32e0c0238b8102220cdc19c81eb09ca2e1460381d91711083679083b9142d04460238b8b022226141b88368822304442728b8482231394603811082272e042eb83ff0b0504465c483331f52083470e8eb9089e3a940238b8b131a2e044c5863f12fa3c2c4c28f3517061f4c7e98d91103a368c6d68df103e6002c5bf81130b9e175c2ea8d210fce17a412581c90e021b6c6ee82770dbe37a451c8111078e37fc2bf8a970e6e0a247568afd0b1e1e9c77a8afe82272e040238b8b12fa2e0c45389851f523ae4752898d131618fc7858f351fa613d46c8881d1b4636b46f881f300162dfc17981130a5a1c043f389671a1a094c25784a51dea09dc51c8deb1bfe15fc39b828915fa163c3d38299129221843298f76857f01f45d1420d9712011c5c58b8117060764106820b0bd507665bf828b11ba05ec4c6898b0c7e25f44c287d306e2229c1f983d5094a28ac15f85d505e6054c4d881d8857f1f9c2f481b90e02299c2f58ba305e604ec04980830b9e1ffc1d187890815092e4c687e70bd223ea11eca290b560ca2097c3c71e5104466ee8df1170628e435585d881b72e1475d835d162d011e0238b831762036c0888b8881b72e2c59787d301b612c2088c4e5008e2ec427a8b8102222e0c5c58b0f165e1f4c4d58b47097a0ccc5bf8b8317022e143e988a7053223745878b2f025e18cc38a823d1456092c041860716ea033417380430e0e24c42e78a5b1501092e5c28b831702229c319871509f22d541d8423d853223745878b850f5e2dd45d582db0a9e26f4066860716c907660bd833706722b842f5412f94aa2e0c3e98b81114e2cbc5c285e90c7e1ca42ea87070a5a0b9c3168523025e0c6a088cb83170a2e2c5878b2f022209ec52b8a550c7e28b2088c7d30979002651b8b31116a002206dcb0f1711031e1f983d480db3b0c559404797122ec45c18b8b0fa62c3c5bf88dd0222011c14c8b81114e301c7e98f0b03b205ec0368b510c3a248c44a84b114ae29542a9889b10f61a4452383f3066e0ce41e680db0e1622e2036cf7716fe301c1928ea51dea2c3c6ee84e5170a113c7d48b811706229c75c84e309ba13a46c8881d1b4636b46f88f3500da301c5c088a709ca2e1427485d705e6054c2528b81114e2e142eb852d13362dfc192817b05320ccc45d8949066e0ce43858a450bd608e40d98b1d011228ac0cf89c1018e219a036cd210ec2072413b8a391bca37ec2ec806d1dea37c45c1809f011e270438c83c7145234343cf406d894a2dfc192817b05323ea419b83390e162c4c19c833316fe2e0c6d18d91039209dc5c0881d1b5a28e46f88ddd1bca37ec2ec8ea511ba0a6403687611e6a2dfc14c844f170228ac5148b1d1a1a08e40968663105a1ffc0d6815314a608ec3cf87df08a901b63d7806d047204b42f9851504f21162036c3f305320f545d183e107ba04b411e806d1729076677a8bb117062e2c3e981111b2220740f9800b008e37746f4857f1be237fc2728b8516fe113c7d48b811d723f4c7858da31b5a38741928ea50512163c0ec8f351eee092c13b81c904a634846868a29057e1a444e342958bd212ca036c06d0489) (ReplayFast.packedGroup 6 0x1f1e3e38b8a8ff30414359442f885e252a35ecb510f92219435e47cd97162d444c987c7916a31443e6479b8bd22e2a3b8c7c90e672c4425e4731961e05b237ac6590de91bc6577849f12951b966d18b8116fe363c24f8ad28a23154c59785108d6b1f242ef464185d22a5a319cb8714322e245878aa113f6270409e43a5880228d41d242cb8b420b2a187ca35061d176679588ea8b772e042fb819f028e214a2b1c151057a09822a5c6ed1251032e06480cb09b1144e58885e91605143e0b88647170113ee3e4819d0bd21b9436d445190fa227443a44339206249a016c039005a0e92217c577170236946d687fc884337943ea8e010e6d0f9e0388632872b015442942e984a615dc6d68aef1bce157c2b1825e84870c142108a0684631544298833d10050776360830a837b0c1435a419986e20f7c2b441978866144a0b6cb8b16a22614246416b96fe1c84118411d85be143c30240c396a20ce41928333171223745098b7f170205c461e8b4d168e030c2128ad915ce139c25c86c1023a05ac04f8a3702da06640cb416d9702214c4658b1c82d72dfc0b5842516fe2e040b88b8909ce12e4360832f170a0c9419c833311ba05b41978b85064a0ccc5c488dd0dd62a4c25a8687150e2a2c44e824282db0b9c51b89310086065a0b5ca9317050476061842516fe2e040b88b511712139c25c86c115d63f4c5738ad9065e2e1422783251d4a3ae419b8339066623747bb8a131e6a3ea461e8b4d168e364440e81f300161cfc6d28dad15de37ac2bf8ddd152637945c18df11c0211446fd85870b160474686825310762d9c53e8273101e3ab4763879b0b2205b46c8881d03e62dfc5c0873f1b4a36b45778deb1bba37947008451001615fc5a88a1317123ddc0618ae715d63f4c5498b83023a3434129883b16ce09cc19c83371be229f41928ea5065e161c6fd858b084a05c427384b90d822e14227833311ba3ea404f81bd146e05aa0b6c1dd17063e241978fa9115205b43a086f1141907761f984031dea05ac2ec8a2b0a9e28dc49a89cd13c21c5444e8312832f133c5c084e702e21a6458e8239029a214c23a81dd03c2065c5b680371182152c02a424386261f1a0b6cb831152295452b8951084a2dfc5c0817109ce12e4360832f170a0cdc19c8325066623741738a371262010c2fd85eb0c561c2c19180a90e6217a439982430ee105ae79a8b81163a08e477a814d0bb2214c1ca81e100a904761978a2d1709030e5a8832f170a113c1928ea51d720ccc5c488dd14262dfc5c081711e6a3ea461e8b4d168e364440e81f300161cfc6d28dad15de37ac2bf811d131625f45768adb06e226347858fd302da20ec0e4825309f634846868b1d14520ba40618ddd1dea379470084510b0e163c0b58b8911ba28a4199832f170a0c9448a8659089e3a9475c833706722dfc0b881b90bd62e8c298870b170637c470e842f115237ec57e83231c221e9c0878a97099a3ab434383c715fd05ae0ce85ab0ff219041a6895510b207440b584cd0bd614c434383e705cd0ba65c488dd14520ccc1978b85064a24541b88b7f02e2185c14c85bb0c2e28a446e8b7f0b561fe41a682e90fda07440648b1c8b771f9c0dc86e50bd60c2c3f685310d820ba45c185bb08b21abc11581a9000a02242fb442f96fe10bc38c8aad0eca078401d86c1035105b65bf8a9316a20cbc75c8b85089e0c947528d91103a07cc0058b7f17021cfc6d28dad15de37ac2bf8de71c0211442c3858f023a2bb47e9897d066e0ce479a8fa9142a09cc5338b7f17021cfc6c8881d1b4a36b45778a15152e3874385816c94cf3bd45334a7d96fe2e0439f8d91103a36946d68aef16ce2a5c53e8e1c952714c4540c33d0bd5299e7bb8b85089e17645c4411d96a20cbc192833706720ccc7bb8b8914263cd47d48c3d023a3f4c25e8a8114262e2446e8a6717022dfc360817109ce12e421185310bd5299e53383c895032e0c5978a8114fa3872540ceb9170a113c7528d91103a07cc0058b7f17021cfc6d28dad15de37ac2bf8b831be237fc39b85870b1e3e2477a88dd15fa176454b8a151076094c6868a290d3224541e789c11bba1edc3478de5160a24cc4aa88be94fb2dfc5c0870b02d917667c48ea51d5a1e9c75c8f0b0bb22bfc7cc8f9b0e8212544304a6796fe2e0409d8171148f14c410185ea823b2d441928333171223745098a470d820f24260811d146e2d5a523cb7f170205c451840e381be038c27c4a3794562e92518c4e7083e12e2106c20d1e3d105e1e484c1023a105a516c4e711ba28a41928171084a12e4360823d0bd2182c1e745d99d72203c2ec4a2387e617ac04988f6942f0dc42b4491592b624522b0c5611655100e07e840289af135c5bf4a13961e2e22506cf0b1549261e6908761102920ce33386449047208c2f346239d4a092a289c5750ae609a2263cb7f06761c84289897b098d144e5bf87210676144a0f6cb87130e188a0f4cdb71b7220cc5bf849f170207b40f4481392b22abc1684569930a0fcc1ea43859a1a34843b0881284bf094c2bb8dad15de09dc1c28b671bba158412f8a230ad126c63fa8a74932b16d43f0496995420d724b0cb8b161e25824b3c9030f611926456864892c317a4246477d843e1df24a6c3270919252614c8b748c270d442c943e78c260f9a131c2c304c5))) (q (q (ReplayFast.packedGroup 6 0xd561218b0680571cbc25c4025804a00ac1aa4a3f883e14722b6c627147e27cc2b649998bfe1ee455647d9970622cc38082248a5f2e2c4cc87c683031f6429741698322063c0c081690f2a25ec28d4915945224521fcc3e307f11b3e55086ce95ab2b5426544cd899a2e245878a1296ab05c45164b338612281a2ddc171003a006400a84e70b7525de2168a448ed724643b5451792ee30bc28b4b3196fe01d40378aa10b5a28f2018cb811706139c0184b2b87e603d2414c3f3080509ae414826b17052c6678f89eb1e412c5e5c5897d10e116c62eb88b3104513d659785b0856f0adc27a4b139702368c24f8b0c9583108457e4a058faa1cdc6ff895994ea37c2477cac11701233615e82b7119920365c186bb115623ba143c2ab050d1e8626e84e317291b9637284528b1b10942a9850706a510f60a9843d078511e6415847883cb28145c440618146027c3d081e5170100c65c0844105da01840184429885220322c4c5890b1a27cc763427784a609da411c63514821aca2f3c8850c2e2c8c303438b92b2255c411838b0bcd1d4619b8339042516ce17385b30ea124be4978458845308ac11485f8961b36b457744c189822e22466c8cd16b11b6e038807b010a1f6c36d46f7970e0d9451586f68cab122447b42598caa09623fcc7f901a12c2e04183d0856b13a42738b810e4214b2153c2a7056a2e52537c3d503b229ba582cb8b170e2c545828480960f0cf40c9490789d213944838b84960b18344b04ab7915a0dca545cdff1c29238e5438a8b172d22463728ab68f972e1475c844f162d1d8e34c8d0c83a7074c2dd47299b6e36e43d287ab172d159644e887a8a9b1ee447144bb9bba0e0c2b2405180a22e021a5c891168e15320ebc7d30975073e3e589b6832b0d2c5c54051829a075c0ca84ea80632e0c0a881cf0e521d8c0188050918323045bf44c5827604b426244d3970622a431a8714858b0b145c5419b9b1e066c6c844c1898230b42694aff8dda1d9a483c907170123062dc84c4891f2a8425a431196fe220c1884489918212242478830907306742bd887284db36e46db8e071c1209b441c8454925f31044974ae796be13ba495c6ed1479052e5c1814b12552b5661984c880a72e040c3805310952b4e5bf8787126a1b042fc4a838e260d944f681a08a77139420f853a8697150c1a540e18a520384224443f930a262c1b8898d0dda2c443e488830c6e2b4c1978b85163a06641f1833306720cdc55088dd05ca25a436e8a830b5a25543f389650372045c0c9843f040a0a945c14ad3931a26141b88a570bd20c9420b85ad12d228ac58e4ad18b5a25a20acc1590829276e5bf85b90621264631689e313b5238e3a1899103d10c3e3e988e285230c3c5c241c78522071a561cb830e02229c35786ba80a301440a3819e957b1b0427484b88f631ec45c549fd8bd227f21dfc6c1077d2a9e22c804e954b2e2c4c5896094fb2e2c4be89608f6317a458887b081e701340794a318d8228c22a5caa10a9507ae0f58b8a94d731044994a6785162c320f5c41f066e0ce40f588b4949b2e2c4c289608e0b2e144ad8704937328641ae470f861226e237bc4ff0dee020c06642578af61c3a12ac25704a9152e2a58b889493054c0a88448947b2dfc31b84c48b3b0a2c2ce4a37914e0dca516c4e7083e12e250dca3d0865284e5c5841f13c92836042807b027625945c449fb86022e2a110c53504411fce5c587e7122d1b9612986e48f671ecc3f98b7e90230e0c38c8b82882f15ec1978b84849309246db81f3103a36446c78bd71b7108fe021823e818b031420b456187be28da07cc0f9170d046608c8b7e827b04f45c4425f8ac2097a090cbf102410a161428b1285d3204417446419022190248fc91f1701181e0518606900728d4401482382d2208a409c8131709212e4258b808ad30dc42b444bf822e12fa324c6590c91259e4bc896690e71cb4439469f92fe1a7a4c9cb93170d233e5358b86916b2af45c54137826e2e1a41dcba7170d146628c8b8a900b27ec5c3421b8852086c40247b1971612ec627848c8e1b233c5c1435386a62e2a35dcb830d7614a215ccaa7057108161028b5a84f725fc13d46f187c60fe2363c6f1085d13b62768b848bff005c00981e88a1b007400c81e88a03107c22044ab87ea17da1d2c0430199098619c8337079a0e9419c833707ca09821d2cb8b0bfe14c41ec437f857a20ea130c4ab06660f341e583a517020cbc5c28b87029606e45a8898514320dfc04b82bd10762e24587850104c2154c2a487cb0961098656182608a0323744c28b510bca2d82255c5310bd50e961d28339066e1c34280828d0955140619b83a50a621fd2241c501170d0e9619c8337079a264c19c833707ca0cbc5c28551079a2d4419988b5064a2e1c49389851432025c1d287b112e20c2450687210e4614c42f581b9029e286c46186450a1a23443e98ad10dba1c4c2418a490d8d28365498b7e93272e2c2ff853107b122d63378671116a17a45c4494d8f1227da45ac8b50aa20cbc5c283cd129a0c244738970929b19c42868b86916b226c0dc85310bd520ee04b80208bf317e45bf46e5949a1b9237dc74904751b7e4a68b8a80a3075c0e780508db71bec36f86da900710041ea47fd8e1a12aa0e9cb81056e074a27ac28d09e9073e0eb8023039d) (ReplayFast.packedGroup 6 0x2a0f9c1f31bd10b260f98dea856307cc00542ad8f6610da155c7b308a5094e3d98de68393094c213418f84a615da0b7c1c9084d04d63528b851702175c353813482cb05bc0b2818f0626240c36e42a996a2286a153ca83170d0a760388a0c84af021412b427d8f8a2b0a12fc2e904bd09663eb83e684971c8444f887f10f508ce5318b868253060c09442218a2e2e0210cc17712ed085e0a6843c83ff139c48341f58e622e2a0eecb1f1149073e2a58b88836b020455241818ee22e2a0a5c62d0a0505261b788b8821f26340c0410d8b762e02077ca570db502fe31787d10bdd01e625f8b8280cf241443940518f821a7a024ce1d04a615dc0f98d2100621d84363805100f207c43de8afd00ce01243d9883f1b2102b669087610abd02ae390874915fd01e6028807881532dfc441892a809336945c08d210ec22802016ce1d1b4a09245c18df1005a19dc0f8842f009102561f980ee810f15fc043407983e201e457e4087958207c2024c04915f901e66f587d480d707242bb40679bd6379c40f405f970637cc1c18a8a80af2e0c6f8846b151501460058deb0afd01266f58dff0e6d00c6690876102fd00b66f88b83001616042bf846b1bba37a2012cad516fd008e32189850f7600c4011837112fa2bb40638af1189a01241b8897d130a2bd43dd8031004600945c080c7005a229c028841f15ca026404984490bd6054c3314049839e0fcc07a883501660122028c3f30a92025c07a88350166012641e8ba2805b0fcc5c18549012e19440248834804b190c01280230f7605c41978b8517562bd4576805f037210b40a587e716d600b403380a9008621bc4538057094a0142033cb6b069a2d5202fc031142e0dc451180b31745015e0b885f2805b029c1a68b54804b297c3dd402380460cbc5c2402380ae087c5d5803112fa26141f987bb15ca2bc457a8aed1e6a0dc4197802d10de039c29e83d5066614541f08543083e0094576805715ea087c016837107e621bc07387bb15ca008c1a680a70fce04345c94023827625f44c2803107e62bb402b8af5043e00b4437854306e20ce41ea853d10ee0a8419b8bab0f762d5432180231702107c1f980e70baa029c4d983b1032618f41948a4f157a10f2011c7e7037204342f58ba30476024c03c80b3017e0fd407b81a5004607d2012c1dd004a113c10f88d91a1a364469087610f663bd475283e11d7238740e4894b02a6019c5c18df1142a2a5c7568ec30c4e011c2278eb91b2220740f981c9129637ac68687610f66379c40f8afd0f4e3b1c76e8a3b001615fc144858f06a23c2c78b85990bc6243420e8153083e150c7c4847711922e247bb84cd1f522d5454782c91702368c5558094804b13543f380a7015602b408782ad057a0a744b882c10dce1944033823b00be01ac0a4814f08d229bc2ab81ff010e009426d410f8a5203845aa823b023e0b9c49988dd17110096012819e815b13a427383c2812b0fac1254067883e150c156829d05821b9c03587a1172a11dc24584cc805b190c4c6898b0c7e2e043dd8af1005a07745aa402d931a015c4c5863f1702087c5d587bb15ea2bb44be83710276043c3f381b1015a02a443a82a1005a2dac1a6402d82e20fcc0d681b50972141c21683d91746024c01684aa80af09fc13e898506e20fcc1ea82bb05561eec28a83e1083e015c4c2837107e60f541f0851504fa0aac2a187a10a4228fa02bc4b909860f5c11085210a3900c61af897d0f762b945788af515da26141b880570062309426c8b81152630945c181b90e022e42018c2a9083e019c10f88a9115a2e040b886510061019e033805b0bae0ac45c0886f05962d52033c1b9083e150c0338b5503ba043c282886e80cf2e0439584470c8e23e410c8217083e23e40dc8543099e130c2ce85210bd60a9c04a83e900ce0f5210bc4b90bd613a404a821707fe08cc12c42a9970622a415481b916aa07740868b9085532e043808b9280af0d7c5d587bb15ca2bc457a8aed130a31344c6898b06e21f9c02b872d01522e045aa8b6b0699015e4a888f1083e150c2bd81cb0086015c19e85310bd5015e5c188a90b060c94107817b0a2a147414185210a4a015c36084c305522e041f985a914560f522d4cb8911ba031449a80df0c9e042420544d996aa07740868b9280af136425c80570f410d7e1978b848597043c0ee42c99e16178c48688b11f2216a453c82cb0ae223ac7cc8f9b0e820d7c24a82c897572eac0dc89b30bd52eae4c287e706e214f458e833307c616b44b48b888f772eac5bf86e28a6b14d43dd4bab8fce0cbc5c28b7f131a15ec2d6832516d625a45c44ba783721f9a47cc36d11f126064c08b7e974317b406846e78ca21b9a0b4c89f02d12e664b4875d138d2e4e3ed81b917230db42f5864314d7112c03b40e787c6280c1ea40df81be039c29145b385ce29ac2d94b7585ce1b72569c6dd15a52dae5158a1916ad25162e3894496cf21340614b65961e2e225b0c63f1671298e5918a6296bf2e2c4be8b2f06a5286e212841f124504fe3368b51143504a6094813f085a13aa091c11702460d225adc877184e21e22b2c7bd10fa15923d4cb8512062e62281c6151036278c281454d9f323e6c54784931b6e36e42ff854d14f62dfc3d485c98e7e2e0206dc0db0b92189a5acc69317492c1e2a985430979)) (q (ReplayFast.packedGroup 6 0x73a031c1810bd2018a161cb8b0f9214bc3d840b7970e23745c5843f0dda220c588869f00c7183427f82a5028a123a018c7d51e6a3ae45c28b83014a2e2c5888fd300b62e1c77a88dd0062119c5978b5f1f12109452a85e309ce0ccc75284b90a36113c36086490f6e1e0c32a4031814a2e0c5c287d5170e139c1c78325089e3a941f98f0b11ba0ce477a8f351d722e2c58887c91fa6018c3bf85d50b9e14f43f380b71eee139c77a8d0d031e0ac46f88b8308d6160401885270592015c2c3858f06a22e1c46e8fa90ec23484588836f047224640a684b9078211d4360864d078e164c47a862b0586094c6c881a3045d0b0e7c48b8308d637c46fd86f3137e2ba478b8f2d025e243431388b11d861adc7568a7b119a03ca05bcb1d03de0ccc32f847d138218342f484fb160e17c43aa84b906122b3448c40639eee34340c782b11be22e0c23585810062149c1648057064a3a942c3858f06a20fcc20188dd00b63ea479a873f1b4a261c5648dfb0de626fc5748f170b3223d405b84e707e60ce41b7823912321bd40a6891f09720b0c1e081d508ea133c03185f6816f07bc19980b70fca04ba3c1c7830efe175446284fa8cab34340c782b11be22e0c23585810062149c16480570b0e163c1a88f771f521cfc6d28987159237ec37989bf15d2165447a86b7116224347968f191dfe0fcc3f2438f970a02945c187d5170e0c942278ea507e6016c19c8ef51e6a3ae45c587c91fa63e2427386550baa14f40da87e7033a21c43048b0503660cdc2a984b907aa064c13184cf029a0e3c23a46559a1a063c1588df1170611ac2c080310a4e0b2402b85870b1e0d441f98fa90e7e36944c38ac91bf61bcc4df8ae90fca1e121c7c46f071e19523f2c6271d863ab44668a950de91f565c28b83014a2e2c3e48b8708c72e2c5a881f50bca10942f1833309ce23744938a19097224f423145c983862a1c2e445278a4e07223e8c86703d1147e28f8b82814b029432140b7816e2ea23e0c6230ae114de50f81dc8a3f29ec3db81e10f82089a097cf891dfe26bc789812e844f206c11340b18fe21fb2057c0b1015e1f8228dcb830f7a18b440d851e86d320bc29b425d90fa227440b851a814b02945bf86ed11062cc45508b8711ba2c8c20f88b5004609742f483c8814b2e1c46e832516aa1b0420f8333164622d4011825d014a17a45b58b58814b02945b583688c9302dc32447c58c1a15744ef82a48abb18344bf84f884bb2e1c30681ed16ed04be48688b10aba1adc4758741025d076e12e81da8f83016c0a9877f03a914de29b819c8f7f2d4c39847bb8ada3bfa3d9cdad07651b5e36b86ba8e6f1f245c543939be61cdc5c142f584a61e2c56442c580b6087c3c1839304121ef43e48b830fca0bd40c38b8b083e0b1229fc627084d0fde29f83f704c510b65ce842c8b133ab42c4473795921cda2a4cac916a510ae05880af09910e4e3c1821f00b610ac4548b89072621645c1888505ea05c42a443938f0610ac4548b83043e016c1c982f48b130ec42c446f58fca17aa215c05b0f06087c1f98a950855156e55f855a832f16840cb454996fe1bb42a4442b8fca17aa1a1cab91f5210aa149c2930685174648085d0881f103c30589c91379177e37a88ad1a1a177c6c881c88f530dac0118b0286cf0d9c53647a7970637cc1c18b1a8f1f2dc43bec8ad1a4110b6574878f08591dc61c18378832f22dc0cb47379bf61cc61c184708dcf377428245ef8bde23aa299c53f0a662e5236dc3f314ed1b1e5bf8aa112861d244ca81a08a8303f42a046a588ce3c2c789469f93fa2e2a128c25101aa2e84021835c8cff015c6ee8420804b2dfc3a481a10b6a0092247c48f171119de1f98b4482d705ac5bf465b8e4229fa0b5c88302d5193e00685fd024910e675784388c9302bc49846478f92196a2f7c945170d17965088a0b161e12cc52b8a55113514862998521147d178e21284e70685174646985e4831306243978b808b932a140d045bb9452271a2d4cf99151a3e6a0aac15511bd143e5c2832e872719641c98b81115a19242878b7e8b3b07245898d908b23127c5b88abe887b368c21e458995d210b42bbc9f31d85156e5a08744851705ec14582828aaf2e1c4c68b7a8a9726145c5802306e2065228fc5230efa147a2a4cb7f1542230229ec72b0ab503ce07f80f280cb2e0c04b867f17b61efa031c06500c507260e48aef147225bc13b45178f7a20fa283c9cb03d22afa282cb5308e20ba4281c38308d10ece577878b02dd0aae55f878b05550eb615e809701f50d160b783451a41078e2fb8b3f0bee0eb41d981e289ff2e1c59184fe89b72e0c2fe882689b3222c1b943fb8a860c1c1fd44d597021cb42e840a996fe2a84054424d89321d22081c2c90fa9018e12680630205133644989da897f09dc55f40a98b5a02a2255c8dd143224d2245cb85146a1ea2234cdf1157d11865c188a70891114e2bd861a888f1fec5c3416f82de2bbc51c896f16e110f60358dad14722c4c6c88b70885f10bc5c3438996fe363c24f8388886f094c5648d91093e17246c7442f91ba2c8c2308698810f15f4043417f80d605fa216cedf1475109e76f8b3c87ff3b7c2c843e99dba2cf21f3c80f0b110ec64078ec886bf1e9c2c442739c2609ca174ce13152d09261248de8859709246f5400b8492) (ReplayFast.packedGroup 6 0xfa4058807717122a84376851f162a220c5c18b6b06662b441ad830b028217a430682a481633f4c1d3891714ae02c479a8ef50f0902c6376888310ca293444d80b080ef2e1c28f80b916a204bc211832f170a0aa47e98b7f02e22e2419288dd162238745c1846b1be2364440e82b10b023a941448f771f523cd47c4873f06720fcc48c823901262c740f783a308ba0ccc25484111f3201dc46e85e7122a21744dd40779a1a0724164837b159201dc13b822b0452369426b80b5037606dc07d412f9c3a2e0c2358df11b222074158858116fe147c05c8b51064a3a94144832f170a113c75c858f06720ccc0b884e709721b041548fd3025e3ddc5c48fa91e6a3e2478583f31dea0d440cb8b8311521f2434c85e707a61d920cbcd0d03920b2402b8afd137e2ba478b859711ea118c1f181ef0472065c117862a832f00ec021819712b61aa21e9cadb0d390aa65bf81710a3e02e45c4832511ba2e0c09788a916221f245758a3100462b74197830b0d261a745c28333066e0ce409d856104f21d9435480430bf6146a097ce1d170611ac6f88d91103a0ac42c08b7f0a3e02e45a883251d4a0a247bb8fa91e6a3e2439f8d2106720fcc0b78b87059215bc7e9812f0846246411c8093065e2c7422e88f71f3202f41bd8465159104be28f80b916a23bd470e8b8308d637c46c8881d056216045bf83251d4a0a24690816f0592015c57e835f06a22e1c2b78fd307e6100c287844f0ec205c47bb8b891f523cd47c484e71e1612e419786c106663ae44df8ae91e2e165c47a846314523434129882106f63ab457c87cb000604ba05cc325170e38745c1846b1be2364440e82b10b023a941448f8916fe1cfc28f87c91f522e2405c8af7024e3434164805715fa0d7c1e98fd31dea0d442bb8da504ee2b244108ead0b1211441548f35065e14da228cef51c3a364440e851f0f9202e409382c900ae2bf47528b7f0e7e2e0c57b8d0d02e22e241e985771b4a09dc56488210b123ab42358df105621604144835f06a23f4c7d48f8909ce12e419786c106662e143e584511e6a1e122bbc1870f92170c29e85e90fe50f4e5bf8171170602e428f88a90f9228c419980231712237458a8b6b0d0a2d645d2836515c61bac34389888173147c58a8b7f02e22e0c3e4833907a61094211860912320b0c4db8a17159a024c2548a2305fe02e433b43d38ade3f4c287844f1c3a2e0c2358df11b22207415885811d4a0a2428f8b7f065e3ae42c78d2102de0b2402b8afd137e106c0b88f7717123ea47c4873f09ce3c2c25c86c10666114479a8ef515d20f4c78b8ec30b2e3ab447a882108c62b24514846488c72e2446e835b126a257423144518f92179421589f9095611441ab456f87e6100c5bf850f02e22e2446e851f162a139c011841f0a860db4518833316d624d44ae856b08f206fc5d24479833e0bfc23c45378f961e12297c8a71082030a293c8490c7e030a28fcb8b06da2e2c20f854303cd146e10986050325088e68689868163191430680b1044513ee75687ca837b10040de44a18bce1d92231c56b032d11164ae895b0ad62882215cb490a6d049e2ef81f880cb22ec032412583260f64093812487fb1d0c3dc87d087d30fa42bb8426871f0ff458c838e88131e7c2d48b96832f3ddc0cb8b8887a73c2c78b85971f123ddc47a87850c4e3ddc5c48095014a065e53d8196873b025c1f984a0871f1e7427b41979576065a031ceb9170a2e7403142c386da0dc42594187931a22f206dceaf1d86036a0aac87d08110076704826b1c0d006e00e801b02a90296047809b07a5028e05080a307a50256009801502a900c60528b8b012a00c40b88b7f087e2e1a04ac031058602520c0caa1061502de5c382db0ab902560528095006205c45bf818703062e2c5c18b2f0f8e0604057c23907e60c942f581ef170e06cc1998ad10bd1025601882c3014a00c404a8183030e08e402d8b8b162205c40c48b7f110602bc05b87c9170622a435186188587090c298859e816f0fcc58e85eb16d22e1c23e809301fe2cea04acb8b16221f245a88445091a0e9c52b889a80630cbc02d8031012a2e142eb884a80c7113c5744031865e02945c5806316fe2e1401885d3016e10fc5c340b797062e2c5c388bd11ba17a40e74063865e2e1c05b8fa900c63cd4686818f00622e142eb8da51b5a149c16480570b9a3ae439f8b8311520ac46f8846b0b0202945c587c91fa60b0c4be8adb087e3c2c34e8d910f6e09dc5648dfb0de60a8c1928ea50186162c4df88511c3a20847c4839d1eed0b0e46e80b71f52018c79a8d0d031e00c45c285d71b4a36b429382c900ae174c2e68eb90e7e2e0c45482b11be211ac2c080a517162c443e48fd3117a3e242f484e7064a2d7c28f8f771d4a113c0e785871b22030c13b8851159215ba0e9c5e916bd02de0318f351a1a063c0188b850bae36946d685270592015c2e985cd170622a46f880a517161f2427383250a3e34340c782b108d6160475285871d722e14227858f1eee139c1618f0b1f123ea46d28dad0a4e0b2439f8fd31dea02dc1a88d9104ee2b246fd8aa90de638744df8ae91e2e166447a86b711622434796873d14a2074a031cb85170602945c587c908c62e1a018c32f170600c40528b8b16fe1bb44418b11170e10fc46e8aa1166210ac05b806315b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bd402b408b970a290404542d5843209a206dc3f30805024606d8090828f051c24a8302858f05fc238422d845a0682156c2ad03910b160a6847685632aec36a402d805a2e22061cb8b16a2030a156c78b16190aa678980a51565045e0b7878b022d095e7be8256854b3ae45c2844f0b1d03ee75280fa84f73ca416342599162168a12bc8b11f25095678c8f2e84a73c5c2cb42359e2e3cba119c2b10b01002e0058580845f15f42c0422b856215fa114c00b0afd089e7e985ae84373f4c2ba42199fa615ca108cfd50b5d07be7ea857283bf020c24341db96a22e2a055c8830155073e0068ae08283023c0a041bb8c6e149a040c08108a505563de8154836f15745c34179844e2e0a054c5bb170d01be03780a882cb05e40b241b58102095a0cbc08504b1061e0a5855e8303196c5c04129842204a20bfc14b0559057e108821882b301d40da4157885a018a0a5c1c904a504be59c8d0c824b0fcc1d6411782fe2bba080c2fb0ded03d61a88594819f0f8c1ef8ad081233a9427d408b8e0a1b4203cc5e903c901de5c28a41061900c64c086cd16e500b65c3808b005a2e2c03c815112fa0ce459182bd0062109448c858d16be024412a403180f2033c19c83370bea0ccc5c3808b17160c942738171015e01dc02d80311096221452c867d058a1dec1914077805a01e406780f5065e2e14520807681eb03d4184832f170a033c5c3808b005a2e2c19984ef12b601e42738171015e05444be88dd164620ec17c864d08e903d6503807881170ce403c8539011502ce05980f481170cbc5c2833700f219441998325170e033c46e833902e22c8c01684e702a2151451882e105da11044648309011606dc41d803102022e1415e844504b613bc07e840114822482080c64d111e2e94173821b09de0b7c1fc40cf970e2dfc0678b8b020210945c380cf064a0cdc19c8079005a2e2c3e4815109ce25f45bf86ed11062cc455088dd065e2e1459182bd0dc612d43af81b30c1a0f94308859f05aa1fb432f8235046e15540af824f162e13241948b4d0f6a0562080c6ed0301033e5bf8aa1170e23743768b23019e10941e440cf864a2dfc376888316622e1c1978b8500f200b459184e70a022a8446e83330ca20ce419b82e505c2033c16f883b0c9e01a444740cf8dda2c8c27385011542237417181810bd2193405b40b19b2205bc0e481f91a4234341a08b6080f30cbc0168b8301622e1c03c80c397162cbc58b4079805a2e1c03c89e30c2a2dac1194079970a030c0168b830f7a2e1c59188dd085e05c45188031022e221c067895710fa0b9c37584b5170601e445588e2819f0a840b8832506661aa449a80430bda126c0678a2d02020ccc19c84e707ee107c26184cf091214cc57388a10de2053416f4117970e030c0b88333146200b42178b83024a2e1c06188dd02e228c45c1802d06722c8c3de86eb1032181c041842905be10a420f8b830bd6190c25a84df0a22045c4ba4125825e052c082842905320944092412f970e2e1406188dd064a05c41998a3105ce2dac49a412580fa17aa061c333170e2e141928b7f154223741728b83005a030c5978a1281872e1c5c18b7f0dda00b459188830f8a2cc405887bd030e25f428940b1865e2e145c187bd005a0c940588b8b165e2e1c4da8a5514ae0ccc092888504f61a0c41c80c2824b00c452b8a55084a00b446e8b4716222e0c5978b8509ce1ef40928171097202bc09786eb103212d454381170d0e203442c852f10b615743188964825f00b44be883b14ae295446e8b11170a0b9c3548707008604bc5c1802d0e06169c297819d00a223143c08b66825f0b6c14c86f6824b23745bf88830dda2a841728b310f8a067208ec7a304b902c61928b85032e05c41998a31170600b45c381b7064a2e1c46e8b23032e2d5426784c309ce2e140b8833314620ce41fb812f170600b401881bb169a2d1c5768aeb039e24a441d869309822d64297813b05ce1584512811d0d521c1c40181d90086055c27780b1024a0c24299849107b506ee0cb841f170e2d5426784c309ce05c41998a3107ee1d4421482990a3217ac418807d04a106de2508a590d12052a0cbcb8716fe1bb4550818715d60c2a0c3c41f13c90506050892c825f2e0c01687cd083e2d444f2412597061ef436b40fb9d5a1f2c77f40b98cda22a4322408b97060af42a2815102e2139c26d85fd011602440ed812510ad02d62a68abe805b00b419c8337056d02be36084b8805b2e1c057851f005a10945c486ed030100b6192851f015e2e24376802d0aa2225405a832f170a2c54441824302a2139c3e48aa111ba2cc40c085e9036618342cf87ed05aa12e425a833306722a3c38183e50d5e215205ac02d152502c65bf81df052e2c9203bc551057a025c03b8b2a815f2dfc016809707e60ce41184077858205c427388950972133c244402d805a2e1a02bcea5170a3ae42278668805b147c5c1802d030e01dc1978b85104a2e243768aa10bd20c2a016c51f005a0c9403b8b890dda2a845c1830b084a237458a848f065e2e1444184e706660ce417280af029a0c0c0348a8f125900b61928077065e3ae470e8d2100d62e0c28b8da51b5a0ecc164805715fa3a944df802d06be2e14227841b0ec2147c58a87c9171210fc55088dd1f1223a47d48d0d130e0bd44108ead0f96) (q (ReplayFast.packedGroup 6 0x11ac2ed8f35074e0c94752844f170e3bd450285870b1e17d469085950de6015c2668b7f17160c445c444cd9e160d442668f1f1e4227d44f786c7171113367c4802d17022dfc24f8d8f042a11ac6d186d5121a10745c48575099a23b46868f130a722d0a2facb85005a2e045bf8b8b170e08540c08025171116ee4ac898e88c72dfc5c08463044116564ac859488c72af42dd43a783160cdc2f5807d08c500965bf8825162a220c29e86ed154210fc0a08025117a0e9a2edcb7f042a00b45c088a717161f0c5a8864b0ce219bc505869f171114e60568b4112b2159a159c7410a72163203cc5ed170e237458a865f174a183403c42159706025c15982150a6217aa0f2c5e903ca0672188c883005a2e043908b8711ba25f458a88cf06221b1c146804313be1bda20bc70f0e9a176a03cc90500f215ea09ec5ed170e2c545c486e3154210fc32f847d1382183420b813c845b1afc11644f58b9a026c26042359e161b5411a873d14a23c4c0f484f48b8f020c34783a48287050c18145979dea2ba42cb8b8684ab3bd45c385c704aa24342cd89470ae9165e28c8ab30b2e086c23386d28bcb18d459786d88b270f1c3db8592812b3ae44df8ef5170e018c3a280948b232dfc6c785908bbf343412f449b9be62e0c2ca873081472acc051849a89833c2c77a8b870daa08d42608aba8acf34843b0856687370e6c7c4873a8ba716d418d40a593a60bba04ac095014a165a2e6cef50b121d14154cef5170e1b5411a82a9078d16ee5bf85b50f2e1b142cc459d8b3a2e222d7cb7105d116662cc8b7e815716d405545a39a4210f46d18b81130e13ec3b7898e8a7714ec20f83be8a77193429d44e58a9a086a221c4e5088516760f6857e8b3316d446341cd970622cc0e642b19646286446e869a812b146478585970436025415845979e1614fc129821b121a08d477a8ab48b2b10f46d18b8116fe363c24f8b71131d164e36a858d921a086e47a821a84b308d412c45818e7a1c7a2bfcb87130a1b8c1cc86328a5f2d8c352825489e71d242da84f284b32e7c12c406d9dea01b45c34259853e086e4ea8259043507162c4835111ea168411381c5043210ec29789d480372acc00d89ca8afb04ec51e44ef921a2acc2be42d580ce13ba10dc43b04360b522b9c9250b4a089c2b981c48afb3c4c476841d0ae915de21d821889370244559849b139515d649285a5044e09a42b9c21907363ddc39d456f88e22664174456d88e211ac0b94563921a157e4ea843a80db1b5411a84a100d908a62aa82288abb0924114455b859608a22aac2ad059511a629382ca85d3152413ac73108d20ba200dc01b012a09d229cc6d5046a3c7c790873d1e2627d4484855b156514be48686d5046a128429745379be62e0c1c1823286c73ae45c289ff06c510e621c87ba89eb13d455945198a3226b41ff45338e5227c432b40919d720242297c4390f763c4a1b1c44f0a7d0c362278ab2839f152424341c18f9e0d8a0b9cddd061a05fa0b3c17302ce07020bac01102ea073a156c18f055a0bb2293c43d00d61eca1cdcfa30735086e7d0821a88773e841cd43b19d5e0ec2108cfa90421089e7d4822688373ea421d42538836094a1ffc3ff04a50d461a882528a3f106c2c9451b8836165228cc3ff0b29052e0a5881e8a232b2440f44278ada109a21bc6271e0109b621b826c861b10dc18644b7886e12da0e9c1d317150aae15586e48103021404040ad815a34843b0814a80df01d4037419780f6065a21bc117086d143e15182a48a0b021c152410b9bba042c3ef889089c31e7427040b5816a14121b1c3630339141e5c38b2313061d6a281cb8b132e29541a943e597161f0c39942e397162c543e182e2849b1e543cc824c822f045c176426787ca099a251c423029a082c331426784ce140a19ac789171d070635c8a330381011619a84a3008a1daa25bc6e70e7e05fa1b1c70106c5103e5c58a2912fa2c3c46e8a7d0962197420744b1971612c425b450594f62be405287df139d0e9e0ce857b074d0d2e5848a9f0695140e04b85510ac514065c58b0f16bd12c662884b088f72e1c587847a89f7052c6fd44f587261d12277cb870fce1a6226fc8a70d150b1e184875484db1efc24f826d1b220b1a26dcb830c5a206c38644cd899a2dfa22dc8bf12d6116a1b3cb0109420d9a175c2eb05f5132627a8b82897f12fc5c1417f9bba363c0e48de516fe05fc13784c889af124423844c988e21f7c6ee850508e220441fe44c19e26025455942b18562243225fc7d70fb111466d18451170112462488b868943377439e8a510922141a089cddd05da37946d18b8116fe364413b81128937006c5a54491803a250443044899bba153455f8b410e321f7c38f44878de6140c1394463850205243fa445d8e0208ea0e9cb0f03a5114e5c0844d071e2abc296445196fe363c24f84be888b15ec49b409181223bfa217c73d15f110b63f38b5887f317a43d443f79e3e3c8439e89f50e3d0fa646e8aa111d10f6e39588d887a71bcc3ef86f304e61c644848abe879337742a687b7157e20444e543b3867608ea1d6c3d70f4212e21d3c5e90c750c36089830d0f7e1dbc0bf437b9f1216921a0c9d907160caa186c73102250bd65c085cf1759044e6f88dfb170611c4089850485db063c2ce42e397162cbc4be84b085c3) (ReplayFast.packedGroup 6 0x940168b8104c22e0c1b08b7f170e2c8c46e8a19083e150c1fd831f06660cb4022863d0a9614ec1df8685134a120a024c025005a2e041308b8303da04446868b8708d637c470e8b85083e150c02484710ec2168c1b6813f03cd01265098761001200940168b8703da09845c18b850a86107c7c48903089e3ae47bb8b2311ba10ac50c8ef51e162e041b08d9116fe1ef42358df11b4638745a88b8d07a214f409f80230bba049c68686151a4201242d183f30906067428985e90596052c2c786f30be200044278747165a018c184865706a20dd456b83eb0c7a1c7c0488293097214bc78980c50c461374271829f153215c42d08b9b13aa10ec20d826906863e7439d827b00a20832088cbb30a0e18fa028c3e1053500261978b8504c200940168b8116f22e0c1b08b7f114e1ef40048b87143225e40288967049a2d245a7811116b621f40aa8aaf05f60f1412c8b8882ab2e1451a890316f22e0c3de848b011e028426d827d16520c4c383832b0baa239c1b44009970a0984012802d17022de45c1836116fe229c3de8c270cde282c501824d022205545ad888700122ac45578b87078a0bec5c4825992062374158891105ce1e1c17b424d970a28d44818b83114e1ef431f88e70656104c35d87770eea0a42004c6710cde309c5c28a3512062de45c187bd0916002426d862d10362ca44cf831312d9049e21e81271a4108de5bf8981067627b4126403784762abc01b421d970a17445c4421b82ae27cc57442158a7e29c421341fb9b4616445c041dd812e08720bccb7f03f62c0201ec6d50b42243411389d50aee09a201cc7451e1613d2017c02f07420eec01c803d17420d9209ec9ff087229c455940c386b22e1a01bc38f0dfe14b42e783c6804b0cbc5c38037042a1ef4012802d17020a3c4538b890186026c0df88190dfe179c4858b790d160d242a9809906da0fcc5b583f507460b5c5098b87004611ec5b6803b0f11030e0f58025064a00dc1998b8716d6242c5c488dd1646107c0bd84cd00462d5c5d2813d015e011a01bcef5170e00b46d18b81006e1be410a8b850302364440e8b0d0ab60b2c04d8b8b004a0c942278ea51f1205ec1478eb908d62e247bb853d05aa1d0468682770a22161c2c785bb0de626fc02b80c3064a3a946d18b810df206046c8881d161a0b2c68682770a2211ac37989bf089e156c2c3858f170e026c5c5817b027e3cd42568b791e160cdc129821b121a1b5478f8f2111aa2aec1dc8809067208dc53382850ffe0aec1eb40c38a721d142cb851915663cd406183d11e16020c78988091576096208ecaa1056a1d2c354403785023c2c77a8b8717162e140128325089e3a947c4817b051e3ae410a846b005a368c5c08b891eee14f416a84cd11ba343479a82ed0aaa08a43b08337140a161c2c7833306721ff46f88179074e2e14012832502f20b9c147817b17162e2426682810666113c75c8ea5005a368c5c082150a7a0b5468682290aaa0bb450285870b1e3cd45c388dd1eee3c2c77a8f8908d607946c88277006e0f8c1e0893508b224cc360804f10c2184c08e80570de6102c2dd411d87e63c2c5c585930daa169c48687e70436153c1a7871e806f00945c58b85005a2e0410a8b890a7a0b546868da3170e07946c8827702f205ec17680370b760b8c484403797160a0419c8b89099a031c1b7891904722e1c58a82150ad226ac0128325170a00b45c0853d05aa34346d1817905ce0a3c0bd83370666113c75c8ea5045215541768a050b0e163c79a88dd1eee3c2c77a8f8908d61bcc4df805704a6164c04e81dd0f3e16a438f80370f0e289c20a822d02390e9e2d186f3137e015c12985930e721b246c88539074d102e2a0890885c701fc07e80d283bb3c2c5c3821b121a1b54430870b105905e6012828f02f62e2c5c484cd05020cdc19c87fd1be22e14192844f1d723a940168da31702085429e82d51a1a08a42aa82ed140a161c2c787611e6a3ddc7858b87162a3bd47c4846b011e0f1c30981411b2212745c38615004a0a3c0bd8b8b17120a0419b83390ffa0ccc46e802d1702085429e8b150f7a229c5c285d70d3a154c5968b2702f20f8c1e084810822102c4c6898b15b622244f489510c7e15940ee82e282f30094147817b17162e24266833706721ff410a802d1702229c3de817902a6031c1b78239123205d224ec5a30de6015c05986d50e8a2434272853885c7204c5cb41e59712237447d843f1542209452a88bd03c90506376888302810a0610a8b85004a0a3c5c48b8705c621b4028886b171625f458a802d170214f446e81d30af6175434682810939165602186f68b0308b435944ef80b6175c38e4347970e28644c285e1078a1c4c2e38346874f1d141d38094899b00941928b8711ba0a3c5c2890307a2286430a82e712660f142e34463922a34321d3c58101650c465c388dd15421aa4172828180860b6c37b427f8e8a02ce5c2844f0c26015c36a84ee81270fa4686402594262e1c192831116fe08540168b8503022e04390841f162a1334199846306220db41d3818b050209fc2f58093170e2dfc10a802d170a06045c080251711024e5ab83f31746024c059446388c62dac37744cd910605043768b88874f0c945098b7f0b390c465bf8215005a2e144418b810e42368c6c7881d093e2c342ad82cb1d72))) (q (ReplayFast.packedGroup 6 0x135c01c404b97123ddc0288b0f0966109461d80dd145234340c780631b220724164822b16fe0a645968a25164e289c39485ed089e033479a8e1d165e3c2c7c485530096014458784b314ae109461d815901ba28a4686818f00c636440e482c916fe2cb45128b27144e1ca42f680cd1e6a229c70e8b2f1e163e242a9802d09ce05c46ee84b9010e10842688afd1d4a0d7c07e85c312a2160c4b084a70ef202fc31789a71e423bd430988f5028e015c36a890d13aa16941138269043210ec2048af9025602341f9833904620c5a07ecd0d0392063c164802d1bba021c2108afd06be3cd47c4846502fa031c19c80db06de0d5457c8ef5034d012e6d182770a222bf4151804b145234340c78d9103920b24288822b1c3a2bf41518c3f0bda3cd478585c312c202fc45e89a71bba3c8477a82e907ce184c47a83f316fe0a6422780fd064a3a9207ecef51e6a3c2c2c486d5121a27542b985a511da089c7898269156608643a2843b1d722be4183802e809705f406383e7090a3bd40688af9025e2dfc7c4835111ea16841138269043210ec4ea890d0daa14bc78f8a5315660df4099804b05e63ae43c640d180fe03f40684147860e0fbc22187690662012c465882a80c72cb406e8a25164e289c3948a291a1a033479a88a71c3a01445978f0b1f1230ec2a9851711b61c8443f897b067637741ab8aaf153a070c5c48585161e05642048a890966160c21284431eee3bd403184e7028e0ebc414849680c7063c0f987611a42045c2108afd0a0a368c01b89870c260ba447a8063007903764538c3b02aa236c322888d10fe0d5c06e8b8882ab014461d8b8911ba2c3c0ac81550c7e058c30583ce82c7014461d8b8902b2055431f872d161e12cc46e87af16fe2cbc5968b271292058c2a381a503562cbc5938b2d17122c3c02884b302aa1cb461d81590c7e2dfc0b18547034a23743d789490c7e010c0d9872f11ba071436085f30bd5071649a833283570ccc49941a79be2071206ec0511876161455088dd02b2271c06e875d0889069646e87af16fe252414c895512ae256c623827903220ca4567823f0dee0cd42e041918dfe255c52d8a9f14c20e2c270416381ba271a0aacb8900a22c3c2598a5711ba1ebc61d815916fe229c5978b2710de21dc46c894908f6271c4e087e901ba09043ae857b0c3e2cdc499843112ae256c4a640cd80a230ec5a885dd170e03343378a4d171103361e280cd16162e22066cc3b16a2129c5c381550e422dfc14c85dd0e560c040288b2d164e064406683a51292240c50c8433145e2e244e08923137224bc530816314b60e2c13c86ff09c106465c3815518762d442ee872b06021ac450e89c7171105f63b089c51a4205cc3208177805a368a0aac8a718762d44437866f0bba01445c38a4d171104be0318589063e3a92090c18105ce1c8445385d712a218e446887470dba08b43a4825d0829044675c8ea5049238741a2842115fa02cc3a282e901e309dc5b880899a1a217c6904037871e00dc226405180a20cca02ac5150f420fcc1d483d5077211f2028c12f16fe0a645c48111065e2e145658ae5165e30ec2a98b8700a218744028b0b143226cc1f980550d822a7c54c841f16aa2e040448c3b15ba17744538b2f0aa6254c0c4817702fa18f43378b5b05a620040ee8001060a06ac04c89eb063a267a044c0af02421ac4044846d02be17aa044c3f315ae2dfc404805906da0ea202ac11115ca0cbc5c28b8700a226cc5658b890c3a20140788a1911ba04bc5bf829915ba2b8c61d84fd159e17c42fc81a7034a2e044a981890c7a229c33280010a82015444d405991ba0ed43c4819f12b62a9a02ac45508b901465658b8915c604bc5bf805500a22b741618325018e2e1c46e8acb15c62b941f18b5880a30cbc5c2895715ba2b2c57182c315ca2cb459386c1153e24741ab89c10a2a001c44e827916aa2e0437f879d04761cbc02881d080ab2b745658ae3058601542f683f307a901560888b890aa62cbc5938ae515c62b2c56e832f025e0b0c0aa8b7f0d822d545c088a7064a145420f8b8711ba0a645c28c3b08f627044e387af1266116434785c701aa0f84044868f16fe1b045aa8b81114e107c54f8059005207444a98189014e037443b87e90482187c31085bd059a10c42db88990cea08fc44b8673013a030422b819113ee054c1dd84af00a902260d481a512a606240bb817d0276029c06e887714d2142c3f4875d048200040408621059a064c10983090b6e19d4044823f0ce6096c060847308ad074620f80af0c8614d43d04155970e23745bf8155170e237427e8a290bda2dfc20f851507aa0c941f886a90c860cdc02185350f5a17ec185863d12be074402c83d682ab271c3d7893506361a3c4a4412f97122a845c388dd064a2e1c5658ae315ca2dac5ac41279e1623b42ec84a10f8104465c48b8711ba0a345658ae315ca049c30e8805143203c408886930ac209e42e38936824f154c1078add15962b8c1618a3f0a4a107c29a8515024e2a845bf817b015e0a1c3d04127864a2b2c5718b8711ba2b945b58b5882232e1c20f8aa116fe05ec0578bb081631544464871104cd02ae04e8aa1015501263e48b8105da10f46868d21071a02c2022cb7f1b1e20745898b810e42127c6d18e1d09360e4c690812f04ed00265c480490012) (q (ReplayFast.packedGroup 6 0x2bf42878062815b2e2458788dd0d262c9401480d501ae1b0c2b08adb094d029e56c8a551085028e2ff8d91103a2a4c6f88299161a1aac6ee88090a7a0b52025c2d51a19004e7bb8b89002a004c77a8b871d723c2c03187410e3e2184408803388e20442017cc3b114e00041928333018a0dcc43f87570eb20d5c3548b86800300cc00a8001171202043358667064a2e1c77a80b3028d0006066832f1d720c942278ea51c3a2cbc5498df102aa34340c78033128208cc144858f0032005479a80511f1236440e482c90cfe2bf457c80011b4600b46ee8f770d56018a000cb2f1e1603341978eb9064a3a9470e8a9302aa34340c78d9103920b2433f8afd137e113c6f88033128208cc144858f0a1a09dc4c784710e8a14fc12980511e6a0a645c4801506723e242a98b871dea00e45878ab3121a3c4c12a841d0aea29b409389cb0a7a159c333866b0bd2032c3f38001018e23745fc8239037225440da8309005e2be4025403397122e1c019866b0cce033419281551a1a063c5978a931be20a64227832f1d720ccc79a8e1d00a23c2c7c48c3b11ba028c1f180011dea0a540ac81470fce18fc6c887010a7a03bc14e81c91bba218416486ab010e108457e811108e2044c40880d081472c3c066832511ba00cc333866b0bd20554686818f165e2a4c6f8844f1d4a0cbc75c83331c3a01447858f89014e1c840a386c903822b6c3a380ad117e377411781f305122a2c2c78afd014503461738ad2814f36442b48f89165e3c2c02880cd065e0c940aa88dd161e38745498d0d0392063c164867f15fa08ac28780a39d723a944df8299089e3cd406881211dea294c57c80570a3e1b54486841d009716841138269043210ec4ea8f768067033419281551a1a063c5978a93089e3a941978eb91e6a38740288f0b1f122cb45938d210ec2045c5c38ef505922374587822b0cfe0a2457e804b165e2e1c58788dd07e6055419c855307c60f040198e1d019a2cbc549876102aa34346908117031e0b2433f8afd064a3a9411582891dea2e1c227832f1d723cd445380511e163e2461d8adb131a262c31f88770146029c3ab87e71b2214f4077846510c205cc08840a3965e3c2c066832f1d720c947528e1d15261d846868d21022e063c164867f15fa26fc115850f089e3bd402b825305122e1c46e8df106663cd40288f89165a25a41ae89331b222a7c54c895b06ae116c27d846510fa11c46ee87450222028c25081628067153c090834f033e020417f8032809715a40908a530102012c0888d91168e03740be41638c4609520aac8a71876019c33d865d0d022e1c5c48b0f138e111c56d83da828f1c840288c3b0bd205640e04141831e0b24137814b15fa018c2a4818702ee3772090c0ff00760a6440487ad07c61eba088cea50b1e09fa019c3f300662b344b88919008e11e2065c7e7009503165a3888d11b502ce22780cd065e3ae47528e1d15b62e241f48d0d031e2b1456c8333010202b46ee81f304560a242c788dd0d922ab455d83390e42127c79a88a70aa602cc176838909ce0a64000886301a2031c39a836f0472246416240b3831e37740f9832f1d720ce47528e1d00a22cbc7858f8908422bf4059874508e21aac6f888070a622a4c0ff85eb1232363c0a781110162368a056c5850572229c5968b27005a0504090864681030334192844f1d4a0cbc75c83331e6a38740288b2f1e163e24690876100d62e1c77a8b8911ba0fa43648d0d15762ab403d8117005a0b246ee80870842163c57e80b30e8a11c40bf86ab152637c203dc0cd065e3ae4199849f165e0c942278ea51dea2e1c3b08d211e6a229c70e80511e163e245968c3b1b4610f40c0855b08d20f1c144858f00b234344c3807b1b461d842d180ad1be22a4c6c7407b8a222bf4059856d0e8901665c382b90e4216e426c88d914520c8433d867915b62b1437782cf09f205a424c4001819a2b6c2a783e313822c9c5968b2f161e2d1c06e8ad907be23742278f351c3a01447c48553066617c402c833307c62b6c4e083df02e2000455081811351000622780cd165e121470e8171161e2b6c24083e313820ccc0c480810d1e34345938b2d168e03742eb88a700a23e2461d85531b2201ec06287e910f2254400087550c7a0c2456640c59dea0cbc75c83df1d4a05c46d182290512163c785855505da09dc2888afd00ae0d4479a8ddd05d22a4c3a280391be22acc4868f13083a049c2ba4059865e2a4c6f8805911ba2a8406240599b22207402c8d91103a2a4c6f8832f1d720ef41e083df1d4a0f8401684e71bba12e47bb81f304560a242c781471b22072468680cb069e098c0f141478cfe1aac57e814680b3368c58682c90ab619fc57e850f00b21aac4c78ddd0ec609da02cc32f1d720ef41e082991dea0f7c75283dd07c20f8c78580591eee051a02cc4b909ba138c13884710e8a02cc78f873d02f200ec02c414780c63e6438f845f006501ee038807b0e0214f4120852b0c4203042db823e810323741f183df06522b6456d8b470bae229c5968b271266255c17380ef0dfe1e7429581ff0f2205c405789390846020457d85ea82670dbc2428919097103f648c863d157903763948a2508f602364f389e90cad022617680890879018e7528eb91e163bd402b835111ea16841138269043210ec4ea890d0daa) (ReplayFast.packedGroup 6 0x6e40ba812d107a054c03085cf0baa1f9c0178aa100e500be752855d0b0e162c6c887ff16e2294c1e98613005d01860a98001025a06e45c0817b051a01445968b271876085c23f83150fde21a4396886b035a010c3f3829505ea01843d587a50a8e10542ac40a7884602bc25c81b9161e0ccc05382771a1a043c52c80670d1e111a053c4cf09863a946ee855d0b0e162c0bd8a671d72348414282bb16e22c041e9861300ae029a05ccea50b163ae46ee83d300ae0d44059849105662182059c0571d72029e08886d509121632051cb2d164e01ce0c08059144a2e92023c339066e1c2c2f5823900fa22e201dcb810bae13a41978001064a3a940128ddd1b4615741248b27165a2e1c19c817b066e2e2404084210b0e2cbc5498df10d56162c7bb8a67066600cc79a88a71dea01447858f8901ca03ac023895512ba256c45f86f300ae0d4447a803d007620dc03981fd0a5a11fc395872d0dfe1f9c4e082e6808f047402340819b462e0421e82ed1a42343451483e90696364440e8b0d1b6e36e439487ab12ae02340b3405997020ae439083b280670c945c38b89078a28640008903051a01445968b2718762c3c46e83d103ea0d1c2e389b9032224ca013cddd00d607cc21e84211b462e045bf8d8f093e2dc40e740139d720442000c001170201640138b7f1eee3cd470e802d1bba369412481f908422bf40438051165e3c2c7c48ef5064a3a94227835f065e2a4c75c8df10d56004c019405997122d440138b7f00022e040288b2f1876154c5c3898503ea056402c8a571136139c0b884b909a21b04481813f086612ac200895d021a0ce4201856b08f2007c11c407b96a202e202cc051084a24fa013cb87000201445978027027e209479a8da5170200b46ee8e1d064a113c1998b87065e3bd47858f8900b23cd45c0832506720ccc5c380ff009a04946f8807b0bfe2e041978eb91b4a00b46ee855d1c3a3a94144858f09ce09247c48423029a060c0ea84b903360d1421086ab15fa004a03dc5eb047206cc06383e317121b8c5508b0f11ba17a4216402780022e041978eb9064a113c6d2802d1bba157470e8ea50512163c597824900a23e242a98d2101b6149c2108afd00f62e0406d832506720ccc5c3832f1dea0fcc7858081170200b46ee8da504923484293842115fa15741928ea505120cdc19c8eb907e6139c7c485ff01fe013447b8b690bd624642cf814d0972009c2378853070e066c78f8b7105d2044479a83c50cca1eb2040c01f0bd608e40d98acd01ce0bfc0cf81bf171215fc3718aa115a22c3c46e80c70fce158203dc07b06fe03cc6f888470d562d4479a801280f736942938eb9064a113c5c0802d1bba157475282890b1e0ce45c387611f12007c2f5823903662b3417f819f03d204346c78b891eee15fc1f48af91e6a34340a040599d72113c2ae8ea50512163c1248b891eee0fa446e8d0d0d920ab455d84210c262bf4017c8f500ae00f200fcb8109ce108c0a68183072900065978f0b019a0cbc75c83251d4a387404080011b1e2dfc24f8c3b165a229c199802f0006007c5bf872109b2019c33d865d184619f402c88d9067e028a00fcd0d02fa1d14227881d068a0b2411582890b1e3bd4690876102962bf402b89bf07fe2acc232801f07820f845c383f3002a3cd40288f890aa601ec0888255005a139c38d826301e60abc6f88366803f03340008b7f0e420ce44538c3b018e08e40dc801f09b2019c33d865d0146236200fc0cd165e02040638ef5005e005c00a82d707e634841928ea51c3a00046c7881d16fe127c1a282c904560a243b0844f065e3ae479a80511e163e2468687ad02fa052c00f8afd01ee0e0478f811081472b142234081970e00045bf8721114e0334192802f002e00541978eb9089e3a9470e8d8f103a127c1a282c904560a242c78f3500a22cbc7c481e51bba108457e80130d5615246f880f1012e368c1f982d7009a0dda017c00116fe02044128b890b0a2e1c065800116fe0c945c38ef50165000606683251d4a0cbc1998f351c3a01445978f89152637c40178d91103a2e1c0148289000200ec5c488dd0146029c57e80d11eed012e35580ad00963772000cb89000203341928ea51c3a2cbc5498df1005e364440e802905122e1c19783331e6a01447c488dd0146029c57e8f7701a33c2c75c8ea5137e113c2c78ef500ae094c5c388dd11ea00f439c89151a1a02b4019c06315f21cf43ef8032815b0724355898f1bba05dc13b403d957629ec01e40a79be219fc54581c908c62ab2051c81d03e60b246ee81c90a7a012a014c233045611ac6ee81f2800300bc6c8881d019a2cbc5498325089e0ce41978f351c3a01447c485ff00022e240b88da30bfe00bc6c8881d161a156c70e80cd165e2a4c165867f15fa0cbc28782a3066e18f403e8325089e3cd40288f890146004a000c001171212a448c81a900fa07846d18b0d0596028c33f855b15fa0a8c2878012800317fc5c3802f1b22207461d88a7000203345978a9305320c9419c832f06663cd470e80511f122e247bb8029171217fc6c8881d1be2113c70e81b9025a06bc0f08da3161a0b2c33f855b15fa0a8c28780130d56263c6ee804b04ed00a62f58239036601f428a80a7015a1b0405781a909ce138c01481f71b46035c58682cb01460f8433f855b0c4a)))) (q (q (ReplayFast.packedGroup 6 0x32e06580d914260f445c440e9840a2a02065c32f170a0f141e6833301ba2e041308b83114e284c00087d30196200c31689d906560b9c37f8529023e08ec31f85d11711032e1308b8314261f4c0008b5101ba2e0445383cd01d218fc075805110de226c32180ca81d709845c18b8901462e1a074c099079a0f2c1308b8314261f4c0008b510666267407384b11711039e2a1839f058e2e22072ca5515450376509833901ba2e0c298835481bb2e1c3e9800116a2261406e84b1171103764d984290bd5035e6908761022d035603e814881a32e142278eb91d4a3c2c4df82e104a5033637188250fcd032e0dc870114d617aa046c08d019627b439440cb811a14ca05cc145027212d2059c49f1701018646e8060814f1aa41994033866600ca052ca2d0bd61b04447860480a30c945c48051154206145c0872106da083c1998339065e0cdc5c280a51706229c3a981eb13660f642a1851d170e0fb446e802316d62e92052c205136101461b68b7f00a2083c290817b050e107c14582bb03b20f5c1d6852507c2071a028c32f170a0ccc012820f0516087c4b18b83064a06145c08b89051a284c02380510fa62c2c0968a09170e091446e834717061bfc1358528812b2e2c00081d6802302541978010812b0cbc5c2407f97162c3c3f3890e8023029c5c38b8b027e0094105828d03160c947528a7517061f4c0008ddd012a368c2ae8249170237c475c86011e6a113c46e800f001a24644168f89161e3bd40dc80a51716062c53a8b830fa6000404a8b8104160a3414180ed064a039407482bb001a00441428601001e24640dc812d148a054c0e680e10af602cc27480fd0972130c03f81a3030220dc4d4407f97022e2c53a8b8300021f4c23086a1039a15ec146860101c2089409f807f06e21f9c1d18a6f0e5a29741db823b08aa257a03fc57b17022e2c587828d097a12c452a886b1072072c11d825112be01fc22a40b39716135447787e710d60a52052cb7f1b1e2a8415c849f0e4206044748825103a2c344308d0d0fce1084355845104ee26ac258858704e621442c78057137e029428d8f0b1eee02ca053c0250416062c007800d123220b47c48ef5170e2e2c0dc8ddd1a4201ac0f9822b012a2e046d1843d084229d45c18df10d56028c79a832f170a113c05381990ad225f43f38ea506663c2c03380cf0b0e34345bf898701723dda053cb8b170e02545c0818b001e003448c802514ea2e0c00080a3065e2e142278f351bba348421e8df10d561f4c105828d0506087c03581f30842368c1158761105a3e245878ef5135612c45a3886b10a20c9475285870b16029478580cb02a614a4070823b023e13dc05380cd0f2e1d2c3678332819b36445b880b91eed032e7528b8b0fa60004258886b10da2e1c58784bd14aa2e045c2844f1d72028c79a820b0316003c0068919105a3bd40dc866309d63ddc5bf802702762a84391818100ae26fc2cc819d10c2146c2a38592814f377403581f3087a10841158ea50b0e2e142278eb91b462e045c388dd1dea2dfc6c780271542127c47485df022102965c18b8711ba2c3c0c5820b03720a3405281530dfe198c2758b7f1542131408c8594814b2e145c18001118a0bbc29480a50af60d02051cb8b0fa600044c28b51096102560068011056d02060b78b811b46127c2d7400180022e1419740739f323e6c2a68a8f161a0b641bc40599022195a01dcaa112b6174a017caaf15361722000cb8700022c3c5c4400181022b6c0008b2f00e60c9475280251bba00bc6c7881d03e62dfc01d8b13084208ac2c38b81093e368c5c38b8907d2343413b8549090e0d7c02c8aa111ba1a4c7bb844f1e6a3bd40288f0b1f12229c199832f0d92028c02b83c7100e0d446f880b2810300bc5bf8b87064a2e2402c8aa111ba1a4c3718051187612344c6832f0af61b241e38001004a37740178d8f103a07cc5bf803b162610841158b2f00e60c947528587089e3ae47858ef51e6a2e0424f8da3170e01447c487610102009c088825f1a1a0fa45c440819a4220945d3804680e701645c38051187605b45878b8880672e245878aa10065018652586dc80b3000402c818b008d016600080251bba00bc5bf8d8f103a00ec5898b81093e368c02c8d2116e215240f984210456009c15187611eee2e2477a8b87051a01445978f0b1f120cbc25682a51be20184000828d095a00ec5c088a7005e2dfc5c48585158e2e1c61d83250afe2a8446e8a1907a2240c07c80d902461ba424740619e6a0c9475283e900ae113c686835104be02cc1fb809480b32e2401d802f16fe2e1c5c085d7116629542c28ac715be2b645968b27187606043908951057220941878639049617a44bd84150c5e28cc20c85808077000419c8337056d00ce5c488dd16b100be000802f0946011a017c001008e2e1c5c488dd00020ccc5c088a7064a2cb4593842302ea054c0178d9100b2255c51286dc805f3e245978f0b00a200040128b871dea0c942278b8100663cd41978a931be22e247bb8ddd1b4609245938b2d067205ec19b808108421aac752855d0b0e1c2c41e80b9014e00040128ddd165e2a4c6f88b27165a2e1c192833902f60cdc5c480810d56368c124842111ba2c3c7bb870b065e0ccc5c080331e6a0a344538ef500a23c2c7c484e9180e129401d8d21008e) (q (ReplayFast.packedGroup 6 0x1aa425c80c101761c2420a825d1706270c20b41998e0e0cca0cbc1970665050e0a18238832f06540cc89d1032d066639b8b87136a1e6c5c44197970a00b45c38b35119e0b9c5c089d7065506560168b8115262de203ccb8900f22e2a0c8c02d1b462e0401282ad0a4e2c346868d21103a036c6c84189808e3cd20c3c3eb086a2e0a011cb7f1b1e1c840114185970637cc3b841739b1e2dfc0e4827702e5060e6c8881c82f70a841468ab682f33ae475280d1007205de47a816c82eb16840ba416d8b4205b20bac55f000d05ce355856e82db158c00341478876001a0a2c8fd1482051a055c08f01550116012802d00890126012802d0091001e0038145044d00de01b8b8082cf09b40b1c4b70291057e48d8b8a82b300041f24155804a1ad45c54153804a2ce20a7c02516f9053601285cb171504de09b8b8a827b04f40484029805214da0a5c6e91522123a0a4cda3170220540b9400784d2086400381ee8047008c5c5402b80562e2a03dc07b1715032e0658b8a819b03345c540dd81ba2e2a000c001171503160628b8a811302245c5404980922e2a0a3c5e5171505160038210828313245c5413f83762e2a054c0a9171504e62e88b8a826314f45c5412d868a2e2a095c557171504a62238b8a821f043c5c540ef81de2e2a093c43f1715048e0038a12823f001c0ca411d83322e2a08dc5691715046615c8b8a822f1b8c5c54115832e2e2a088c85f171504364e08b8a820716145c540ff8eaa2e2a07cc7e7171503ce1cb8b8a81e3180c5c540e7844a2e2a072c54f1715036e1c68b8a81870c8c5c540af931a2e2a052c7dd171502664c58b8a810326145c5406994ae2e2a030cb47171501765a68b8a80ab30f45c540518fb62e2a019c18f0206017c17681f3005a3772011c78f01e1007e5c188a90c5e148a003cb87003e28ac00389b300462e245878325083e17ac4e083330c86060c5c488dd14620534052835b00d211d200fc00700662e0c00f8b56809f2a84057402b897e2542003cb89064a01845bf8081170e107c1978b85000e13a419b833906662374587802300662e0c3e980010a86013c5c18b81114e1bfc3438529023e046c11d84b50d8200aa027c05116ae153c02782da80a30db45c0806116fe01445c3841f065e2e140038ab1155e13a419b833906662374587802300662e0c45387d30002015402e83e309020ef42b089c1054e1b0407e8a9f05ce068401589330262030c20c875507462e5c04c844b0e1a1c04095875d064501760408b5680ab01845bf8081170e107c1978b85000e150c19b8339066600cc5c1802316ae013e4ad8b8109d2237458788a707c61584384893301fa00ac2d380c1036608ec2f481530e0211bc0ce83090c35001e1998b8100c22dfc0288081170e107c1978b8511ba2c3c01180331706229c3e98001000e0db45ab83f316d60f842a784811382013c5c3802313820db45c28b0f1706229c3e980010baa173c079805506da2e0c45381bf0e2a02642a184ee80ab0b9c0d089330262030c20c868f047e1d5419583a30b8202642bc84610b8a1c043ba8b4d0eba0172027c0e501ce0b9c06d82d10f0e24cc36083090262068400180c10a5a11fc0c4802b0a8601542398297009e20aa079c9cd0e2a0b6a073cb8501ca101a003c333170202045c3832f170a23740198b83114e1f4c00085d701ca2e145c3841f161e008c0198b830fa600041b68b5716d6036c1f0854f13822a6454f82e7011613b42788a330d5a290c18484610e1a150c0a9816108de2e5c003805481cb2e045c186ff02290206030804716fd01865c38b0f00462e040198b830fa6229c028808100c219145a88b830302237455080db96ae0ccc2b040af8b6a0ca2030c33300662e0c5c088a70fa61c84028806116b62a8446e808103022c3c011856116ad01860198b83010206045c087d3161e008c2c28001109a039444d8b57064a0f8c199806081032e14197407b868a368c5c08e1d01020ba469088ad01e101763e988a710dd00ce197805d015e01ec5c3802316ae0c9401983e306662e2452b8a55173101ee057805d00f62bac019cb8700462d5c19283e3006502be5bf8a9280f701ec0a7836d00fb08142f5407b8a8a01ec5c080510e422e14391807d043a0c9c422886e80fb2e1c011805100f62e042a283f3012e0db4422833301ce25ca02ec05100f62e045c28545008e03ac5a88b7f0e422e1c011805d0372053c481896708661c8c200809706da211407388c280bb0ce416f8b8716a203ac5c2805d0326259c0de843280bb01f402e407b970a0cdc19283330a62167c20f8207170e2e2446e80f305fe14c45b284e7015e029401180db152617ac52380f916fe06e4094813b0d9201ec1858069104a25445798a7281f3139c20f844081e7151420f88a281b7295459981b48147007c032407b85ae2d7200fca13008e2dfc00f80a300a21f4c03d40a39712028c5c3401f808e284c3e98b7f01d62d4442380f301b62e2419c8337056e191445380f91366007c2f540f981462e1a00fc543003d03de37d8b8081db0c9c5c540eb8cde0c945058a0f008e2dfc3198a1281bb2c3c1fc40cb84121f4c1324047942603745c080cb04c22e0c45387d3000211240a9870101d6011c211817481d703ac0af89b30bd503ae00087d316a2177418084b11711) (ReplayFast.packedGroup 6 0x8a005c1230015032e09180ca819b048c066409582460252008c123002101fe091807e81bb048c06e400182460002062c1230189004e091801280c7048c03141418246095209fc1230ae904f6091857f171504e60918502826f048c1a58b8a826b048c25841338246103a098c1230a0104b609181d28257048c09f40a9824602a2094c1230271049e091812c824b048c095410f8246043a08fc123138e2e2a077c12301dd047609186de8233048c1a941178246046208ac123022d04460918114821b048c088410b82460432081c123020503e609180f881e7048c07940f1824603c207fc1230f35039e09180e681cb048c07240fd82460daa07ac12301b503b609189fa81c7048c07640c38246030a057c123015d034e09182fc814b048c05240c1824623f2040c123010101a609180688173048c48940b7824612f2030c12300c10176091805c80ab048c02a40b38246076a055c12309190146091805080333e2400c8af91eee05d2050c519170d026631185ee81130dec0a3400f8112028400740899a1a34846d1838502162422041c25706f60e6c003407d82ee01ee2978b8680f3363c0e48b7f04ee01e4016846b170211c424f898e80f337740b9406f91ba2964361867d10f1006e6ee82ab02c61d1400d813c809b0134092405997021c846d185270efa0222025c2a1053228dc5bf40499706000417e84d302890116059807a807b2e0c454814080633c2c154402586a226b407a400f9b462e041c280591395002618488a2800b2e1c0028b7f024600240938b88801300145bf802d17021c840188085001e03ac01280090d7a2e2a007c03d066600b45c0800502d62e1c5bf88830e4200c437082f1001e18544c08749024606e45c282e7166a0b744728a2b0656200c19c8238807b3cd40168b81004a00140b58b8716fe220c39080310dc20bc41e381231f1238746d18d8f103a2c4c2ad849f0596008c2888afd03e21cdc77a8b85089e3c2c5c48325002604c40224031800a00c40378b8880632e1c007860d170a15ec0168b81000a18545bf812311061c840ce80310fd6003a018c9810e92238407f8b88801f00145bf81230e6e2e1c59a8119001e00c43768b88806313e45bf8883005a2e04390816b170e0bc43f68237144a0b3a007c02d17020174457815480172e1c59a873716fe220c0168b810e422e240af806f11ba049c55086ed0f36183427f87ed017204240184005800a0ce419b836d0426047a002c1890ec23bd45c380251c3a2e14227802d1b462e0439b800511fa0dc404c80af0102047478580c70c7e3a942f68333007a2ac460d8f89001e2a4c5c18df1000211ac453800b029a0a2402480790d3a054c1238d0d05da155433f8afd002611c45c4829911ba049c09887871b22102c0258b8a80f32e1422780251c3a3a945c1846b005a368c6f8800b05123e247858b87166a3bd45c08d21087a11a433f8afd002611c42d18d0d1712019c30b8131025101260168b81114e3c841e3838f08a6268c4ad825d017624ca007ca93001d00f65c3800511fa0dc4057802d1702026431f8b85007a06fc007899b0aa2025c37e84ef175d00f65c3800506e20264057811d0102031c1f98b85066617b4752802d1702009431f8737031238746d18a93170637c4000846b114e002c144803d005a2e044538b87166a1cdc033861702a602f409481b90e0217ac0ae83c2807b34341768555007a00b45c08b83114e37c43b08b850b46175c34e88ff026a1ab40a787e30e1900f633f86f308e200f42e7895b0a5a2e2406088dd126500f65c388fd1e163bd45c2844f078e3e240094005864a0014549800f8e6e00b45c08b830002137a002c00f170e235c0028a92801f2e1c59a873700920004007802d1702068435780e30e1a2a4a002cef5000a3c2c5c3800f078e2e142278eb9004a3874752802d1b4604dc68682290512163c309855505da06247c48b350cfe2bf402b86d5121a166c5c48121007a3dda024cb831525003e0c48f89000a011c199802d1b462e0439c819105962e142e78337170e009439b87611c3a2e247bb8699015634346c882770a222bf40078ef5004a38740168b810e7206446d182cb17121a6468680ab1b2209dc2888afd00ae2e1c46e8b851eee113c75c8ea50ab60a242c7895b1e160f842f680790cbe24cc54c8a9f0c1a169c34f879b00ba05645c183930582004c0bc840d0419003e58e833906de064c0dc804907261904329800e80933bd402b8b85005a2e04012844f1d7238747528da30e7206442ad82890b1e000c7858013085e05e2007c2770e720e4c32080011a4201fc335872d0d1900165c38b35170a00b45c088cf032a0b9c05b8195170e2cd44678b8505ce119c7c48737005a2e0403a81b1120a019c2ea80490e0e13a40028b85089e3ae40128e1d1d4a00b46d1855b0512163c27482cb1702019c68685d50e5a24140d88b8703121d8477a87390d1a169c33586a91a42261c360851115fa015c07a800f005a2e040558b88801f364432087451566095419b81330c4603f40c3800f00fa37c2002c1a105b60b7417c800511ae239427c83e30de2142404180d305ae12544e889b5084a050a05bc197036602dc0db85cf03322e1c59a88cf067200b45c08b85155e2ac42748b8713c2173c173891906660cdc2f580fd0c7a))) (q (q (ReplayFast.packedGroup 6 0x34c000801d07c602f45c380b911ba04940148b8701720f8c5bf88dd024a032405e8171064a0ccc5c2807100ea08f42d586c1003e17cc07e8a230256072a014c07f01ba02140dc805d0256288c08888a90cb201bc43c8a990d2a1a4444085b30932101200ec01d170d007e21284e7097100760058b7f02e2139c0038b83171228a40058b7f01722e14000801d00760dc458e401d8232109425c834d0d1e047a003cb890016007c6d1803b1be234340168ddd1b2225bc05680071c3a11c43ef8811103a0724164867f15fa3cd4197871f0a0a0c947bb80291706002c00f8da31be234346c8896f015a001c70e8da502fa0cbc2388811003a229c06980e70f02022c19940299f12018a003c00b003e368c0168ddd1b4a37c46c8881d0052387468681c9059219fc57e82a316fe00ec79a83e7005e0cbc5c28eb9173a2e247bb8039025200f40158465064a3a943a280a111ea001a01ec03b0016007c6d1832f171200e45bf8f771c3a364440e8d0d03920b2433f8afd1d722e740178df100520a8c1f3802d1bba3cd401e8465064a3a943a280a111ea001e5c38ef50172237406081211f12001a01ec039003e368c5c1832f170a369445380d30002175c41180e709a600f43c0810701160cca01cc03b00160cbc5c28b891eee113c70e8d91103a34340e482c90cfe2bf475c8b9d005e37c401482a307ce3cd4785832504a63a945c38ef511ea00e407d890d1e26020c4768f1f1e421cf44fa871f1f1205e2017c3251c3a002c6c8881d1a1a0724164867f15fa3a9477a8588803f38740058d91103a34340e482c90cfe2bf46f88029054609dc00f802f07ce00ec79a804700062e1c77a8f8917123ddc1978325025e03ec012807b028223d4486862313aa0f240444047808e2e1a003cea500763cd470e8eb901f601ec486813f13aa001c2f740479f1234340058d9104ee007c0178e1d103a0724164867f15fa2e241978eb9173a2e1401d8f771be200a415183e71bba3cd41928ea5089e1d1406d853f11ea3bd47528eb900763cd470e80fb00f6243409f89d516de001e1bd8007016a10ea017cddd001636440e48b7f1c3a044c39f82e8801f377468687611a421b940078b80803f0014197400b80162e14197400b970e007c6908b8301a600046f88047005a377400586ab01ae149c6868da5111628dc330865d005e2e22005c047005a37740058b87003e1d846908e1d170611c43ef881107fa09d40248b8717120fa419240499a1a088c0bf8da5171205c40698001017223740818aa1006e048405b8aad0bc60ccc172404780b2011c6f886ab1bba0014197404797062e04453800b170e007c3b08d2101a63874000847108d6052468684d90cc219745c4802f820601fa00dc13500d200da005c00b00762e245c388dd01722e0c7bb8ef51be2007c690806b00523cd470e8333064a0cbc3418ea5170a3ae40028d0d022a113c14487450d92377406b80370b1e2acc09081f30d5619fc5568a7b0de63e24097802e80172e1c5c48f771dea007c690806b0ec200ec79a8e1d1be2363c005816f1bba0b2433f808715fa0f9c1998325065e04bc3418ea5170a3ae40128d0d08ca237436488f5003601ec4868f8913aa05041bd8623000e0f2421d4037823603e448280ce805f009403e401f9706034c0008b87171200bc5c0810300e6028c00f8b830002034c5c38b89005e2e040818073065e0c945c180f300ba00bc5c080d3018a0e2c5c48b87089e2a8401d8b8301e601740178b810e4203c406988a9156e3e246f880471a1a063c0148e1d1b46155402c867f15fa0a8c0628ef51e6a012401b8f0b0026029c3ab8078803f007c391807e81472e1419740738cd6199c03f402f970e2e2405c8b831152034c000832f170a01cc081802f0c52037c3868109104a03e427c402f97062e1c5c48051065e2e14039810301a6000402380f300c2017455b802f0c5e1c8c03f402f970622a4069800108921c3438a876d04f22e1c081832f170a22a402885d7064a209407c8aa101a605ec0178b87065e2e1408180d300a205ec000882500fe03e40ef8080805f1acc5198b8711ba02e405380430b6a1d3c3ab86f7005e05842634081820a23cc05340499706034c000803d09a616c41928107154209e402440739b4a0c945c184e71c3a011c686818f005a37740f982ad0cfe2bf45c3832f0a0a37c4355808717120144079805d00c22e14069800101723bd4454803b1e6a2094550844f1f123ddc0668115016e01fc212801f0a8e18bc1c58a490606012478580631f361c7c249873d00e6004a024c0490b6a029a028c0d3000219ac333807f0229011e5c188a901a6000408687250e4e2e1c087807f171100ee0758325171200ec5c380b3010204d405c805101462e044818a1911ba2014023815b16fe092c08b81650755026e476808280a32e1419740318982026c018403b8146011c5bf8b81007619c43918b85065d00ee0238b7f014a00ec5c2813d063d00ee5c480e311a6029407f805101da0e640238b7f0c762e245508b8701722864349803b021606820a2cb7f093e377470e80230f4d050e10a836282470c341d8821b00f5036e29f80a080b3048c02c40338246017c01981f31a1a01ac06d8d208093048c024403d824600f208dc123023500ae091802a808b048c02240238246) (ReplayFast.packedGroup 6 0xde5c48047006e2e1a031c063030901d65c380cd008d01ce19780d08043008404a4027800a009a038c0630ab901be19780630a0901b6197850e80d701243a2406980c6059c0034067808e2e1c1f48b88805b00b44764057865e015a032c0630f4d01865c48129008d017e010812480bb018c124405b80922e7202cc049137d01565c388dd1711014e2a8800680a3008408e404f9526001a026c0630841012e08a8b86808b019c023404392c6001a020c02d11e900fe016890c80772094023403981fe2e22019c44f008d00be5148b868057025c003402981822e1a00bc0691711005601080aa800701940108007170e00542128095000614c40298918802b0c94003801516fe2a4a00acb871712001c00b8015154223742988007008e00845c484750486167c1998a4705ca2884447401782a2001a00ac007002e005416b804c804b011c5c38b89025200ba011cb89170e000400980af01b900865c480b9170d0046003801114e9007e003801114e9007600380051a421d8425d40198092011c197802d13fe0244091890d0132020a006c06b00c6001c6f98d8f02de1aac0c28b411c3a08040fd400980c601ac0028049065e011c0168b871dea37cc1178e1d00122bf4287818502ae009447a8023028a00344ff809102461d04789890d10c2026a009c00101a604d2006c063008e0124002802d1dea2e1c6f9818502ae009422788f500da05b2005cb87000701ac024800700c60cbc0238531064a113c0018df3045e3a945c4800b03e6017c2c3858f066e3bd44d88e1d15fa015c012800d00c600b419780051dea38745bf849f1b1e049c0c280fb1f1201940a08da3028a188a006c0071525002e023881d0016063a004c0630011002e0498d908013017c019818303e5000e5c4800700061c845bf872d0e560154000807f03660cf42f54003800e00240038047064a2e2446e80b90a620cdc4d880030bae003402a801d114e000402e80610ea6040c55083e90c72209401b807300fe05ec078860f017e03640ef8279134e020402782a70e2e1aca004cb7f1525000e5c4806300920cbc0038047114e002400e805d00c202340068da3064a348421e8531066e26c4001832f000e018c01682490842387457e855d1d4a161c2a88f891e16015404f808f13ea00ac59082e906e2088c5c480290215000e227855d1d4a092421085870b1e387457e80d10ec23c2c46e800306e22684074833300162dfa001c063000a0cbc01680471b46092421e84211c3a2bf42ae8ea50b0e113c77a8f89114e017403080391a1a0524009838f04761bfc024832f005a011c2278f891dea004c75285cd005624344308003083a0062006c021000e011c006801d000201540a884e70aa20c945c48115019a209405c8aa111ba01fc05b80bf084a11dc199814b1349007600380550076003415e805b004200fc0038047064a00ec0068825040203d400080550d4e05ec5c48115019a02e455088dd00fe039405b85bf0c1e0ccc127801f0f26007201fc007008e209410080f5114e00045c48115019a02e402888dd00fe03942df84f902f603643fc400d800e14c42f580070a622dfc00683548077001c01d8b7f152500ee0048f0b008e001c031832f005a368c1248f210a620c9419b8ef51362113c70e80591f122a4c04384211b1e2bf4022801280130cbc03180050092000402a800905320a340258b7f1b1e387424f881d024e07cc210850515fa00ec6d18045173a2e2405c8139020601cc7c4880b070a27fc0a180a1064a0cbc023802d0c46113c21b814080770024146829900aa012c5c48b7f00a20082004c0070086001c0238009155e018402e803f05f6277c4ee89e113c62e24098803b114e1d4c1758aa112f603dc16d87f702d2041436580bb0ece1f84532804106661b22021ca9316fd00fe5c4803b001200fc19280471542229c3a980c101ca02e400083e911ba16fc1278333014e007449c893b132100fe0038a9316fd00ee1928b89000e011c004803b0ee62abc05c813107d22a8446e8425003e00fc09d8531066e184419c403f818201740308981099621fc0218100803f001c0b8833d003d00ee0038b7f1525002600480470182229c0378b7f0ea62e2405c803b064a0ccc4c982e7062100ee023803b000e02e4000813916fe030411088a70ea60b6c072812d036217542988551018e0ccc19b8193072218c401f8203154216b4426857c803f007c2f580e90782068c2fd4009800e0af402d832f000e011c29880c100021544010807711ce0c640044021800e054427380970a620af41ce8021123202c202dc047000e016c2eb86da80df2a4c003406b8706001a031cddd000b0cbc0024049865e3ae2023cb85065d00f60528832807302a4348867b018500be03380e3026500b601d8f3480572e142278b871dea0f1c009401183160634008401d85ce093c367809d0b9e253c27940078672001a008c337047217ac38582be800f001c19b870b01aa064c0088b88801706045ba4007865e2e145c18b89000e034c0008333064a002c5c0806700562e24003801d015e2e1a00ec01d170e182c08f402b8056021403f8b8680572e0c4538b89000e034c00088390c7e1c0407780e1005216cc34a867d018500a6340869710f100765148b8680172e0c5c4800b000e0c9409b8333170a)) (q (ReplayFast.packedGroup 4 0x1740008d21087a013400480431c3a2bf47528059170200cc0068d9116e201bc14c87611eee3434034806b0a7e036c02080071eee00cc0018da300ba0004690843d009a00240218e1d15fa3a9402c806f001a36445b8876117023434034806b01b601040058029002637cc0078ef50031001e785803100560fcc01f80071dea020c01a8077003215047898011005a29440f44011800a0e12003c231000d003600180011a4210f46d1805d0012010c70e806f009a2bf43b08b8100163ddc24f83251d4a019c019804b00b23434111803700d2004c035806501b6010477a801880130c9400180011a42009c5c0800b16fe004400b80370026003402d8df31b4601c402e843d009a01b424f8d8f1eee3a940338033001100460018b7f1b4601c402e80011a4210f4026802700da2e0424f8d8f00163ddc0108df3001a016c019804b006e005405280110af6011a008c32500222e243418b8680233a94004cd0d00d6007406d80411dea0062000c0031702013c5bf800b0036014c6d18d8f103a127c5868f8900023ddc01d807500a2005403080cb1e1600440048b888037000c0278b8100162dfc456803b0072007c01e400180062e04005800101a600840118079008e2e1c00d8b8880f3170c0218b7e8027004c5c44077865e03ea007c005001d) (ReplayFast.packedGroup 2 0x3250006368c0008d21001a36445b8843d00ba00240218e1d00de013457e80551702002c7bb8ea50066001c0128045005e3c2c03980411dea017c02b8039004237cc0318005009208d2002c077003200fc789800f000a12845c3400f805a020a003c0031b46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000800000000000000040008900890080000200000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000800000000000000040008900890080000200000a4000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000800000000000000040008900890080000200000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 53, 75, 84, 87, 91, 100, 103, 107, 122, 187, 205, 230, 234] 0x440000020000800000000000000040008900890080000200000a4000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
