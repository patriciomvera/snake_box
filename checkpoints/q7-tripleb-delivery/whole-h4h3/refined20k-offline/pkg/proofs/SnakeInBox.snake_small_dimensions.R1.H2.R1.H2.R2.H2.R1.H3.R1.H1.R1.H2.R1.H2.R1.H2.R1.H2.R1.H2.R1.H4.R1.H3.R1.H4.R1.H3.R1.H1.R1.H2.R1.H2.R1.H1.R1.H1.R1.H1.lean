import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14267d284)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da374688cd)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x15687c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x107145) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16e2644b893) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x15e29c4782f)) (.fork (leaf 0xc217c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ba35462855)) (.fork (leaf 0x19224444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21b42682d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14ce92522)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb594)) (leaf 0x1762d459833)) (.fork (leaf 0xe619431823) (leaf 0xda19426845))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1151c7)) (.fork (leaf 0x1021c437851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844f899) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x147e88288)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xb215c2a849) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x63e)) (leaf 0x1722dc54839)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1722844c889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x161ebc296)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1021842f85d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x120810))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x153ea028e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba16c2a81d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1da3345686d)) (.fork (leaf 0x1c629c51883) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 43 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(finish h)⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 50 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 46 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x145683286)) (leaf 0x1d22a452889)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x18ff1862e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xde1a433827) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15e6b5568)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe16c2781f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c634c61883)) (.fork (leaf 0x10c16d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f897) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14fe9828c)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5b036))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c48851)) (.fork (leaf 0x102a03) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a432829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422744d895) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x150870)) (leaf 0x17a2d459895)) (.fork (leaf 0xe61ac31823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23646a899)) (.fork (leaf 0x16224446889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 42 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x149e8c516)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x1b21642b849) (leaf 0x110a1f))) (.fork (.fork (leaf 0x107131) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2744d81b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x1622b454831)) (.fork (leaf 0xd619c32863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x13e2444788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10f1c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121892))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1de2fc588af)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1ac3284d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1548f8)) (leaf 0x1722dc59897)) (.fork (leaf 0x1ca1d432845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2744a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 43 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1438d6)) (leaf 0x1722a453889)) (.fork (leaf 0x1ae15c29847) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x15787e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd219c31847) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e27c4b893) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15d6b3564)) (leaf 0x1de2bc4782f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x18e31461883)) (.fork (leaf 0x1da1b43284d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1468dc)) (leaf 0x17a2c45682d)) (.fork (leaf 0x1b61742d81b) (leaf 0x87))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3983b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21a432849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023846f8d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xe619c31843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e899) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 42 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 49 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148e8a512)) (leaf 0x1762b45588b)) (.fork (leaf 0xc21642b849) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1722d44c839)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x14c868)) (leaf 0x1822c457831)) (.fork (leaf 0x1021842e851) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19a2744680d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac2782f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x155ea4290)) (leaf 0x1622bc5582f)) (.fork (leaf 0xc21742a84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ca1a432825) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x146685286)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc2b837) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2b9)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xde19c31827) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644b889) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14b8e6)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63b47586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1478de)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21742d84d) (leaf 0x73066))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1c234466891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1d2394718c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1518f2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19e334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1da394668ad)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 42 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14be9051e)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642a849) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433829) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62744d88b) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14d86a)) (leaf 0x16e2d459893)) (.fork (leaf 0xe61ac32863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae33c638c3)) (.fork (leaf 0x108a0f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x15e2ac5382f)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x18624c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744681d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1558fa)) (leaf 0x1722dc4b837)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x142e7e284)) (leaf 0x15229c52889)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3945a875))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3446684d)) (.fork (leaf 0x108175) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1887092ac)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xde1a433863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14a8e4)) (leaf 0x17e2bc4782f)) (.fork (leaf 0xc217c2b81f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ba3544a855)) (.fork (leaf 0x19226444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x202304588a1)) (.fork (leaf 0xfa1b43282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14d693524)) (leaf 0x1622b45282d)) (.fork (leaf 0x1b61742d84b) (leaf 0x85))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14e8ec)) (leaf 0x1762dc598a3)) (.fork (leaf 0xd619c31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x10413f) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 41 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x148689510)) (leaf 0x1762b4558a3)) (.fork (leaf 0xb215c2a819) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43b869) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1822e45a839)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1626bd296)) (leaf 0x1622bc54831)) (.fork (leaf 0x1021842f821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x148860)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xba16c2681d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f87d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ba2844e895) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219422825) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1be36c6989b)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 43 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x145e84286)) (leaf 0x1d22c454889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023e47b8f5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2b5)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xee1bc33863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15eeb656a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xbe15c2781f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2444688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x150e9a28c)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6a054))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x17a2d45683d)) (.fork (leaf 0x104169) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1d6394718a3)) (.fork (leaf 0x17a2844e89b) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1736df2a0)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1ca19431845) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1b23544c859)) (.fork (leaf 0x16228448889) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d236464889)) (.fork (leaf 0xf61d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 45 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14b68f28a)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x1b21e42c857) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d21a433865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62744d893) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xce19431843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee35c63857)) (.fork (leaf 0x19e2444788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae324638c3)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x1622bc4782f)) (.fork (leaf 0xfa1742a81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b235469895)) (.fork (leaf 0x18622c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfa1b43584d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x181efc2a8)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f636c6589b)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1d439865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 44 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x144e82286)) (leaf 0x1622a452889)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3346284d)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18bf102ae)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15deb4566)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xbe16c2b81f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a631c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x14f69728c)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e234467891)) (.fork (leaf 0x1f61ec3583b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x11a804))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16fed829e)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1c61cc33863) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744c821) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 42 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 49 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 45 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14968b514)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021e43a839) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe21a433865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x1622bc48831)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca35462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x156ea6290)) (leaf 0x1622bc5382f)) (.fork (leaf 0xc21742681d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043e861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1b634c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12589a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x144858)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2bd)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xde19c23827) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1722644a889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1616bb296)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x10915f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1be27c4d897) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152e9e28e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba16c2a84d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1a233448851)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1d239471865)) (.fork (leaf 0x17a2744d88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1ca1b434865) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63746d89b)) (.fork (leaf 0x13625449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1da3945686d)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14c691520)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xf21642a849) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21a433849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b62744d81b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca592)) (leaf 0x1762d4598a3)) (.fork (leaf 0xd619431823) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1021c43786d) (leaf 0x122814))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xc217c2d857) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x13224444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1857032aa)) (leaf 0x16e2cc53897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14267d4f8)) (leaf 0x16e2bc53827)) (.fork (leaf 0xbe15c29847) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3446688d)) (.fork (leaf 0x102175) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1568fc)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x109145) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14a864)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xc217c2b84f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3746a855)) (.fork (leaf 0x15226444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1b43284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14d69328a)) (leaf 0x1622b45288d)) (.fork (leaf 0x1b61742d853) (leaf 0x5))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d21a433849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17627c4d88b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e86c)) (leaf 0x16a2cc51833)) (.fork (leaf 0xe61ac33863) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437831) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f899) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 41 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x148689288)) (leaf 0x15e2b45582b)) (.fork (leaf 0xf21642b855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3446788f)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f22e45b899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b22844c889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x161ebc576)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1021842f851) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1546a128e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xfa1742d84d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1ca1d434865) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 43 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 46 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x145683504)) (leaf 0x1722c454889)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1161f7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc33857) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2b3)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xee1a433847) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15eeb6294)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc35867) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15069928c)) (leaf 0x1da2f45688d)) (.fork (leaf 0x1b616c2581b) (leaf 0x6604c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1c2344668c9)) (.fork (leaf 0x104a07) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb5563234))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422744d88d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1508f0)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224446889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 42 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 45 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14585a)) (leaf 0x1762bc5588b)) (.fork (leaf 0xf21642b819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c32829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1c237c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x1622b448831)) (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d632c5586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1b2354698c5)) (.fork (leaf 0x14622c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x17e2dc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21d439855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x144681286)) (leaf 0x1d22a453889)) (.fork (leaf 0x1ae15c29817) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3346288d)) (.fork (leaf 0xf21dc39837) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd219c31827) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15deb4294)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xfe17c2d857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c631461883)) (.fork (leaf 0xfa1b42682d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14ee9628c)) (leaf 0x1da2c45688d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x4f01e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c234467851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf21a432829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f8ee)) (leaf 0x1111b3)) (.fork (leaf 0xe619c31823) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c23646a899)) (.fork (leaf 0x16224447889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e899) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 42 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14968b288)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xc21642b819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021e43a859) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f22e45a839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14c8e8)) (leaf 0x1e22c457891)) (.fork (leaf 0x1021842e821) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1566a5290)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc21742a81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1b635469853)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b435865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea1b432845) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 47 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x146685508)) (leaf 0x15e2b4558a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2bb)) (leaf 0x1722dc5a899)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1422644a889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x160eba296)) (leaf 0x1622bc56891)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15269d28e)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21742d81d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc3d86f) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x11b806))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee62a2)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x340580a012223846010) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da3946686d)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 50 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14c69128a)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21c434867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca29a)) (leaf 0x16e2d459833)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e31c61847)) (.fork (leaf 0x10a16f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1822844f89d) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x10815d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1aa34c62855)) (.fork (leaf 0x18628c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x184f022aa)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x142e7e4fa)) (leaf 0x1622a453889)) (.fork (leaf 0xae14c23817) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1a23344684d)) (.fork (leaf 0xf21dc39867) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x188f0a2ac)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xee1a433863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15d6b3294)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xc217c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1922a444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1942682d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14685c)) (leaf 0x17a2c45688d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x116a2b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1762dc59893)) (.fork (leaf 0xd619c31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x10813f) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 41 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x148e8a288)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1722d454839)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1626bd578)) (leaf 0x1822c457891)) (.fork (leaf 0x1021842e859) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1622bc5588f)) (.fork (leaf 0xfa1742d81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f879) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ca1a432845) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x145e84506)) (leaf 0x1d22e454889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2b7)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xde19c31847) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14b866)) (leaf 0x1622bc568a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63b4758ab)) (.fork (leaf 0x14227c4781f) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14785e)) (leaf 0x1da2b44682d)) (.fork (leaf 0xc21742d855) (leaf 0x72064))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43a83d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x107169) (leaf 0xb6565234))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1d639471863)) (.fork (leaf 0x1422744d81d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x173ee02a0)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ca19431825) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1a228448889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 42 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14be9028a)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1b21642b819) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a433849) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1762744d88b) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xce19431823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4888f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae33c648c7)) (.fork (leaf 0x10716f) (leaf 0xce595242))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xfa1742681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba354698c5)) (.fork (leaf 0x14624c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1b43582d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x15587a)) (leaf 0x1722dc53837)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b452825) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x144e82502)) (leaf 0x1722a452889)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc39867) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xde1a433847) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15e6b5294)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c631c61883)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x14f69752c)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2981b) (leaf 0x5a034))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234467851)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1706d929e)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xe61ac31843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1b235464859)) (.fork (leaf 0x14224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0x123896))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 42 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 49 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 45 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x149e8c288)) (leaf 0x1762bc558a3)) (.fork (leaf 0xf21642b849) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x104131) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xf21a433865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x1e22c457831)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be35c63857)) (.fork (leaf 0x11218d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde19c2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1576a7290)) (leaf 0x17e2c45788f)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043c861) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b435865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xea19422825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f636c6989b)) (.fork (leaf 0x16a2744a893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 43 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 47 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1448d8)) (leaf 0x15e2b45588b)) (.fork (leaf 0xc21642b855) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2bf)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1616bb574)) (leaf 0x1622bc56831)) (.fork (leaf 0x10aa13) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15a2744888d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13e26c4781f) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15369f28e)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xfa1742d855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da39471865)) (.fork (leaf 0x13a26c4681d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x152874)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xea1a432845) (leaf 0x20238440861))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19e3346588b)) (.fork (leaf 0xf61cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 50 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14ce9228a)) (leaf 0x15a2ac5282d)) (.fork (leaf 0xf21642a819) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0xf21a433829) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17627c4d893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb29a)) (leaf 0x1762d459893)) (.fork (leaf 0xe619431843) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1101c7)) (.fork (leaf 0x1021c437869) (leaf 0x122894))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4e821) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x1de2bc5388f)) (.fork (leaf 0xc217c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba35462895)) (.fork (leaf 0x15224444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe21b43282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x185703604)) (leaf 0x16e2cc53837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1a23346284d)) (.fork (leaf 0x1ea1d432855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25bc4bf828c849317e42f6411d823a092213bc5f90bcd062e2dc818a84eb2fb45dc42739132224a137d0a90a6a42aa136ca3519fa28ca135cc53142a34b4509416ba1de05ac878426984d2312a12fcb1b04bd09a63d48d0b0f55099639a878084c720845e0425f8e5e2cf4580425b92a2313a12cc0d7020a054212bc88b1a36223212ac7811a161dfa129c0d902a10936626885b1a362162124c0f10299091e4dc8a2a848b13f466184fe845f08bc62a424397a620845f689dd177109064cd8a14847f0ce4199814a84470d0c111423d82ae1fa441387e484771094210814e847328fc51c8150846f18542f14227957a089a11acb131616319a119c3c70792052a117c12b151e089e560815084470cf40a5421f826204cc0a7421d980e17aa10dc6190bc508662f1821787860f040a5421398a2094c653824e82573154545812b151d06e652f81b88423444489041a183423d92107c1a11ec508360d08f60841706847af420983423d720b8c1711cf1081e0b88e76840b05c473a420382e239ca0fec1711ce1063e0c78e6a83f7063c73441f9831e399a0fac18f1cc907ce0c78e628323064472641f18322392a0f7c1911c9107ae0c88e4683d3064472241e7801638f20f2c1991bcd07860cc8de483af06646f141d5833237820e7c0951b89064e0c98db4839b064c6d94195832a369a0cec1951b49061e6cb819d030e36220e3c19d1b090616623818483832bfc6998b02837f312c0518495024506e659a8afc8367225467e88928353225c3f78860834f05543798a690dd5049e0938c4a83433d640008f5a8337393c3fb8e50804f312c09180270251065e6de8dbf0dfa313a053c711014e31420c8ce4102ae390a0c7ce5f1cc2060e4018c51030631620c4ce4f194639420bdce7b1cfa05de0d98823189905c6736815d1cdd04367168e2b193a3802081ce150206385a005c00b1c4e385470b816f001606340cc8e27021a375c6f38df90016066404a8e27021a38a47068e0f1c0237d46f281a11ba905be6f58c991bd9043670b8e151b9a32346e7400b834e04340cc8de9031a376c0cb8dcb032636ec0bb817102f606240c7816f0016447c88e8d4a8017002c6ac416f82de359a0c7c18f1ae106260c48d7e82f705ec6c7417182e2367a0bbc1911b5904360cc818d012a064c0ca8dfd1bfe37ac6f68de71bae37646e68dcf1b8e36d46d3810d030e05dc6c38d891b0635dc04d8d74821b365c6c88d93021a066a0d3c199031a02547088e131c02067c6fc8de71bb206866e28dbd190e36fa0cfce011bd632546f6419d833a35cc0a98d74833b05dc6bb419b8f36312a0cccddd02b2377a0c6c095032e372204ac199033606340c381771b32366c6c98d871b12360c6bb80951ae9066e0ca8da88333064c6db4197832e06540c88daa832f064c6dc41959b42000c6d141939b5e05546d8419182e206346ce417182f605c46c6417b831205ec6be4189831e06246b7418f831e064488e911b1a9106460058d56831f05bc6b2418d82e2061c6c5417182f605c46bd417b831205ec6b641898312063488d91191a8d06360058d54831305bc6b1418782e205dc6bc417182f605c46b5417b82f6061c88c91171a89061e0058d5282f705bc6b0417782e235a40bb817b222a444c6a0417b8016353a0bbc16f1ab905c60b88177222e44546a14177801635420b8cd5f02df311c6ad400b98863532004c00919e2002a0b6c00919de002a0b5c00919da002a0b4c00919d6002a0b3c00919be002a003c009197a002a002c00518ee001a0aec00518ea001a0acc00518e6001a001c00518e2001a000c00118de000a0abc00118da000a0aac00118d6000a0a9c00118d2000a0a8cc49188a318a0a7cc47188631820a6cc451892317a0a5cc43188e31720a4cc370015051e60e800a827f2754003413d93a2001a095c9cd000d04864e58006823f2714003411d9322000a08dc98f0005045e4c680028227262c00141119312000a083c9810015041640780068203201c00340ff8fc6000a07bc7e1000503ce3ef800281e31f7400140ef8fb2000a06ec725000d0366391800681af1c8400340cf8e3e001a061c71d000d02fe38d8006817b1c6400340bb8e2e001a05cc715000d02de3898006816b1b6400340b38dae001a058c6d5000d02be3698006815b1b3c00340ab8d9a001a054c6c9000d02863478002813b1a34001409b8d16000a04ac6890005024e00386870009022e00386850009021600386830009020e0038681000901fe003867d000901f6001867b000101ee0018679000101e60018677000101de0018675000101d60018671000101ce004866b001501c60048669001501be0048667001501b60048665001501ae330800880d3197400440678c520022032c625001101862e1800880bb1704004405b8b7e002202bc4ad00110156255800880a712a40044051894e0022021c321000900ee167800880730b3400440378326001201ac191000900c60a88000805f052c000402d80f60012015c075000900a60388004804f01bc002402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6c40e740e798b2184c1be40018002039a0adc15702c2056a1a7cc4d11360d3a22ecc5b0bf217b222dcc5b075e17e42f6427784ee316a194c15306510916299824485c3000417482e088b3055c0db817d02b506a60d48c4c8587078416143c598b60f1410d4419882e332420c44578e9a22fc0d344538836322c20a44518f0634043c4444d95fe343c583444b851e32b41494447989e23b468188ea888b316c2f644438bd6316a220c5e318b510fe2f68c5a887b147c62c443b9222314221cc8e9189d10d64738c4e8867242c6284007800e261a217c863189910ae000899282db05b432c442982b21c9a213ca9118a910965468c54830b060c0c2442380020b8220fca8f18a9107600186da881b287462944079436314a201c15702b505560ae8818810f0554043436586ca314a200c15300650d8e1b18c5287ff14a462c43fd8a4e31621fdc52518b1076e0ed8c4c8103000c04041dd83ba31320efc1df18990fd60ab87e4849f093c628425184a231421b6c36d18a50fce42f8c4c87e3216462643ef90c231321f6ca1318a50fae42d8c4c87d3285462943e582da30e21f1ca1918a500260048c3e87c323946274125824a312a091c12318950f7e2f28c5a87bb055437543db8f52312a1dfc7ab189507be3d68c4a83af002433141958a6e14f4632404d989a20845e9885e809701340258c530d563132064c1ef019238d40868e2b1c5a38dc3df8c4b1c2e386c70281951bd603846f6416f9bd61d2c6f640c9877e075c70b8e1502de075c70a83bf019206547038def03aa0d540cb81cd033a0dbc0e38d8118fa360a0b7ce011c0a05bc0ca40c99bd603246f643d985660a620ecc1d918990f5e58a873b03810f564a186fb0f090f46757889f1d610f3e0048662825304a462543cb82a6277c360869087932b2c5688c6686df0dbc6ca41d783ae387a1adc35b21c90f1e1ad90e2877f075c7104197832e37021aac3551ba10b0662880a30582092a1ddcc4f0df20eb21d8ca1718a50eb6627891b11d10eae2d5859918c90e567e583951f990e9e0ac86f915aa1c9a1d2cf03123e3c121d0d01d1586407a1cec8ad045205441cdc005029d0e5e79f81e11e790e367888f131e063c1477b8cb91ddd0e2e7e58a411f990e165668c6687072424628436986d2314a1c0c5a318b10df618c852886f7314c1b68c7b06d10d2611c834902a10dd606f829886e72afc55d8c6686e3299411bc23718b50bc6178853109f90bd617a82bf8bf213e215bc69d1429079e413882d0299078615b82bf18a225ec62541cf853e0a3a0cfc29f051d066641d883d029906462918c58831f16bc182418d82a61a420c4c837106205320b8cc4f11da345c474410394d2299c0a640fd9f960e6c7e64095960234ec57e400b83120dc40b8818f032639740c881e1039e002c04a818d033238f47158e3f1bd6067c07e8ded1c5a1d446df40fd9b8a37640818ded1bd638b47158dcd1b9e03f43c68c4a8207379c6ea8de51bf638340818e22839f073c6fa81e7021a38220f0c1e7021a07847068e25001638fa1b8c17b1d0d062674d8e9906e23a240c48e8a86e3064c72c81fb040e07c60bd8e84832707c41b881d71c4a064c0f08e0e86e338ec0eb8e1f1c2a385c71c8e2d193e38aa0ebc1931c1638240cf8195830e37c20c9c187039e37da0c3c1d706e20dcc0c9819506de061a1b9c1971b850dc61aa8dd286df36443628d9286d73d2c0038f4c86cf3e140028f8686c33e4c4fc8f9486bf0d7c62590590932415a1afd057168a41621aed0c305b643121adcc5b21c217ec86f4359a20205b488141e5a212002488541e1839e37ec0f28355031a375a0e7c1e106b2065c0e7435986aa37521abcf7918b20c6c7bb424b849631421aacdcd014a373a1a9ce2b1c5a1f443e6815086a33f147ec8fdb1f963f347df8cd11f6d09ae62986a5163609aa1a3c15102b2053a073c311068e0b82011c02301cd0d3e34f88628693268450e43419236246411c432d945628d435c832d02a22914633432d94860cb219dc8eb189d0cc63fa88ea865f42a42a390aa865b29240a8432b979a2eea194c72b0d321a42193cc4b05fe1ca4395814c864b0e9c5208c528647315437b872b151a04440a640b5911e040405a8150817b312c05e80d90f550c865448c54863f238c627410191160404447431d87520e7c0a7431792e620044454309a03a407c1538ad318a90c1e5db8d1f177d010e2088043082d0c1618c851e86072d4c5aa814c8603217462642ff98961eb405c82fd8f72054217bc17f04950bce4f689f302990bbe2988533029d0bb606580cd02950bae52b8a5d02a102e662587ad01721ea2172ca8b18a90b8e113841305bf2b3c56a815085bb2c146888b0685b716245ea8c52848b058c12242d98a66058c27e42d78a66058c27f42d58572069414842d38a5232942914277875e09da168c9e102990b3e4498cf911210b361e283bd0e5e0aba165ceb51d950b1e5498c54858b035c061877e856b15346324169a1a205a4869412d98960acc09642af93b62c12153d01d084e407a14bc12d18950a2e0a889a11525049e4b98977024d0a261d785e8814f20845dd40a5814a029c62542859fde4012141c1130299059e832816720cd09f6875827c850333542f5427f922631420b5c16b21e909f60b590f284f3)) (q (ReplayFast.packedGroup 6 0x6a21a2c34b068a052a2baca2f1a5628c22b9c7e9029915be14f81a50521155662789190aa915b675788a51d6115ae62c909904de131485090b10a51159e7b382fb1ed114be7b382f91ed1149e29785268a7712f424084bf207e1304106853a8a8f245c2a345538aa631622b2c151069226842afccf7080d15763618c4a8ab702f420f45578fea3132198c29f189a0a941988c4e8aab313c152829f06761fbc6264553862a0b4a2a6c9b71571151e48e8c66816b405481540898112021a055c08300fe02ac05a41bd857206f414643f1989a14f41f8454585660a3202dc05b18c9150e11c81510a8326dc51a404d809a14f668983008a77131483f85290a6f423c295d0a1216114a6245848902d60f1c0f8827d040d149e2968c6485ab0a7c16a452592360542291c2b31895148640d881f0299147e7708ef687e30fc41f982a502ee0a4228ec5191a56146e35d8bed14610f8e1d88d2507c5146635d8bed145d145e3f783e08a2b26dc0a8451398962d0c625870f0d860f6a285c28d19560a4a21dcc510ffe246421d450987d202bc206428b98aa08bc11386f90515141e35087b90f0d141611381511342109a27fcc55134e300c17244f7964a1a9427ac6fb12a21e02278c8211072073c62642c1928e13920c0cc510c42060416044ef980e17fc62a44eb98aa1be426844e98882186462844e798a615e4024836489cb207449d44df8e061edc3da44dd8d3606320d6c1ad0295136e5158a2f023e02d226bc69d0319135641a8bed1769134e62a86f31806134662a89a708fd0d061a08239099f1fcc21a43498692314a266cc550df210e406e841e8933034424c42498492316a24fc5f90bdd1266158829f034a0a62169c2d318b1121e4dc842a8907120c58b847318a9120e58e8c5285f30be44d48c52890340ac81682a720223fcc7fe447f98aa2c44172447d98b218840bf843c88ef31640a782ef02ea0fea105d079209a082a23ad023206d11be1ab901288db3fe4809446b9ff24032234cfd11fcd119e0e68fba87533e9c7dd436b9f4e3f021b0c36b06c10e767848f1c872f3c24791436f9dba3bca1b3cedd1df107f60fe8eca86bf3a3c753417b82f63a821aece8f1d410d6e1ae835b090e41ea1aec35f21110d6e1ad820b0906413a1adc35b090240e21adc35b08fe40921adc35708fa403a1abc35708ee3fea1abc20908ea3fa2104c1f5072e3f4a0fac1cd06ce3ef20e6c357039a07d41048f6e86af0d5c7d441cd86b607342378f3486b70c9c2368f1e864f0c8c2358f0a86470c8c2348ef486470c8c2338ede864707f41b78ecc85ff022c04280bd18960bfc3948327022e0c8a0fec1f303fa3ada0f9c17b03e63a8a0bdc1e902f63a42019c00f001a054c02f823f00650d1e1d48a4714a20e7c1a34359914a08841ce40eb893e03aa118c5b90461061e0c38498833b061c70d819d06ba38ca0f4c18703d20d6470e416982d20d6a245c48b06b5132e85390b68993429485b44c7a14e42d2262d0a52169130e84090948983420484944bfa086083a25ed01b206112ee80c90308973406c81744b7a03240ba25acfef200d12ce7f8900489633f1c7ee44af9f923f72256cfc91fbd12ae1028fb283433ca40d044a99e560682253cf011e29129677f8f1489473c0478b44a19da63ba224eced51dd5002e0058ec28937002c76044999c3607a20c3c499030e37ca24ccdef1c0d079687c81e4840f43dc0f241fba1f243f20f8d0f721f903260648eaa838f0324754400b8192002c7564193838e3a4a064c49903e2081c0fd80c90326396a24cc1c71d2d123e0e38e9483cb43ec0f2416ba1da05aa1add0dd06b50f1e86d83c682d343040b4448ba17e05a21aad0bd06a9122685d835486bf121c83b420fa0aa083a106d0530419059e828816706be417a0b3c16720d9121e241848720960d7c82d448782ce41a2241d0350903408423fd00b08fb3fdc23bcfe508eb3f3c1cbcfb906cf0d5c7d242059eea0812101cf73040507e67b881f886c33db40fa435784120d841b38f6b06ae3dea1b3c3671f110d861b08f9683433cec0d041eb9e7207aa0eacf3703a90dae79981cc841311bc104836b1e620e5c7a0436b86d63d3a237cf1b08db3c1c235cef108d33b6c233cec906df3acc0fece9f03e705ec74641e99c6206720bdc35d02f607f40f98e531c5e07a20bdc17b1cfd0d7670c83599bde380a0cbcd83032d08466c0819683cb08440f28359220d07960f2910e842308441ae835922090d760f2910c82d305a4867835d219105a60b490d686ab0d54866835d218d0d560b490d4841f083c1af9062841f059c838420d841a0d7c830420d82ce41ba105c20b06be4172105c16720d50816102820b06ae3e0a105c3671f2108161b08f9e8407080c10283571f0108161b38f8e84070d847ce41f983f2080c1ab8f7e84070d9c7c641f986c23e6a0fac1f503f20d5c7be41f986ce3e2a0fac3611f3106860d081f5072e3d220fac36b1ead07ae10781eb072e3d1a0f5c36b1ea9075610681d5072e3d120eac36b1ea5073610581cd072e3d0a0e6c36b1ea1071e0e382050192395c0fc41c782f63a0a0cec19d040607d40f58e54833b05ec740419783aa0d540cb81cd033a071c1b74463968a1264625421998b6184c10c445f98b6186410c4385a03a407c184838486fb) (ReplayFast.packedGroup 6 0x7f60f981fd0596085474e4297989604a464182968be7409c0b3c5f32076059a32dc40b201119663c28cf30f0d168e44d85a28caf231c462814c827738b4715813b0bae312a321c9ef167a2bf20e0c64703822c44321462993de18a232ac26f18b10c967e583251f99194e5138fb68ca30c0c4cf842a8c9f3f347e583a30c9b0e2c62944759f9633447e6420b88ea082a325c4052011191e53586468c930254323c3af18a919164fa81988c870ebc62a42d193ce0b42320cc5b07be335c221463f967a18f63618a2e8a832cd42a0458398962cf41ed4533967a2c5458444ef89de313a0bccc590a6605e42c1463b8e7a37b40868e171c2a175c0628e0103d118e662582b302510b9e39a86ef11720b9a31bc1ab035e052a31ac189176918ce691831e8c630ebc62a8a6b07ad18be6288eed074a3bdc78645d3989a1a942e9460598b216841fd8cc90c0918b6244853785f614da315cb3d189500b639e802c8c532c1c6868afc899f133c62a4625912e1ffc44943b794da29bc0a642e794de1c341ee4195876e0b9c1998312801b07140068343007e189209ac135026e065410f438d9e260e347768ef68c4f0a54649828c8c4b052c1768400831b1b0440f86990319187e2318b3d004d0f2e40f83ca865f2c5457f42f798a2188417b42b5a15242ac19782b48c3b3c0c2f38f0482cb05943fb8c4c8c3740ac858903f2142083430bc2fb211d183e18c84528c1b05fc2c146078dee0542302cc590b420ff2301c74f0e9a0532300c123192204922ffc31b08a517f64a186fb0f0114260018431029d10f60be843c805b2c6c57f402b805a00ac0ee40438bfa009c021814e881b3edc7ea8fd707163e8c1d4413d881a142409e81508bfb312c09880990251166e4b3859a8453316c10d42219d5e3ac41108229029d179624a80a308210bf63db82fc8bab060c0c845cf826a04dc632417582ea100a1f5cc4d0fea2f341f5456b98b617e42f2452982ba0542108c2112146132c2ea85288abf08442e790731fb63fb47ea855e8a7708442e790730a750d6e108856a8337084429441978b9e41cc0cd81970a5e0d6c84d44bf8b9e12fa105d0730b9e082a2fdc19b20e6173c0cb852f06b6427a0b3c5cf02cd123e0cd848e86c314bc1b041cd833614bc0cb81cd1f8107e629781f8840714bc10144ab8a5e12aa0e3c19b038d064e0cd81928193066c0644357832e14bc0cd8357201907d60cd852f032e07d2233c197033614bc23343238336065c1914209832e066c29782091fcd05ee0cb819b02f50c9e0cb819b064e3c720fec19b032e07f20f9c19b032e07ca0f4c19b032e07a2086c19b032e0432250c00b09411276005849c88df066c297819708dd122e108848a82d308440b4435584220d52244c2110911130e83984c2898341cc260420d8b9e0832107c5cf208a083a2f9d07320f90bee839907e85f30be417d8c548bdb06dc0dd814a8bd71cac41b818c8bd3070c0e2814a8bbb0e3476b8ee0869f31341a7869f113617722f3c929124e05422f0c96f106a24ea18dc31b18b1177e2128d25083d10be626842f0bbb345418045db9f960d1c7e644cf962a133a2ecc1ab039d175e71687bf1c55067662a8ff5054e06722ead0b3213242722e9c95107d5174615980c505250e4658a873915fd0e3e1c7839118c9173659a8b08893701242c381e288670e547df8fa11f550e0e2198d230705002e0cd849b0ba23a742b385cd001517460e3800a8acf0854744419b9c9e39442b3819b189d159e0b28c4c84232fb486541978ace065c35382108acf31342b381970d5208422b3cc530422013c0cb452f8a5e31542b345cfa09211cc82345cd83260322282c50518a9172e3a0870907b915be06282b90add16ee06281af0b7517260d885c78b3e15a22e2cb3d0b69135e3a286bd09ad170e62c83190b3e10f201ec1af0079063e0c78c588b83316c309824885ab031416a451b947e146a2dfc14d031216fa20dc4631672106a2dfc7450d7a0632210c30f0842114a069c0d301a22bfa2dec7410e8a0532026cc4d1136208402645bb80be00f22dccbed145500f601e84008b6f315417c84cf8df60b9219dc33b19fe133a2dacbed0d86062426d45b38b4215a2267cc4f1232133a19dcc4f12321fcc19d424d989a2f643fa824c8763314c5ea83b08b632fb43618a2a8b5b0ec409083e88b57313441080d6820b0f8408284388a2f313c4a8851686270c4c21144738b562cac2398c528b572ca462a40af816602bc3bf426998961c3c134455b816e156a2d4c8970ffe06ca2b2cc53047215922afcfeb0a77400c80a853a877f060c0d943998abe10321c0c381145d061e1cc814e81af313444b87ef035233dc21740bb816e061c05d80d7077d168e44b81508b37226444740bfa16242cc1379097213902de05f80b7077d166684e90ac8b2f313c48d86f9030d1656627894b122e111a0cecffd2022409a0c3cc4f086a344c21c410d830e04340ce4557853e155c62745919f563efa2c7ceaf11623ac210aceaf042a3ac22c6d01d086e407a2c4ca3f0a3916160c1858398b2064466383fc8b03422c84e457f9896028c091457d8a7a0fca2bdc1f1040d149e75788ad1d610b7e76c8ee081bb407416f901e81870374061841e819f0b1c06782e4855b0ab415e85268aef0a9414f8c4d17a6))) (q (q (ReplayFast.packedGroup 6 0x5ee070817a864f0384762832683e703840f9410d81c20432165cec50595128676284a080173b140058ed31dd511be34c8ec501c2130c237416b8e3a05aa13ec71d04f91d0634c8fea8e7f3b1476847219d8a3b3a354c6991fd914162e38c5888e71414629847306d9141659286a90f0113a659284fe89cf27bc2734199989e1c840cc872114d608a20cccc5114d613a44a18a6914ce06644b4806682e305c428246fd879a15aa090c0af044e054409084268da71404286843e8aeb041409584cd0dfa08e435086d30ae91bf6082822e88e711cc37e45259232149239ecb15185a1cec57f4033808200ca39bc47306c91cce0b084028a0b10e422384ef0a091c862e68c5b18b21c841de84408b9b30b41eb44e7962a30b439d85cc80cf30b439d893a80b713f402d84f900ce13f2104cc5308ca139a0facec50d3203840fa84690e3e0822398c6c30172136a395c6c317da223a394c39703a9124e626804909251c9e2318b390825124e62681610463161c0ec422d846208b20ebc49303ad1c9635181508e47269c37347218c26316a38fc4751f6d1c7662c90e70c4643a224ecec51da212721c6cefd07191c6e3c28cf50f111c6648f826118a11c5e3098c5884b302b412c471587c2096421c471398aa297c58a841e8bbb31447778efb0bb91c4662d83bd0c321102386c61721411c2e4f589f1029908d662d861904ed06d611a82c6835b06d40d6470990420d1a382c39d06c11c06353804f18991bfe15980d50a151bf602787808def1ce44f8818c8deb03841e88c4d044204ec0fe46f19e060974782442b8566037c28543b7856606c414f80c5053107a60a683b7085505be0f480e19bd637b40b780e118951ade7718ef70d6d0a2630c82888ddb040c22646b381461aca375c20d1f851ba645e88bf02990c8662a83211a7610920f4c1e9021a175c70b46e798aa2c4416344d798b6191c2b58c55189e22dc081443d93ce135a1a3cbbd1a6e2eea136c34704d9077662c8319087900a6023802903b919663c387850cb2013c33b81d88a5310c4567852889bb1b0439c84dc863b3f2c18e8fcc8dcb19e458d802d1612037c31546e39fb20d447e58fcd0d723eac523861d0dc307547868f208dbf3f2c36ec6751f99190e2de86428db702640a746d9962a1b62344c36b0d010eb61d686888db31bec54a417f82fe056a0eac4c303a90d86261836083d7130c0f544a9898612a20d0c4c3034107d626181f488cf130c23342098986082236bc5f90a0114ce39785328a5314a40a743818b3e0e0236ac5710ad11b4e21c83e10efe02a412c4415882e1054231831b146917de59e84da82db17dc0b646d1862a316231acc4b014618e229bcbed0c690ece1d98a6b18a912ce7d58fc506a212b47f684b3200212dc80a84bf20561314333853703351b3e396894312751b3603e80790d861a1a32fcb550cbd0b7e788838d074a0b7a365c58d01ba000c17743bf877e100a364cc5304720d2435183e28c671aec319465798a225a432b814d100209fa363ceaf11663ac235ccfcb14a23f3235bcf0f1dae0dba289c51312e6312a35ac9f10d8228aa0c3cb1113b60b7207ecfcb1f9a03f40c3450589f205960b28c4e8107020c04585048c0f2c44157424f8d76226c447424b8c0e315201acc510566093c01a824a87b71c2c1ed46078c0e08ba359c2b304950abe59a82ae85d73f2c1758fcc82ab1fbc48c889702a91ac6055851c837327bc0dc46af98b6190462784ef0bf2133a356c7cf0d421dfa261cf2f0cee3cb2064c4c301921aac75240c981923af2355ceaf1d6232c474e46999fc63f841d98a6b18a9069e39a81a68d2f34dc581469598ce24745fd84388d272efc68e8bb48d2340ac33386168d1f3a2c1af8c4d1d723aec10a8e9d06b91a3662a8b17083d0cbe081832e8d170ebc323832f18a90eee1dd8689820a0542343c18911151a16813902907424024235426397da098a1f7cc4d112e1fc41f7432980ee0ca2341c6f70f6e1e1a134cc4b168609a2194c1e706511a067ea8395081914be1478c970529129e62c8613031d128e25384a31e063c1477d8eef19723bb2260c02d05190d066258e1502de043217dc341189d083e10782fa83f3083c26041d583aa07e20e3c1c71d79130e0648ebe85f70bec261420585f64242101c2030a5e08147da467f84063ec2106c2031f5d0396820820c81c7038c072467d854e315406e88ab114e0e1233dc0e10e62312a33cc0e10e96312a33bc959189d19ae07087491895198e18186628ca301ec32844cd899a313a318cb250cd5155e1de863089af207c26b42a5853e0a942ab83ee86770cec62744f1906a13c2274cc5b116a13a233aca47063a294429443cb8d3a0f2a2efc5df18a900f6066803c87bb22e4376870107b90f8e1f18c5286bf123c1af4673962a1cbc58140979896025c094421384263142338c1e105660e0e1c18c508cdf27dc4fa814c8b5b2f4c2d6466d80ba3192335c6fb0cd3269c6018a948ccf40fc10646658d86222a031c0630801198e0a68189100222dc32f40e581ca052a330c6a50d4e0d9232fc7ed07e917ae35e85ea8b6b16c44dc85b48c67226c44842138566084a1f2cc0107c91246627863307c11156248845481ab035406d814a8cbb0c0c18344bf897e1302327cfa31f550c96327832518c9) (ReplayFast.packedGroup 6 0x5bc37d84a102e2123c24d80c90a0613e439f832507c2041477284a3034212ac01d8c5b077a11043098c58807740cc58a822d009e07240e9878104aa1dfc1628eaf1d161a3c39c8c4b1c2e1c840de85451dc23a746288eed071a18bc1ae83a51e4a3c8416581eb03aa0dbc1068fab073a12bc1a883610d520dac25a8fd50e82400c0238ed702de0d74165836f073a0d8419290d918b62fbc02e838f18ca3edc4f783a300ae05141d4901d1c5611a425c8fff202e11bc81590270cce059c10782050076402432083570bf2082c7f9908d214602fc2fd84cb02d205ac2bd827d078e0d548579099032d011e1b686fd1fe63ff480b84bd008e15642b0856317de297c1178121015202c44478bb30a0a1472023d00920221204333820f008e016c3f68b7302061aba023c05500a238ac80e81f5204e11ac0b3820b040a423485180bf099605a40b5857b04fa0f1c1aa8c590b3e09bc7db85fb215900ee28e85410e29008e33d800118a606642ac8563162a011c011829b052a00ec3208c4f09de1bec0f1816502c20f844a881db0082086462c404798b601ac0348627052a11042218c4f0cee29ac27785f90df61e143c08171025609641f0402380a618ec33d85590ac2008c0b28c4f0df60bf47d181991e32123c064849d0e7e3b5c77284a3034212ac62786fb02c205948198b150002314c86c8c5b0ab215842b1852f189638542eb80652012190427785f10bf217d427984e1086a0f847f98325210a42a44a88e8b0d1e1c84770838d1e4a07ac10684af050a011c02e80e318c9011e1b4837b009e0104700878708be086407087b918a23bb43179097074a24641b78f21073a03740ea8361096e3eac25f835106d613143548fd520021d0480a8ffd090205ca011cb150cf6314c2ac85610a06008c33b82a1053e313c37d87810e0208b2011c5590a06014c58a867b18a6316c0cc85610ac614bc14a8c4b0c82313c27785f90bea1bec0f1806103da3194071836906f6011c020865901d20b0c16480eb0046004c10c8c5882e7404433390270c2e059c850908b216242740b490ad02d60d542bd8163878e09f2071cbef071e0e8c4f7863e80cb1a6469b820880a7314c62d85590ac22fbc22780df08920f7c2208c4b06da17c42fa806900ba0e3c4f78c65074618fa000c1990ab215842b18173189e1bec24d8173189e1bec0b0816518a606642ac856300020a6c14a803b0552314432084ef092225440ed804104323162000c67b162a05cc62786fb02c605840b28c5b0ab21584000867703960a8414f82670f0a1e041b28369015a1bf4224805300ba11e423d818b00ca31942d3859d00d20614220821d14d6124418f812b0bce0942000cfa303323c640b98ed7094218ec24780c90e7e3b9425181a1095619ec58a8c4f0df6058462990d918b615642b085630a5e0a546258e1500d6175c00081990ac614bc6258b1502e6058452f81d10ac2113c0718441081e108a0e8c6991a6e1c72000d0090c8213cc2f885f90bea13848428ff3064a42a400090330b4a0da41bd8047009e010423981d11c021e1c341845f04322334745868f0f723bb484b8f0501c21c8477d8ee306de3c44317839d072e3c941b081d503d619fc7d584af06a20dac14286a91faa40043a090151ffa12f42409011097e199c2628617214242c40b4816b0af609f41e38355215a42740ef908a89370594285828f00d600e417ec67703960a84032822d86ca0da4029866c84132c5452f871c80cb313c62d85f10c16110c62880650922300c28041df82ce409c80e901f0b1a14a2000cc530ab215845f7844f01c61124211800106da27bc18d805d167a31941d18a3482e7316c32085f90ab2066462784f90df6314c2b08563162a08b458a8c5b0c8217d42ac8503189e1bec62985610cf605cc33b829b053e1e04380836506d2014c02e8c650b3a31620b9c67b162a316c32085f90ab2140c0cc8c4f09f21bec62985610ac62fbc297829518960784035817300d6316c32085f50ab2140c62985610ac62fbc1048711089231441b68365116e22e402e804f0cde13d40ef803b071e31941d1863e82e7078c030803b03da16941b4837b008e013c020865901d2314445b88b90cde17ac081832f02562c145d88172845b073c147867705fa158c14786770a1600e403581cf18b619042fa85f90ab2140c629856100ba31940298365009e01043c082550e72312c2a28c510922135c1728b730e2e13f42208c59045a085a17ec369009e010423982550e72312c2a28c510922135c1728b730e2e13f422082170806144462c422d8a22056a0b9c2fd0f2a0402074cc4b0cf60f1422f812b0026100c0b982fd0046229411680e883c7126c0ef81e30d4e13d22d2c05d18b619042fa8bef071e31941d189ef167a28bc58286bf078a135c628450398b617c4281806508850e3e2d2838e8c17316c2f8860b088513e62778c0309f11c7639786f596722c1234cca5f167219ca259cec50de90d6e34c871d096507f638e820506b5038676280e103f9084638e82108abf1a6438e855e8a771c7429d44c38e3a0d6a0cdc71d0335065e34c80e11d8a130c0cb45fb8d323b1407084c30bf511a634c8468839b3b1407084c3039912d634c84b4850b1a6414243578d32038476284c306ad119e0708ec508cd0c8e0708ec50645)) (q (ReplayFast.packedGroup 6 0x3bb2206c677092108b639a873904590de67008e8b06f20b2c00284b287d73a2c62683eb081a0d84042808b073a0d4c070836e881b314c7458c4d07d63f541b08fcb1f9a0e7433a836f02760382027cfcb1f9a1ae40274401962a07b21fac217057d0fae7d1868918a502b6056878087cf0d040b782d51c0108c6626829f04610f6e17681ce878f1d0423a840c87772c444f28afe874720043664231989a0124118434b869616ea1cbcf2503d50e3e21b82fc87033ae4390437b977234fc5da4041819a01021bcce011d16313416580e10ada0d4a189c1ab02fd08fe11f8312813f0f0c04f4377813210dc209436d86b23ac21abc6f306ad0c4e10b831302950da67ea874086b70de41bf837a8083314c19c80408097012c02483e8865f1cd419743579172172a04fc09f0821038e59280e285370a6c855419b9f8612b41428fa320123eac1ad8fbf203a407c2af8ad51f963f0c25682851f46314c8048fab06b63efc2c686dd0abd05ce80485db02e63f6425b86a9097e4004262901503350d3e1658ee286932dc45b682e4862f0b2c1b74311a03a407c2c682fc85ff0ea436f846885fb2b5429442f386de1c12166cfd50e823ff2164ceaf1d6208840ac80ea83db1cbc0f642c5a0123bec16f8f2503d6083477b8f0d095e3f0c7908fd903aa1aa47d584b51f7e157a0cdc61b03350b0e79081d485830b2c7718ef6806b028c01a4145828a319215fc31108450aa626286170a56066a14dc54f0aa2053a071c23901c50a56523854080773ffc80886850076409a13ec7ef088d096e051860084ab2cd44f782dc82af30045fd8c6680bb055c625805d0d862d0c1ed41f99a060a2a076c3a908d103a645b88b90299015656085de8003015439d800081573c0c38c8f048003000474481930192127439f8ed71dca128c62786fb00aa19ec626856318b6096c2ac8bef1e32068462c859f0b423edc74e83d110423a9475c87211dc20e3479281eb040603a462c85a10b3e313c37d80550cf60004626856318b6096c2ac8561162a082452f89ef166a31440768821189e2fbc146805303c21244055862502ca0afc11740e9a01209543098c511dda18bc0d483a51e4242140ea845b0cfe3fcc7e184ad050a1cbc70b810d06ba0b2c1b7839d06c23eb41a88fbf0d5210348008741202a12f424081f918b6184c0d4845b1fe609bc8428c4f21b20a34029844103c212441de862502ca40cc27e90990d9603a212ac67b041103b66268821189e300c1f580ed04aa198213ccc4f12a2145c266815084b3060c12b421b8d663142074c4c501d1077e40083f4831b31344108bcd07dd04561de821a81db313441086fb179a0fbc1a783eb044e1a343304057985a25a449d40558002313402a8951189d015662d805514d611043098c5880ab000462680ed189e1bec0d4827d104227bc13c8b1518b615642b0856317de190427785f9092204ac20f81650fde1fa427e8c590b3e184c288850f0882100c0c683bd042e02c457f8b05051a077c5cc846304b20b8c1dd81510132045445c805701b20bbc2008c53008a01520d4c1a9189d09f62ac85610ac616cc62c427981da00046268c2d12d20b0445a8c4e84a30ef434541a9980603e63fa849081db000462680ed12a2313a076c001189a31441288c5b078a27bc4108b150ab215842b18c4f0df61c4411a861915fe08745cc841f025609640d4815101b21e2c02a866101f203b4147426781be151212ccc4d11361a7c1804255879a0f9c1ef425198a20f144f787110e7908b63318c4e84131cec3978545189507b64f781e3967a2c12056c0ad0f09077e6258b3d0b6209e436182ff09b502ae055851883b720c4400865e83a7316c309844083a3198c36086868397267c5a984868393267c24341998df613a20cbc58d029e062e80e8431203d061652f84e681d33edc7d683511f7e1aa4206900101d105ce80e901f0b1a142406e40eb914a22b40a8405580aa1c6c62940e9a02a1d048158ffd02e50176179805c81c70f8c3508348818705640a8406b93de14ca02ac4510e02015202ec6c3168602e42da40558e361cdc3c240518256030c0a8403988ce11a2000cc5900022c9462d819900aa313c37d8563039e0a3c33b805b0542142c01c806b00a2017453589e50ab22fbc2cf85930c820ebc66b84ef0be2177c09584ff0922319416c8165085a13f42878531017e312c24280e3077615d400186db0825038e45b88b900ad02fe59e82cc80ab014462d805d14d6000402a89e5164a06642b1867b160a313c37d864107820ebc35784ef0256266c05f86770a5e2cf462540bf989e19ec59e8c4b018a035402d878102ae1a840a688b90759014602e800100aa27940cc856318a2316462d8a6b164a18540bf8c4f08861bec2fc80b1039e142c147867700a102c6535867b160a2cf41e080d5189502a64f2883709b901a680e842d203d0186361831680bb316c220861318b1016e39c869b0f01015e26b814d13361aba02acc5918b60ef462d86130881014e277821d0a1a1402028c2b30c2a312c10e8b3d0d86095417289fd0701013e5238150808f297c59a8b048083314c020840106ee0da201dc2a71fe5008e48d89190a8e29140a8400180023e8c62990d903323c642ac85610ac6008c0e7850b051e38040f0806b0072313c76b86770542) (ReplayFast.packedGroup 6 0x3abc1128eb0890f0dac1c5836888ff2c443738d03084d092e042807f04950db61b68eae85eb0bd427c847e852318dc14840eb9d5e03ac758432f82a2089c214407580ea0cba006c011001e0032101c4a9040506860d0820288f712a425541fb834212aa0b5c16b03f507c60b581f088f31aa425a44758d52400a239c6a92001071e0e3873e8193032439f41eb9e4e07aa234cebb0e41119e3118c5884f304ac13c412182423152071c0e318a502fe58d80be889f276c37243618cde16fa1abc44f18a9072653081c8841319e4104402980523132041c09301050ca603a832880ef01dc32841db94d20d5a0cec8b703b506660cc8c54807700ec0ce4033835e00ca0dccc2d03710c9e19383608837152c2a4814e85370a6c854441992d2105645a893a881f3c34394440d989619e4588840796720b121f6c4071a620fb217ec4ef05f9100639a873902990fd62fc864087d72cd431441f983f2020a1c3cb25179e0e1a1b3c2cb06cd0f7659a86b4874718dc0cf439d8566142a1c3c95707c90d0658889e5160d0cee59c85bd05890bee337814d0e722c12162c69716090986347872084733f5c3a0404198b6316402083bd0c261102020c5cd008108460d7845e83e7313414f81ab0925075645a89430e76015e41a80568083010462d41d3868205bc2b78e0083372cf42d84173847218fa052c9730745010662c8041077a074a020cc59189a01042008c4b0566142c06d8219035605fa04fc37f071200f42ec8218808301041c58c59014a09bc8428b111d16064c064849d0e7e3b5c77284a31e3206846278c51074a3bb477d8f111e4a07ac10190332132184c8048c4d217210046258e17021a1a3c3908ee10c5e3c840ea867f095e436422d8ff3050a05cc3098c4d063216bc1bf8387013e3a741fa840f04223e840cd41739f6e3f0c1628fd90abe3e843548fbf0b0e40047d682d9202a0d840b984bd073a15b425f836f0596130c1ae86171d3a199c16a902b1c02065c0f981a79c5a0504715419b8b0e00cc233823e814b2fbc0208c5118b2313c60189e50c261bec0548401033218c40cd8c4b075e336c2ff8651045a198c1ee88b9034e0bec05241fd88b63fca052c0a50829066e18c8b110c2610340cc863118960ebc66d872f08362c12070c4e3088902c62ad8add0171010662c80411f6e02c474581930192127439f8ed71dca128c78c81a1189e31441d28eed1df63c4479281eb04063e8c1068fc3095a314c8199099189a42e42008c4b1c2e0b540868e9d0d1e0d743908ee10c5e3bdc79086e303aa1aa47d584b51f7e038462784010162312c0628b150df627bc3098bef1806116c1a484cf16ca2eec27840e1a10a09bc2c382d901c21d0486c826081c33f5434085db06c215b40cd40b1a13210046258f19189e31441d28ed71dda3e8c700816f0d1e1c847708e170c5e3c840ea8fab1f7e0fac3a089ef17de42e40588c4f18a23c641d28e8b0326032439f8ed71dca3bb477d8f111e4a07ac1068fc302de1a3c3908ee11dee1b8c354849d0946068410184ad096a400c8049015097a12048198667041e100470b8b150df627bc30990b9180643640fe8167007611cc6278c03162a1bec62883a51dda3b5c7458c4d11721cd40d3833b07ba2c14052804f08c611a41d48361073a0dbc0708353134a04ac36c83af19b61062239c45b0692133c5b2899f08dd02c6842826f016111be0c48bba84c3402429d404198b2313402081ab035e0862020cc5904c20102201c495013d0106626829f0082314a130cc590b5e3a747458e0102de0d746268c4f18a23c6476b868f0e423b843178f2103aa0e940c980c90e7e3b947768efb1e223c940f58fa3041a3eac1a886a9093a128c0d0820318a60e5425784b51f8a1bec18c90332132184c80490b921b210046258e17092a027c1bc840306de14441ce821d0a5e110485483610cee0ebc1b58491099e157c130446782b6058428884fc88a327dc4fa8662889f268456786e6865f01e419744478d76224217ec501194213ea108ce8b0326032424e873f1dca128c78c81a11dda3bec62883a51e223c940f58203021a1a3c3908ee10c5e3c840ea867f1f563f1425683510d5212d486c835d0c2640246268e0106f20dbc1ce836106d6111c3a09003202a12f42408667041e1034842845b0c2e3fcc1088ffd211640440b3803b204e407480f858d031608840fa8e2d1c561f440a082fc881b1bec30981990cd20ebc66d860e8807100c1e083330845100e62786fb0c2618dc019823f080608742978165081900ce06d803288932c2c5968b068083161c249804104310a6627785f905c9051615c8298828738ac0a18144888f0e2c7ea44378f9610c2050c14d01421a1a218c695189d10b662d83bd0881103e14f837f0a5e0fd212dc25b18950fd60d581af07ea18da130cb73210909767818f050c3a098412e839a873f27bc1bd4205840a4282144cfcb14963f32100ca47073e0d84164819b862e0e72058ce0102de1a3c3908ee1162a40cc62d8f191d1631340cd8ef706ce3bb41bc861905660d74220850b1d3a02c40d2820102c2100a0cdcfa31d16064c064849d0e7e3b9425181a1095605bc34787211dc20e3479281eb041a3f0c25690d918b6402478686e31e421aa40ea84b50a763eac0cd87411f7e3fcc1f585f90512)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec20b40f9989e254407c436f8df62c543c24363a0122a8c389435b8e5e101a06bcc4d103a035a1a8c46108a90c9e777832683733e840dc430198aa29a426942fb989e1bcc0d4422184420f4462642f58af21722179c6a3085d0bae3528300859725ac20a42c7850a12da15bc92308510a56232823308a9075e0eb813c84ff226c1f9426d98b24264137859884d30e6462942558c2231920eecc590c26170a0ebcc531a7629a408182d1056d050e30881d682830d7c1e883808263316430981dc812f312c0988096827738b471581410276106c0a14253841a12ca029c05318a2313c45a806680a7316462d805314d6184c220405398b2316c24e8c59189a014c2d08041166a2c5403282c5189619e415c850a84033f6423c41fd8e0a0e9462741eb87163e8a0eacb5f07d1014e0298c58839719dc14f86fb00b506e67db838b01d90656228837a8047290c01140fd81fa0564175407f80fe0372029c05318b629ac309844080a7014c62c4161844e22ac1b9405380a6316c24e406792d220d40334009966e302c4ba800880a73164628805303aa313a029ce8b03263a7475280531c0205bc1ae846918a23bb40648ee71df60b7c00584a304aa316c00080651c2e0de435b81eb0406072c6268f19058619fc1298fad06a23f14256847902c2161c6298fa11e32421485c90d920660e84129848708ea12e40dc84bf2056199c30b84c282c309541f58c5b000234dc74581931d3a3a940298e0102de0d742348c511dda03247738efb05be09540328e1706f21adc0f58f19058619fc00584a30406072c84290b921b240cc1d08c4d04a63eb41a88fc5095a11e40b08c531f460dac0fe839506d211d425c81b9032907f66288c4f074a3b5c78c908521b240cc1d08eed1f6e080423a84b9037212fc81586670c2e130a0cac4bf09fd058674581931d3a3a940298e0102de0d742348c511dda03247738efb05be095462d800100ca385c1bc86b703d63c64161867f189a072c1298fad06a2002c25182031f8a12b423c8c4f189642e41348487166a0e2c7d083691f7e3edc0198195189e13e41638161042d06560ca81fd133622dc17d41fd9d16064c74e8ea500a638040b7835d08d23bb412a8c5b0002019470b83790d6e0b0c62681cb04a63eb47df8fb718a2313c17386fb074a3b5c5f78195133626840fe82fb01e213a421a8353123603ac0e64269a10a436481983a108ea12e425f81b92056199c30b84c2832b316c62786fb162a133c14c82f5032a1b4c0b083b9029507f64cd8a0d08dd06e662d81fc80a72fbc0dc8c5b189a000402982db0b0e20d404f8c5283fb405c7fe861303f906e66268c5b00a6161c12a8c5303720a7c14785d9035e086212ac0010081094e77682f318a107962ae8582830f0314129416b82d6079204fc9e5185a2ee2029c05306b600040208505030e06e46268c5900a6027a0dcc0c50819061e62881d5189d014e000804118a214145f781cb189a316416c8c4f1d3a3a2c24d835d1dae064c75284691dc218bc1d28eed01923b9477d8f1103d6002c252820300a6314c024818709ea421481983a11f4608347db8fc3095a3bdc78c86e308f20b0c7d58fbf040211d425c84bf053e06e412a8ff30dae0f4c1e6853101f6087c1344255a06642e48428ffd202e40ac33386170a0106e60e58c59093e072c0008c59189a313c0208c510a0a2fbc16c8e9d1d16126c1ae8ed703263a942348ee10c5e0e9477680c91dca3bec78881eb00161294101805318a601240c3908520660e847d1820d1f6e3f0c2568ef71e321b8c23c82c31f563efc1008475097212fc85c8ff31ffa405c81586670c2e4364261418798a62cd44f78c51106a25a413f825503721ac4241874d0e9e0d8c14a826d0a4a05444dc87070cad014e7db9033030e0e2c78c84b1058619fc7e18fd908f242e428190d9075e3c641c58b1113de3edc6288c4f074a3b5c77683a1217242147f98473097212fc029856d05960dbc3828fad1f7e0da47fe90172056199c30b84c280a71624627828b00a5140e86c8f19071627bc2c48b111f6e314462783a51dae3bb41d090850a061b4c2b685f905963fcc1b784730e0a12e47d684bf1f7e0da47fe90172056199c30b84c28a0b316424e449f8dae143424f4503989e0b1c14585f90da5140686c84c289ff1a4426140679286019a27dcb1503c513d633c80c50a2513a66278919116e1f9c21a427f98a225a445a827e858f13bc3694143828638b202ac6f900a904f6067813d058d039681380e4828b03140a241cb8002072a22ac0c708a910ee33f8fc284ff31443ff891904fd094e33c825283c71cbc0f142538c562c12103c7f304a507c60f8820684033e8c629836904723f2c7e68201075109fe13f8d090875139e31782c289bb22844518c6689af1af418144cb8df21c1c21441c996a607220a2c29f034a051225ec6bb111512d6086835c89673f0c255cfd908e5072e0e58c59093b0ef424e42fb962a0b9c17d449b821a08b60328e168397126c6168d37008231340328b151896072c0238679073a08b462844a9916a1b3a24dc49b00d6312a24ec613088109a662586c312e609a224dc49b030a010224dcc4d0082126c2158c51162a27bc59a81cb045a2c2224dc3eb00810bce6278ed7074a0bca0c3cb35030d124e80b902a844b) (ReplayFast.packedGroup 6 0x1be448d8ac1085104de62786f9035104be1e383688233191c62d41178cf21cec146410f829a1fa40ef410b86d208e438f83a8821303240e38193091e3a740e98e88820f0cfc2b440c783060772061c17f029502661278d190c65022633b89410525021e80e8acd203d012662a8049000101ee0998059025d00160028e8b12a2313a002c193028204340b78e151c021d8c00280c718b601ec6268c4f12860f9c2158e9d18a23a941c08107189a043470a894302de38041a585270ada10ac62880c70ede1dd433b82930bb2046411981e718a6030c044808706da3154045870312360cbc04c4107852a20e45f684668187149c2b6816f1c021dbc3be8775021a38541a28c550132030c52f808280f72544627404985f20b9200ec973021500160028c5a802b06c414740058282043470a8193000a0e047528e9d02de380400a8c4d05aa250c627401592a2313a002c01d00f6050475881071d5e31540b78e010ec61dbc3be8775021a385433b83d10ada149c4578c4d042a012408b849501320ecc1e083c3058a2cfc3d38b2f026e007c0848147021a385459787a7167e05bc700877500920f446268eb11d5e22bc293810718aa1dbc00f800502120db400a8c55189e1c0c29283a6802b1c9c08c810f0522252400a83c9056d051e1b68c5101460b8c20f84290292051c633413787a231347588eaf115e041c62a877d0eea0b24095814918ce2fec627411781f607bc0f68bed022e29a40c485d108ce314204cc10d1c2a05bc700876307a2313404c801f06da04241dc8c5112e6042e3618b3d09bd042618d830b01f727bc0cd4099821a385402483d1189a08841648099011e1254208831918b1023e4f784648093184c62c401d80f605040b78e01021a38540c98677075e313c4a88943189a0f9c0628e9d1d4a0e047578eb100360074112822b047601241d789e50492184c62c404998a611c4024816d011e05bc700810d1c2a042409b810b04aa105a047c0fb011e08842098c588493007400d823b0bfe114c0cd8cc506160dcc110407b828205bc70087790efa0d6c536807b06c229c40328c550cee09244a18c4e849305040b78e01021a38542e88c511002313c62889730e1e0e0c124433b89de107a03dca6f00f601e4086816f1c2e38043be833a88df3a741e88460861b0b7c1cb4015927e25246334011802a004410c42a198b20c3429883d282db0a842c5816c86a312b4257871f1f850d161a2835086bb05bc1ae44678d8625cc59e89ef09be136a124c46704910de61bc8c5488cb066c5f6811f0c7d11867528380806b00d4628445b91f623fc445408d92d21392043c08d010d115e53583bd089911560e181c508bd08ae115889f1899033e067821e88a3314c35285ac826331642d78130886b2fb44f78bb887eb316c309845a82bf0cdc0af43d797da1bdc181824487ab2c5402343ab98b631642fc8378873f2fb41cf439b9df63c421bccc5b0c260ebc22242eb97a60baa183c9e5060d05563ff815486eb316c1d785c086b32fb433240738d8e01ca165cb150df61e2a060cc5b07e603043098c5508822c541d982c48437314430c821a855f0eac62d40c198b6184c0604115822a316a143cb1b055d09ee378839b0c390906592824084e30fd462d417598b6192404a856b18a9057e2b885c681a3057c0ba409d98b6027462a8c4f00ce31442fc83af0c3217ba04ecc4f013a019c628409d850e09ec138809d18960dd461683c507ad027662d809d082a10b204ec0d10cd602740688c2d162a19ac1e28673089a27dc4fa82cb185a0f143398b150cd61e641ea8c4e8597313c4a1836f0dd224ec3c884570c8902766288c4f185a2c544a185fd0596076c04e883b06f1034606880c5189607be61689ef062904d609a85390a7e173a05cceb11d5e3c0c78280ab12520d62059c0b903de02cc0a841df8a42077a217c705000702ac001442198b2167c07342bf85d20afa1d5c6130bc5093662586c30179053e62686a50499000e1d2861d18a2000c378814e82873134392841a8187149411384cb02a1018e066803f00c501ce2c780c3044101c603980710756050a053c58705b6029c62641e9829a26e40f4441b989a20842d1857c84b70acc12d44158c263162209c613075e1082206c4ef087d0f3e24b83ce880f052c39941b3913e06ca0bccc590c2a05e2152cbcd05490ed631b81ce839327b40e44351876a0d4212ac60904a90b5e18c82d686cb1a3417c8364866b1fc45c88b8082471b14361852302450a5633b8943051d071e0e38eaf0192064c7458e89195e3ac20ebc1d718a9079e19a829480c7004403141cb9622072a03ec07d03cd0fee5f6870880ab015462a43f3893a316a033c8b500cd061e0688186865725ac254424b8116092a140c72318a9030662d828108810226060808882830504130401b8036005c110401d8042007411042d78c42104a0fbc18303ee2242122c8210655057623f8c54819f057412282d702a213bc06743e98cee251c14943d398b20ffc65383fa83cf31340f38bd30fd2174a18ac747167a0252170c31505c10c1e5e5830682e7276c0b943cd98b218543064247966a091a048d02902cd02260488088877318642f2439998a6276c36443798cde1bb2031c5ed00c50b7e77085dd1dfa0b7a148c29f05210dce00e80170132)) (q (ReplayFast.packedGroup 6 0x316430984430262116401784e10c0a0fea098cc5900220f0c2f6841907f60f9405f8c5281cf051c1ed4077863a3c6416a8c591dae03240ef839704de42141de9033213210640868ee109ce0194124406388620f0c13b8a6b18b2004469b842918062f3403b81310b5e018c6298b11134e039c19a813c80ef106459e827718061fd418e8c59002210c41e185ed14d6076c69b8c291846184c22184f309c6116416982ed042e0c6c225832702a601dc09b80e9029a0cc42aa8595047a24741fe832c886331643098440885331641fa427798aa3164309827685ab064c0fe8e8905aa385220ed0b90911105e8588354882312dc20b440786aa101a143c72f050d101e0b4841087fb060c5f783fc87cb168411186d4836f06dc313425b9626254c1f2424988763eac12d8fbf097e0da42628249080d09f648c827c88330c7462582b908320f041e185ed0c4d106662c86130881095610082550716193a207c1750be6103a20bc4bf04c2131405a8406873f20841cf441397a6106a207c205081d10460b181f0855312dc05a84bf0551103e858840f03e1101e0ba8667080e07c2207c48902c5101e3168162880713241f7826f212d0fb684583ec83d73edc25881eb04190fbe30b84c687db185c85143e7a02e40b21e9d01509750ea680a902c842b0854252400b801612920bad0d9091505a686c816882c743640b1416195760582049c09302e90e664f5839886e70ea4627406f86e6316a036c06f00d90f3e0d5873284c309840b342eb85d631321e3c5970ac90ece14284b887332cd44dc8a36867f314c5e9833e84a73e846298fb70716094a19fcc5316220e62199c33f0e090c2662d83af08b9097651c89b3146105ee370817b034e0f1c12e4249a0120922153c4ed087d092624082492029096e80484bb096e40541538ff307010926124833304b5021e184808707650f1e71687d11c550c76616831d18b618642ab8440877320d45f6837a84eb20d413a43b389ba19f218ecc2d18a2250c39d812e82cf3edc21d8166825f20d420c40399f5a3efc097402183d600e200fc021003e0c7200cc08b0126013a00bc01700320c720b3c4ab03d60e0201dc03b02cd0aa633390d905510ea649387ef063d0e9e10e822e87370d9c119410b82163ff2186cea5061905b65e2816c84c310ec13040ab8dc202ac11943819f560ce21bcc34f06cd0dae1b5810a86e7184c21f433984760ce2197c317065d0d8662d8613087d0d7e111856884c312ac2198260809b1a8c02642f3989a2f641f785a305e605421adc1df1db20b7a11ccfab04710d462778c0306f1035e626894101ad0d367d6836a869729ac22041078af2041a01dd00900750c7618e864c84ab08041998254868b05bc2378e8a85173a74145433f80e60c5a19cc4ab04c20cce38f8fbe80c7018c0a540279896028c01341bf9896017c0df432f881e1642194c1510b461a7c05787d108390c9e33b8941051d0b4662982d103ce0532185c32718b20c64185859f0c42110c26c8328864f316418c859f069a0c9a195cb1b0e390ca622a8568864f11f422f432382320aba0b7c16f070211a4355835c84673b5c62786e104660e947778316861b0e042b3810c861731642cf83d2860b315460184248587184c18c840282c32afc26e8160857f0f242d1414f92a2053a011c0230a490ade62786fb180603e2148c9ef0b710436086838108d21aac25a428b83fa3a94234846f1d1612d2046c4a1011902e610a82250946077c05c427b842a089425185dd017109867ed847284b73f6c23a42559fb611e2124cfd908e9090633f8350847719fc7e2420d841a0d4211cc20d1f8908ce78782c2838f071c772422b838e3b9a005c1c7001503260648ee4844b032477342158192002a0b7c16f06bd084e0b7848e821b04341af4175810a05d2087c72f08cd030e31b80c280e303a4087406d80da01c20f4c70b03d105260a48c58803b1cbc00e41ed98a2028c10941e78482314a0e9c333057d068e15e83ce82b7096c62540638672018a053c571014d051e0d1815a80fb1c1c0a3407980f201f20bec21d051505d62d187ef10c905160c98460822b2fb431f408d8946023200ac29f002904260848f1902fa3b9c0d083971dae0b7a05cc3970341023618681a080af125401a4005811a31347458193019202e4627811503f63c6423d808d1d16064c06488b51dae3b9416f8261021a385c002872d00ad02e677781d308f6313c05c8e8b0326032476b8ee48173177477d82611e22043405c8e1507023a9474e8144822b023474581930192002c2518ed71dc9023604680c9091e04340e38e9d03263a2470a8144811b002c76b8ee5094607ec23d8f1905be023408a8c2d1e3105064f981e6822b20ac08a814103be313a08acc510229050662781ed0281023678c8c4f185a077c62d81750e7625042318b35167a312c2ab8619018a00d445a808c82eb1cec4f7817483fb043424741ed821a0cac70b41e78d7e0ca20a0c48f028211bc24c8e8883bf314477683a5073502ae055801b0d8e09ea0e9c00b09463b5c772417d80163b9c2514025804a052a0adc17d02b506a619181a8837306e462941ad9f6e3efc09741a983fa0c9a0cdc3ed18a505b63568430808706b4203403598a2312c05182b3006a010a003c94f000d05263098304828f) (ReplayFast.packedGroup 6 0xe62029cc5514be014c277864080a731540288c4f189a041c06f850b03c2014c3ff839d0df62c543898075154a0e0a057cbed03920742029c107189a315406f850b05723a740f08f19073a014462d8c5904de3a2c700835d1fe6084c76b80c9189e077c1cb816f011a3b842738241050a3bb46268c5507420e9437d9099005a2c5417389ef099e2cd42db812b049608bc029835301d6013c35d83170e0a3eb419c81051ffa124c0578c550df61c4c58a836300ea2a94148838303060522057d01101ca42e40be81b10a320a5405740e598aa0e8425c8bed01ca08541079033098a03fc0ba81f102c61224858870d210a07241a48b6503120d1a082ce0106ba0c5c382836b06d23e8c08281cc820f061462a40ff8362041a02fcc55189e1bec0f2827880b7313c37d86f712a2040c08e80ff07c101466288c5b18b2185462a805114d61102028cc5118b604341598c5901460bdc00886ff189a080c0bb821b030606045f6863313de03541f48c55189e1bec58a805100b61c4424a821903c6017c2bf405b98b2314462d810d0252060415980a305ee004437f8c4d07a203541f4820318aa313c37d8ed71c0204dc74e8b1503da402478c86151fe64264842826f0e22087410c903303c60dcc0e28e1701ba42e402d4051989a313c62a8c030fea0634028831e825304a462740df81be19ec4f783d48253315437d8c5118b604341598c590c2a04a462a86fb18a2316c0868c590c2a10ac13380df189a05dc051821b0302123452f8b1503062fb4091863303ee225c1d3412980ca297c58a8b35058a07fc33c8c4d07d2110405181ed043a10140948123049604ac1b98328821b314462a810d07e63162086c9ef0e7a0f1202dceef1dc23bdc0988fb718a23804109827b072e016c0f5810d0821069e123814c834b17a40af418f86ca109204cc09902aa05420bfc899113a0afa0bec33705e904367db810c82f70be417e416d8ada063a082c1051c2d051e0df8c4a820b1cbc28340e3810e0e144b1889281271a944a88bd31042024a06dcc23070d00b60168c5a817f385c625801b034d009e62582b3004d016e700817b073500b60168c2d04e20414629805b017e31346278c5509ee08240e181c508bd016e13880bf18a2313c6298b1b189a1a944a88231005a315437d84f700b62bbc12a40bf820a038c05f839d01b606c422f817f18b1038e1388c59189e314c08281b1017e14bc62a81cb18a219dc6278c55005a30a46118c531636184c19186af043a266c07140bf98a6312c62c80bf055d04166278c53020a313403c89510d4a2f4c58d826b046202a414183fa81c7315437d812b01c504160168c291846314c58d8147189e3164309801106ea110462a811907861abc10e863713362684054852f0cee038c628817f0405038e62a86fb18a6277407484cd087204141d6891702da038a0a3cc53189602fc62c8613088103c60a3825881df315430a837102f900b601685570882184c62c402d805a313c0778c5507ea3162077cc4d12a2314c3528b1b04621bec02d824880eb19045568aa7067500b607881b118a627746278bed18b209c462a8b250df6190427782af07e600b453581c100ea113c1c884c10d5e04ac104829503c2266c628814d1002124407480ef097a0eb2016c27118aa2c9415783f314d6115c01640f181e217e40d240f184b6314c6278c5913ba315403a86fb04a2314458d8613002211041a5821d07860b9422783910c6e266c14a814d092203c429b425b885a184c62c425981aa0ae428542518c3211041e183c104a218dc104425592a21bec32086af09de266c2b984908493314c62680790d4a2f4c168423d98a631343528451082500b60168c4a829f053c62642318dde099210ac6670972083c262840e840703542a241bd985a155a00bd011002e0b32016c1bd13ca00b20dfc0db037d00ee01d908a83ff297c58a8065058a312c33c839c83eb27741dc403980723ff20f2cbed104202620d3c1a70351007600e8e1680433edc01081f483ab1cc462541bb96ca0752087c10f1c2d06de3618258834b316c1d783de827317cc048858d05fe11aa013c0a3056a121431c802702720a6a0c7c01d02e504de1098344805f00bc62d413184561772086c43b04a9039e626895105d5000e001833280e70c8c0c3402f93de0c74017807318a631340d281cf18b2184c0f98c4d034a033417682170aa6039c0374073821a01cc5888a6b030e0c740178c4d034a067a086cc590c261102073c4e1046101de4b981e480e7315462c83f480d7308c12d406380e61182017c06304ee29ac20c802f00d5018e62c8613088100be18e802f056206dc31381bb042e10c2017cc590022184c18e8441078617b4313802f03fe129a017c4291fe60c7478c82d518b2106413b8c51005e184c220844300220f0c2f686270572018c76b80c903be0e5c70a80e71d12043405c8ee109ce090414285f105760aac2fa8325175242e47db8077017e3e8a031c1db18b20c0c0a9821708b213ca017c31d18b200443098431078617b4313802f03fe063a017c4291fe60c7478c82d518b231440318ed70192077c1cb8eed074a0854101801108620f0c2f68627057238540738e89021a3b842738241050a184c22185f505760aac2f8832504ee3edc0178bd317323e8c85c8076805f))) (q (q (ReplayFast.packedGroup 6 0x12d470b80a50152030200dc02f1d3a31447768063185a3c646148c2318a6279409c801d14be04dc115835b072e316484c80751f4200bc74e83a5001607ec1068c5313ca297c09b83a1162240cc1fa8ed70a3e1b840438e8b02de00f47578eb1003603ac454816102b21be4177817a810f314c4f28b11008e0cfc3ab807c80eb3e840178e9d074a002c0fd820d18a60e8452f9033189a3a240a383d102de1b8401ec26f210a0fd476b8ff3062e0e0438283b3020e12fc06c401d98a600bc74e8c51074a3bb40318c2d1e3230a461189e502722c448429033201205dc7f98c59213209bc76b81c703be0e5c01e8fa11d3a002c0fd820d2066079419f80dd058e12fc262807703e2058c053870d0cce02d41c086e1003a147a01ec03d106220dc081818709e100f67458fa11e32426462c826f1dae037c74e800b03f6083462d861317da314c1c5807518b209bc62d909912e60d643958183010e0f3c16384bf098a01dc0f88163014e1c3433380b504a605241bf8389007a086203ace17051612d428f816d04720e0403a84bf098a01dc0f88163014e1c3433380b5023a05f436585851f6d007600e828a81bf3a7400581fb041a313474481e50326037423782c70a3e12fc37084c501bd05ee213817b0bbd05f6043844701b905de1fa8c5882eb3a740b780931d1505be11684b4826f04dc14540eb8a4e07e4075416d9e321b8476b851e81cb1b2c2ea80e280e74214027865501c9018e0318c2d0272314c4f28b1118b206c40cf80728263043c1454063985a3c646148c2317322ec45d08c5313ca314409c8b11005e31340988a5f00c605b42bb85a903c20a4a0b6cc5118a62c444f28c4d008e0cfc3ab807c8263314c1c5802f1f423a7462883a51dda002c0fd8e89032631341e88461044a0d6c1cb820d18b6421481990091dae147c370823918b2426413783f51fe612ac03a84bf098a04c480883a90cce1c3405681f102c6105c85685810be6021c073413198a20e947768e9d1d12064c62683d108c23b5c28f86e118a60e2c4f28fa1059a16447db80c702ca01e435281e7189a1bdc0748c4d18a6279437d813101ce1a944a881e708020b2c44e843682d3316c20a8308809b0134626416592c609ca0a6ce9d051611840b68e16828f03541438e16828714d40aa86ca82770b9c37b8401133607a209ccc5507ea3162082c2cd020a041a09bc32b1c2d04c662989e5163608f2003c963000d03561458e9d189a3a241e884b50581018e06286790dea312a00fc0d509f6385a00cce89032631340b384ab0dc2007c00c80630a3d000e01c82cd003e0064001407f9fe600e4808807e825727bc6148b3b012904a606a822a824b2c5452f82c482430de4119407f9fe601fa08ec0b50752407480f858d20222b541b6832f0599045e159814682171c143338039202217cc1f783ed0215043626286670e1a042e03b80a702c607c2083c34d021502161e081d28107315437d8bd30126020c0a1407f80fe021408340c987da100c03b80c902d500e67db803880ff3fcc62a85f300fe041e7db81388193058c05380c904de425c2c040df8702037a082c01f003210ba060c10309f500060008c4b0e5e316459e80c081ff14940a887ff122902fe85680be81b3131424980d881cb12ac07240f9875e0d82078c3c105c1039626280df816a036603b866703e21c34053816281ab0a2c0fe830c819342cc20e40bfa1660d52056d0b102d1029e858841c811b3eb411d4077a17205d203ac20107a501b614283d280d70d3c1c640698bbe063a02dc27d189d014e03b8c4a801330a4004405197a201aa024c397011a07aa020c2bd00d900265f5800880771c2c0d3402d93de313c1eb86ef06a203e2000c00118b20fd2015c25f1c2d00a684c908d213a42cc136840680432fb40c481948003315462786fb00a2316c62c802112a2000418e82b90c26313c10e8011088212441e181650bda116406a828c8003316c62c8c5500a2313c01086130dee00045358a6714d2103402d80708003014401088210dee2fb40f28c5b18b23154627895113de2c5430986fb005a087400884410d5e017c20f85b7025612441e180e902ca1fbc0898151014e03641b7877f109a210c1fd80010bd2045c1af81e1077d008662c8c5b0c2631540108a6b088100866268c59189e008418e801101e1008601084ef0c81008662a805318b62c5462786fb0256107c267805100ce3a744f78c4d0042267c0ce840100ea19dc29781ab035e085c62c86130881008662c801118aa00b462d8b15189e1bec09585b7083e38041098ed701923a2c0b782df1e320e5c046835d1dc23134309900900a20e947f99099210a09bc220842d0b0e19041e1903303c60b642fa86371c2e14bc33b849102ca0bc427e82c90a5a0d9c3708241050a008462d8c591c02084c0648e8b02de0b7c1cb8c4d0c263fcc62a802d0672059c7d6803302fa08fc24a8319017e01041bb847680430f4c25f84c5004231342c3901d00d2065c1fb83f9055a00ac014812480430aa405a90b90cce05f4024870d06be068c85883130276101c77681a9004209b47d681ad007501d658a8c4f0df612441b780ad040d014e62a8a5f00a613bc320405398aa01440298c4f12a22fb437d84910fde1fa44a88c550df62c5417386f7049608bc0a681210d76) (ReplayFast.packedGroup 6 0x234409f82f280af31341be4037962200dc1e2844d01a6312c2a281c50386117a02acc5b0c261102026c5f30126037201bc03702323164157404b989a0df201bc03718b617e407c8c58806f2c44069844d18962c1c01b804d1042015462d801b18960214025405598b60df400d8ab1018e2a74559864102ba19c42778a0d141e268402a85a307e10136626837c8097316416181a4806f3fcc78c802f1622113470b828b03fa02e40698eed18b631441d280631d3a04a41ad8397048240cc0b3806f201201b476b837d189a3a241e884b5062e1c1401c901107ce199c1078c59213209bc00882af098a0f0c2f4828f03ca20842bb80dd0be60814056816b02c602fc2c0814f210900ae0178c511622017a010cc5b0c26087200dc03718b2006c6268313009a00840258c5503de312c08b845e803700dc62d804d02f2008404e802b106a314c0258c5500362f4c04f8bef0542015c62582b3043e028c14b4057928227945888747089a10f42f08a670dd1013662d80370042314c01589e50096315400d802f03ea09d426a824305b6313430c83c518b2279418a8c4b0566028c5f6809d106a2c4416e8aff08c6187c49886350246025c177888b030603dc0c8860306360c3c4cd825d0a36033a01bc02100ce3142015cc5313ca00ac0108c5300963154588801b005e0f142268aff189624bc4988939126a0edc62680d718aa316c1e28c531622186410e84cd0d9200dc2b2402b98a2019c010cc5b004100a662580c500550086010861900520464220402b80ae312a014cc5300522794010804b18aa2c4400d844d1896034c1218c4d073900a6010804b18aa006c629861906962c4422083c1078617a431382b318962794226402198b600a40258c55009a29a453381890232008462989e5003600ac842837b18b22fbc309831901c20ffa015c02f0036012c78c809b005200840268c5514d2299c7d090091fe6314c76b802b003600a402680871d1640cc0258ff3013640247d08f19005e3a7462883a51dda002c0fd8ed7038e077c1cb820d032615b4230851f0dc20e0403684bf0caa1ffc0148c5514d2299c0c4811918a6006c5f68435178a2f3c62c90990c261314222807709de05ac0b180a70e1a199c05a901f01c629d4095897509d20282015ce9d18a20e94776800b03f6071c0ef8397041a06244f2903317da10d45e28bcf18b24264309826f0632024416384bf098a01dc0b58163014e1c3433380b507021b8428f802b0515024606e86cb01ca1aec2ea89751115021e1218c52809b006c629804b18aa27941a08021144a112459d8c5118a62c444f283bb01b61bec3b1875f07220f8c0cd83b1178a0be44cd854701d205c2010cc53005231441d28eed0136402478c804b1fe6315400d802f1d3a090c5f68e8b03260534115835b072e094c0438a6714d200848428ed71f423a7400581fb1f6e314c1c584b100da40cc25f8bed04863a2c0c9814d13ca147c3708591059a40441f38667019217cc048901d203e16340c5846b15aa08840dc8705009a0c5a043c04b1fe6026c8048f19005e3a7462883a51dda314c0148bed0036090c7458193029a08ac1ad839704a6279462a8b11077611340438e17210a3e8478c800b03f63edc629838b096201b481984bf04863a2c25a816d0b220b3480883e70cce03242f980910b1a062c235822103721c1476b8316809b12d470b89730b8900de5c9824e80533164191804b18a6006c62a89e500522c44069837c8053026c62c86131e3200bc0258ff318aa006c1a58c53189a2f4c026882113ca314458890330682113470b80291f6e194c51284491452098c59d80c702ca0f8c13488910d3a044c44b889d01d2055c1e3402998b209bc84c8c51074a3134744819308de3bb476b851f0dc23e841e88e9d096a0c5c382810704560d6c1cb8381201240441f3800b03f608340368667041e13146298bd3009a024c84c90091f42314c06e85f3040a00a4105846b037203b40ee8421006e03f204dcc530036012c0378c5480eb3134351889b0a7a01d2043cc5313ca31545888301060e2f2c0dd809b0cb901d603a8c4c80df2cd44ed8b1114be2c1a025cc5907e9006e62d8c530036021c626829f0756012c0d581af042e02a2025cc5518b22f2c6268b1113ca269c025806f02320662054cc5b18b2184c220406f98b6184c03782a709e60762045c93706f9021e043809318a5018e78c8062810f314c4f2801b17b2021c1d58c5518062c444d3813d0789021e629801b13ca31440ce816918a62f6462a8c031622269c0eb40758d4609fa031c6e106fa035200ec9730b51006e00e801b18a604e458889e5185a316c30c844102320f0c1e080630126314a031cc4d0c6e061c0e7401d8036314c09c8b1113ca30b46118c2918b61864220811907860ebc1e0818709e20ed4626833f01161be410e85df02fe039a00dcc5302723e84819802f1d3a314477683a50016018c4f28c2d1e3207ec00d856d003a297c1d08175026e08ac1ad82c1072e1b841068c59213200f200ec01b0caa00bc2b6806317da3e8474e8c51074a3bb40058c2d1e3207ec62989e502724214819900918b242641fa8ed71fe6071c0ef8397041a00740498c52803b3a2c0c984610a3e1b841c0806d097e131403b81f102c6029c3868667075240440838705062e)) (q (ReplayFast.packedGroup 6 0x2fb40f28005092a402406288211fe6315478c90331d3a001c15980a305ae174410e83c5011201ec091838f1dae0c4422d801f038e0b7c02d859702120e5c0a8824106ae0b1c7d18381047202d4333820f00e60dec3fa82a5066226946148595113a24740da400798b2001c001802c802b316c04280091dae3a240a2851e800f3bb484c8c5b18b2184c00282c3005e000c4f781e52012031400d839510420f441d28ff318aa3c648198e9d210a09bc04280091dae3a240e3819303be11bc05c83970482001c16384bf098a01dc0f88163014e1c3433380b509560e040468fa30e0a0c5c25a8e17028201e40604007863212540a183110baa001a004c0c50745001e022839300b204cc040812703650016001802f104231544f78bed001200140038b3518b603140178bed03ca208462a85d118b2185410e8441080a102c091845b0522165c2aa85148013312c4b980a501f6023c59e86c3003a18f405985f7016e02f42de8a67023604443498add084d001e00280c5005e208400c8bed07a23c6474e839d1d123b5c00380370241001e01780031042006474e822b1e32001476b82df00920e5c2e8900903ca3edc7f98c55206609840368c59005a421413784bf000e3e8c2bb80dd016a199c1f7807703e2058c05390990e19001e01780031042006474e822b1e323b5c16f8049072e3edc0f28c59005a4264842826f20123fcc81982610b2201b400b84bf021900160178eed074a008462a8005005e297c59a89ef17da07940038fa30c0e024c3ab807d0a85001e62c8c55000a0e847f98f19005e3a741d28eed0016208400c822b03be0e5c0d081eb1f6e09841d990990b22315452f83a1000600bc5f681e513de2084819826f000e124c333820f098a01dc0f88163014e1c34842824516ba2d940aa8227060a1bcc37c8303013226dc1ee40078012079462a80511fe60b347e6802318aa297c59a800900a225440928b150df61d5c00a8899000d00160178eed074a00848048f19005e3a741d28eed0016000c41080190456077c1cb81a103d6426462c8fb71fe640cc130800500da3e8c015802d210900ae25f9009005e079462a826f098a01dc0f88163014e1c3433380b501260372002c00503d6316480490991f6e3fcc130806d206600bc00181e51f6e164400b8667041e09bc262807703e2058c053870d005a4212010c82100323c643708ed70a3d00665f68130802f40247f98c55016a0ea400b8310802b31547e58fcd0512293c0ab8491083e1fbc1e4804e80070eac001801b00563162006c4b509f6385a001c01918b600bc0018c5104520f041e185e90c4e0784159800d189a0df41ed867900b90036001802f18a2316c11483c1078617a431382b318961b0c0f0861918aa087400c8b35104227bc5f6835909b6075412380bb01e616f2001c003003213d4626837c800700bc0f28bed13de31544108c5b18b2184c84c83d1003213d459a8fb714be0e847f980211f463c6400d90331d3a15c400a804304de3b5c74481c702de007c32082af043a01ac09083c3080a102420583970092059c2c885e90766189c0f086250076089c776800318aa297c00d802f068600fc01c800c8007000c10b849301a2199c10785db098a316c62a821d1dae2fb441083d1074a3edc1d08ff31e320c9c01d8eed062e1c14076846d0be6081405681f102c602fc2c0908509c60bec2ea80ae80771514091845b0176136a01cc6f300d100360a9800d0d8a095c400803a8033006c00c8c590055006600c83f518b1006600c801b189a06c462d81f318b2010c1ed4019805e315462d80190c3208a41e2821d07820f0c2f4862703c20acc6258b3d0d8627bc4108bed01f60d642fb86f9049a02ec058832101e604443214019803600847d19033201231441d28f191dae00bc00a8e89032611bc776851f0dc20f4441080390e0a01fc84c8c5904de3fcc7db8591020a3a740e382df072e1bac00c901107ce199c024806d041e131484c8c55040a02b40f88163017e160415b908480870cf4078403997da3a2474e8317006f043c25a401598b600bc0d88bed006e00541db82290c4e032c0668c4b078207840db8042806f27bc0178c5110422fb41be80c50cf2312c02989730d861c0c2fb402193ca008462a83aa804300841858021078a00dc588801b005e061c00a8c4d00721b0c6118c29011e04545d08bb1173208d44ff8a07147a166c0ae83c9083500e601083c51622061c6258545038a070c22f40218036008462c802b98b6057c0e181c5042e0152010cc51006e006c0178021023200ac01c8a6914ce10f4290810317da018201cc1f30096032c176822305d21b44211402b94d2299c5778c511896031402583cb175201c2010cc51006e316c588801b005e0084361897317da04545d8810102e627fc37c82990c810086588818706fa31346288021006e2ea4303802b1622061c1be402b80f204ea010c02107ea3162010cb11030e015c62c826f21323fcc8048fb707163c640178e17051607f405c84b11622061c7768c51074a018c74e812906b60e5c0b3806d1dae00dc5d48b99176240cc1e881e5005600bc6288c591622061c01b808b00be0082015ce89096a0c5c382803920220f9c0268667040a083c26480ad03e2058c05f8581210a300c4d384eb09a21fd41408b810056) (q (ReplayFast.packedGroup 5 0x312c4f78003185a3164062861518aa2504004873b00050026097809508c606f401a4007989a07cc14f83d90421001662880670007000c62c83f48007000c0048007189a316c0028c51001634dc62a861906962fb41228b650d5d002e0038c4d00060e7c0044007800a3144003400998aa00240328c5b000a314430c80091896031410d84410a8a0f0c20283c1006200940ad400798b61864220800707860f04007800a800f316c30c84410782001a004c00918b600146288619001a3152003c2ed000d003658a89ef03c60464220400b81863162004c00518a23c640178c4b1c2e0314004800b0739002678c802f1c2e0a2c00281fd04f63a7409485dd072e316c00481eb00062fb44f78c511896086c0c180a3018a40248428eef1fe63154819816700da12fc006829f05460a7407a8c4d1d123b5c31a812d07a2208431984b508c6125c3628317004e22441488a2f112e047c06e861d016a042a006c00518a2312c2e8400b9dde314474e8c4d1d12035425a80aa8013314462582b3043603140048031051900266258c510c32045c10b8028800b006c0028c4d03e6316410c8011035e0f6a003cc5b0c320ed41e18440800b000c0048c55000e312c002802f18b20c6462d861303b6002c271864080172f344b9882117da17541a384d704ad002662d80090c32110408c8007189631544f784fa8013001c0048c5500ca312a004c02f000631540038c4b18b209bc62d90991e323a7470a812903be0e5c0fe828b01723bb48428005074a3fcc81990090632184c76b851f0dc2090400482c7097e131403b81f102c6029c3868667016a0e047d189e5087a2fb405280c08013208480e901f02862b545678bed0baa168c1674007800e0adc62a400780120acc62d908518aa001c1d080c50036001401783d11fe6000c78c90331d3a0e742e880891d120a8c76b819302de071c237806b021204841cb824118b2426430a826f046e08740058fa307020ecc25f84c500ee07c40b180a70e1a199c05a865b0c96021418c83c3001a2fb40f28a5f104225cc59c870f0d8600741ac82e308b624142a6859701fd002e4108c5517a62c4403a85ab01dd00260178e9d074a3bb40058c55000e297c1d0801b000a000c1e88f192066316476b81c703be0e5c0d080091d12064c0b7846f0242090484c803d1f462794588804701061d5c03e400998b60214019800900260862006cc590082125406281170c6a052c09a83cc800f00bc4f780c5000a0f441d28c551e32316c00d8e9d18b20b0c00386e1002a3bb41ce83c51d123b5c00f800d06f100561e88e9d0029001e84c8c5b18b2184c017800313de) (ReplayFast.packedGroup 1 0x62780010006316c1de8c5b18b2184c2204003800631641fa400398aa000c0f78c55000a297c0018c2d07d500160028c4b018a006c0038c5b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084008008000000080002000000004000024008000000814000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084008008000000080002000000004000024008000000814000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084008008000000080002000000004000024008000000814000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 52, 59, 87, 98, 101, 122, 157, 175, 207, 219, 230, 235, 242] 0x4084008008000000080002000000004000024008000000814000000000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
