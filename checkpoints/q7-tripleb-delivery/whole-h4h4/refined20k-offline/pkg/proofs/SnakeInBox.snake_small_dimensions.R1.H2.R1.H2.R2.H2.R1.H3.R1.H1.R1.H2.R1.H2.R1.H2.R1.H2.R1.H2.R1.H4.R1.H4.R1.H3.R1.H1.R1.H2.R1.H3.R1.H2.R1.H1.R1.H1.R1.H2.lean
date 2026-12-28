import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744d895) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1b21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722dc4c839)) (.fork (leaf 0xea1742a845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d2394718c5)) (.fork (leaf 0x2022043f879) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x107145) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e31c61847)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544c859)) (.fork (leaf 0xf61cc29833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe616c29813) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c31827) (leaf 0x12b826))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19a324628c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc2a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e62ec59893)) (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3446784f)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21642a819) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c63897)) (.fork (leaf 0x1de1bc3384f) (leaf 0x106605262))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc568a9) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea1742c855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x1c22844e821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16625449883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19626c45883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1a233c668cb)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a26c4681d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc21642a849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744680d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1aa15422815) (leaf 0x11e80c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742a84d) (leaf 0x12681c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1aa15429845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1a22c448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xe615c29843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744a81d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19631461883)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae1642b853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0xc217c2d81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1aa1642a845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62cc51883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10f1c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1021842e859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1de3ac678cb)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1762dc598a3)) (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d895) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0x1aa1742a845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0xc21742a81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61ec39833) (leaf 0x134838))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1aa1742a853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x124818))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc59837)) (.fork (leaf 0xb615c29813) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1a433863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023fc778df)) (.fork (leaf 0x13a2544681d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1762cc5583b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c668cb)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea1642a845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c234466851)) (.fork (leaf 0xe21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca35462845)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc578a7) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45689d)) (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1be17c2781f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac668cb)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62dc59893)) (.fork (leaf 0xe615429843) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642a849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x20220430841) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110619430))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa15429815) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc758af)) (.fork (leaf 0x12e25449883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xf61d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da394668c5)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1a61cc2b853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1bc33863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5)) (.fork (leaf 0x1ba2744681d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c632c61883)) (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c23817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2540e815)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822e45b839)) (.fork (leaf 0x1aa1d42c855) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1d1)) (.fork (leaf 0x1d21e434867) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae324638c3)) (.fork (leaf 0xba16c2681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21642b819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2b44688b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842e821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc33857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62d459893)) (.fork (leaf 0xae15429813) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1101f7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x10f1bd)) (.fork (leaf 0xf21642b819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0xba15422815) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2022043f861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae31c61847)) (.fork (leaf 0xc21742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xea1742a853) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x10d1df)) (.fork (leaf 0xfe1ec3983b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b616c2984b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xa213c2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0xfe17c2d857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac578ab)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x106605408))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c45682d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa1742c855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d639471863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca33462845)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe17c2781f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c668cb)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62dc598a3)) (.fork (leaf 0xb615429813) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43b839) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c31843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21842c855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xba1542681d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1aa1d42a853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x6604c)) (.fork (leaf 0x1422744c821) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1aa334648c5)) (.fork (leaf 0x1b616c2581b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2fc588af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba354668c5)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc59837)) (.fork (leaf 0xe615c29813) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de37c678c7)) (.fork (leaf 0xd219c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a631461883)) (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c437869) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe1642b817) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xd618c2582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1642a815) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xf21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc21642b849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13a2344580d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021842e851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1b235c6a8d3)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc59893)) (.fork (leaf 0xb615429843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b819) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2022043e841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12222408809)) (.fork (leaf 0x1ca29451825) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0xc21742681d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea15429845) (leaf 0xb8569236))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x5602c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x124898))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43584d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1a616c2b853) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d84b) (leaf 0x123896))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b44682d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d633c668cb)) (.fork (leaf 0x10815d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215422815) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e234466851)) (.fork (leaf 0x1d21c434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1c62ac51883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfa1742d855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45689d)) (.fork (leaf 0xb215c2a819) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021842f821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1be36c678cb)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe615429813) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678c7)) (.fork (leaf 0x1c61cc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744a88d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde19c2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1642a845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c828))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1822844e821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21742d855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13625449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de3b4758cb)) (.fork (leaf 0x15626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xe616c29843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xde19c31847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437831) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde19c27847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xea1541a815)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0xc217c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc54839)) (.fork (leaf 0x1aa1642a815) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2022043f87d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1101d1)) (.fork (leaf 0x1d21a433849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21842c857) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c5ee8798881f2bcc57c8b3c881b22c45708a5883bb0774596440b92ca203437886ba8813256450d89ec880f2a7c3ba8ab1150910161ec8b9f07a9100e4048b30880309b430943ff86120b521fec5d116610fee1ba836f04090fe63698b2c86f30dfc1bc43f396522bf441243ef966220041f5cae7159d0fa6170822905a10f2610e82d487870b545c882ce87831c9459243bf8a060eee2fc85cc8773285c50e8b3c874f267c1d343ab93f227c459e43a9883e108410241dd83ba25dc1d3c9a304850de61bc8204873f2ca42fc80a904e90e6e36986cf164a04341c9c139027608ba1c6cb9310250e2e2e68387883610641024381965209fc5bd827a86f7062441080a90c0e09d20eecb2d12e607744bb431592820c521b5c4e909ea0da64a089e886cf0f7c1f2822e86cb3f447f042ed85da38a21b1c2ed1c4d0d861768e2486bf0bb4711435d85da3882133c2671a750d6e1338d3886b3099c69b434584ce34d21a0c2671a650a3e1478d2c867f0a3c695433d851e34a219dc28f1a4d0ce61478d2485370a6c68743378536343219ac29b1a150cbe14d8d08865b0a6c683432b801633fa194c2e3195d0c9e1718cac864b0b8c655432385c632a2190c19119190aee15d8c7c863b0aec63d42bd857a31ba172c2bd18d90a9e62f82e5054e314218dc2e518990c6605784ed02550c5e4ac83159436278a185c7cf17961f32180c41504090bf62c0835507a10bbe3e887490f41020e041820485db38740008e1e805704ac0158130858728e451d8208856f2c9c3d08bc50f3d0ad66428c8705531b44596429b9a06095c682428f9a42348c0c4c75b1652062459742779a222dd468942719a7a34fc0d7c1af0eee2c9a133cd2f04ce34c20c9ccf119de33245b88cca8017002c66f8cec80170bb40c982e319620abc65182c319260aec641828f04ee0a6c15482b504e2002c7ef8fdd1825002e0058c2084e309c461742b5856a30e2154c2a9188d0a6e14d8c5684ef09dc633428f856e31d20c9c2e3055e064415d82bd198a331c6598cb5195e327c6508c95191e31f463782ef054e0a3c6278c51189630fc0c98c3c85df317c08f8c5885db0b8c157819119b633746648ccb05d233046578ca1191a32145ae8c8685d3332c6648cb316d632d2172c2e51876091c61e42e5851e30fa171cca504ca329a157c191058632420c8c2e305ca0abc153828f18c2318c62d8c4f18a2312c61f819118790b9615e8c7085c70aec63f42c385860af415b8c7285870aec64042bd98d2000c63542bb98ee095463c42b784ee0abc6324277853609dc62a429b85520a6c62242a9856a0aa461b42b5856a0adc7ee8fdb18210ade0058c1e856b09c461642af84ee0a9c6294277853609dc621429b85520a6c61a42a985520abc7ed8fd9181d0abe0058c1c855309c461542a784ee0a3c6204277853609dc619429b85360a9c7ec8fd718190a9e0058c1a853709c4614428f84ee30c4147829b1faa3f4c604429b8016305a147c271184909de13b828f1fae3f54605428f8016306213bcc2704e32c84611400b963a3052004c0091786002a137c0091782002a136c009177e002a135c009177a002a134c009176a002a003c0091732002a002c005169a001a133c0051696001a132c0051692001a001c005168e001a000c001168a000a12bc0011686000a12ac0011682000a123c001167e000a121cb23163e2ce2117cb21163a2cda104cb1f16462cd2102cb1d16422cca0fdca2b001507d6512800a83e7234400341ef919a001a0eec8c9000d076e463800683b3231400341d38ed6001a0e8c7370005073e39a8002839b1b9c00341cb8dca001a0e4c6e3000d068e3708006833f1b74003419d8d6a000a0cdc6b3000506663578002832f1a8400341958cde000a0c9c669000506463338002831f001c3318004831b001c33080048317001c32d800482fb000c32c800082f7000c32b800082d7000c32a800082d3000c329800082cf000c328800082cb000c327800082c70024322800a82c30024321800a82bf0024320800a82bb002431f800a828b18d400441438c220022094c60f001104962cf80088237167400441198b32002208bc4fd0011044e27d800881ff0dac00240fb86d2001207cc367000903de1b2800481eb0d8c00240f186c2001206cc35f000903561ae800481a30d6400240c5865a0002061c327000103061928000817f0c8c00040bd8642000205dc31d001102e618d8008816f0c5c00440b5833a0012059c19b0009027e0cc8004813b065c002409b832a001204bc193000902560c880048127063c002408f831a0012046c18b000902260b58000810705a4000408182ce000203fc163000101f60ae800080f7031400240798186001203ac0c1000901ce05f800480e302f4002406f81760012036c0b9000901ae05b800480d302d4002406781660012032c0830001018e03e800080a301ec000404980ea001201bc073000900ce0388004806301bc002402f80d20012016c067000900ae03280048053018c002402780660002012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2ca20c0cb310bee0e2a0b6c257036a06040b645979dca3b9c26885968c97095436386ba810b095404580848b132cbc2fb85888c93164454444f7800213da27acb270faa13d2323c255019202a40424645964e2a643a887a08a5f2cbc55983550a5d102e12a840a85df0bbc593464385c20f221dfc3bf166101a6034807908cd17562368b6308cd07961668b8105a1078e59381e316e607922e8cb310baa2ec42e845d79662175c5c885d08887110c09940c784ca031a320c5d5166117362e68b308a4b1494597463f905a2ca231ec82b1651001e00388968c771e8c59346398002227a319c26d161109be137863282130424592463792f22cb231ac97516590cc600083308c6325dc596450184ae05b2134c2690a01186e12a80848207040c592410d821a2c92082c1051649041e0838b248217042c5924613848e00d2293c527165d18462978b2e8a5b14b4597452b8a562cba0f4c1e9164d183e0f18b2680ef000c03b41df83be2c9a0f3c1e7164d183612b873a84f309e4594427b84f62ca218fc007063d09f613e8b288c171e7c59346078f422c9a300c79b164d17fe1378b108bfb2b4c598400980122c622f7cacd166117b656a8b308bcf2b4459845cf959e2cc229cc5cf166114ce12a86ba866b002431e43258a6614e459d42bd866a0c9467c819319f6337c6718ccf057a32cc0748cb4864b337c19245e5843a0e2618282d683c30784593438393f61bdc4f242e387060e2410240e5965e180c597818705c5038607280e10409178e6b887d91ae517864da89bd1679177601b822e8a8f151c62e4325864a339a28bc5171f49174e28b8fa2856b0ad464444fb89f632622e4c04500920ec22e0cb29015e0c4413a45bb9efe3e042c88b2e8b6b16342be8b3a8b573a4c1f38e948b4f371441d8dc68b4b3b944d28ee68b47371441e8dc68b430ebc07883b08b3f1f9c10c82430b3b0014117459b9c060c3c70045999ba637546e28dc71b722e546d84597936e2cf22cac8251651164e592810516ce040a2c2c585165d16261aa852e8aff061c296457b876e2d441d94579875217622b6ca99150515a6073862d05ad158e1b884e9099515865588a808abb26844ce8b3c8ab725144a483bb87762cc22abc6cf0da61556592810d16a204220d2c58b034a15922a9c77b0f0208222a7c2e7059914a617382cd047f090411f8204886710cc59843f7835a0b32195cb2702ee0bc40f04327934a2cb2190c78f0f220822174c529165d0b8e2c784c4855f091c339429b8f161e14104417782ee1d44593428f929e252c1044277825e2d8c09a4267952e28cc26741919d260fdc74a411193ce2ff44f140ef87f6123a005c2770a9e099c14782bb1a3e0a6c19383210016064415782e319fe34041748111196a32cc6788cef190a321c0778701164904466468ca1065632cc677811119290cae6578c9d195a330c66b8cdf19d10c861908cbd0656064c66943278656064c1938cd719d6002c680454f84e2352213bcd5d1ab6153c6a582771a99153e15d8d1b067e0d6c19bc2711a8d0aee19b854f064a33ac15d832719b1153e67e832519be339a192c2bb19aa334c17482bd854e32e215dc2a7064232fa153c3250a9e154c15d82bd0a8e0a9a2a9c2b51915153e27d8c9a8a8f31640308c5a8a6f383c0038e108a6339340028e4e8a3f3c5c2788f148a37146c7ba8aa91eed146e5938f750aee3dda28bcfa1096a3e7a28acfc104de3f0a194cfc900123f2a193c32119860ca427d82af193d0c861938515056a0c8228ac4fb19390ad664282b5164a026464345139c822cbc1ab8e3e89ff024459689fb164909d613a8b2889fb37141528dc689f732540588c9689f333bc678872d0e56090a27bc34f07060cc227ac67f0f4513be54c8a8689cf3d6429b8f5a89c729745f78a5e89bb25c459644d9965209f413a80a7045e0a441468b3a89af2ca4301848b1652122426ac0a7045d122e594817f091513467728ee7137e2cb2208cb31159a2ffc569430188220c0213fc27f1651133e5418be3151513362e98b3089970d9c11780550809132623180d508d113161aa852489872c9c0d6856f03c513065178a31041112fe3ce8b26897313b425bc05b07a112d657285e3166112ce2b3856b167512be432886310d22c945938047020d12ae3938b24895305d413144a3830a09d224dc0d301ae081224cc5130a220812249c3d716ae0f6a1b6cae10919050e002814302520db2248cb2d12ee2fbc4bc448f86ce0ec2246c9731659122e142827c891309d413d809308f30a1c117447793762704121447594662a02239c7e1167911c612e8b5904c1118618481a10785117e2978b790a51117650c8a1f1679116e1a6848108c9115e3f787ed16791156378896513c9114e7d386051f5111362c0844c88a335dc6c6444f9b8a0a2c6e3444d86aa0f72225c97b165909ae7c4826b1f1511265c782cc888f090c455897a888b224c097444396c204ba220ceb71d9910fe79082691e4510f65588a8c886b3eac21a443b861204ba21cc5030b9910de4178b28885710ac7da443588563eca219c5d7171a1732218c2cf17160b2a217c58107ad10b63e987d7167910ae7d7826d1f6110a6408880f0411109e406880b0411109611b82ca88471dd45464421965220bc5f48826883b08a41664415964e) (ReplayFast.packedGroup 6 0x1da630285f70bcd1d9e6dc87659b36368a0cfc19f086d1cf62a9873c88ef37144208dc683473b9423b8ee6833f068c0cf863082ab05541174763953e2a0a3b0c44b039a123211ac3530a49089e119823504090896112822704091d7e05180c68ebb0b9c0d082ce85d735c43ef8d7285bb0bac16e8b3a8eb70e4c083473d8e7a18323a8c8330ea1117e22f8b2e87f30fe436781048ea71834104445f86a6117a3a8c83916791d3676487499dba3bc2043c0870c351d1e71587271c591cfe1828424832f18040cb86068e77154c54147399e823d447b0473785ce118239ac83704851cce3b7877304111b666d18db88c7b20dc36c863c8e631b04299472f85962dfc168463f96521d5c41a863e888f2cb40ee83a70d9a111a396c7750f1a153c593472990d61c722e0cb290c06061c2e04727916a2cb2392c56f008e0eba391c27916ee09ea390c5f70c0a17ba210c52508c6062405884208e3f218c38ec77110b51c6e0df81c10601056e59885fb086505660ad815916751c5e5708b31096a088c26647138f0e1e0c104471183520812387c8a3117618e2380c4e5019e12b2287ca3d1662143c59746ff945a10cc2fb8b2e8df31e245588a808d8b2cb43628af10d691b7607086dc8d6b2cb445886b48de7218c3bf885a8a13142428186ef95c6173a376c2a916491bae02281e28dd31dfc54c8a8c8dcf0d4c198423d847a08ec10246e5964a0bc404581048dc7143428582048dc3077c5be81e08407080c103822e8dbf039c36ec4e509591b5e47d88fd14b11b5618182e703420b5a22fc45f165d15b63bf856c8da72c9c178817303c11b465988ae1145a173a364c03d037a184a363ca35146e082235fca350d7b22fc31c46bb93fa2cb235cc9fd13ee27ec592856f008e0ec235bcef31db23aec76246b5965a27dc24646b3965e180c19ec1850a490c8e32b86731ba2197c1768de3064614c433d8dbd067a39d433086871ba614dc74f86690882379c7598ec7065e0d1473b8e8b1d423ad4764868f1dbe1a6c778869d1e021a841b086a91e6a10ac7a0833f1ea20ca47b084350a3e198a358cf3b1e950d7e7988f0d06bd1abe7748efa8d5b3b0476d46ab9d823b52334ce991d5d19867378e828a6f39bc744433d8a6e0cf2298c5370a61197e6e58dde8cb7372c6f246598a2e36d232bcd9f1b6919566cf8dba86830d046c6427184e235a2329cd511ad119461388d628a2735446b1435d8676198474d433b863a197c742431d8a260c7419d835d1c65144e2898e70863b194418e865b1bed19462cf86591bc1167e28d86571b99146e28b86551b6d145e28b86531b41145e1a086511b1d0d0619c83411af10ce613883391ac909c619682711aa500d6007800d048e016c1fd80348a2b1f7c108859e854f0a9c33442e5854e338c172851b19ed0cb6153832d0a2a3392135c26b0a2d151e2a385168ccb09ac33246a98a8e1992353cf571ecd1a967aa8f668d473d5c7b246a19eaa3d9234fcf371e8d1a7679b8f448d373c141b146999dc63bda34bcee11ded1a3e7718ef48d1b3b8477a468b9d6e3b3a344ceb91d991a1e7478ea48d033a44752467d9d223a9a33dc3591cf50bb66f582ec8cf337b417646759b86375a339cdc11bad19c66e18dd88cdf365c6d5466d9b3236b2005c00b1b0919ae0058d828cd3338c19642a78cd20a9c65d4669996e3342194cfb906510d6e7db8328867f3ee47de43379f6e3ef215dc2bb1ad90c6e15d8d6a80170aec0058d6e857b0c6c6aa42bb8cd20cdc1ad833f057a0aec68e466986363562333c31b1aad0ca67dd832888573eb421545179f3a145a332cf9b0a2d174e7cc85d28cc73e5c2e9426b9ee609aa2a3cf7104d5147e7b6854689f73dac27d43639e260d8a1b0cf1106c110fe787843f0a3e3c6a21fc43f1e4d1986740865f8a2639b21acce3b06b10d1671c8344867b38dc19e465d9c6a0cf2298ce310675144e1ae865d0a6238bc2898e428a6314c4728465d9cba397a176cdff05d90cbe6fe832e864737ec191459b9bf20c8a29bcdf506390d7632d835d0a6e37cc2cd8e048a6f14dc709465b9bba19666e486579b6619566ce86539b1619466ba83419ac20ce61388d4e865b33d417242718a3609c41a083391a2a33cc196427184e2350228dcce10a2b32dc66642b598960ad21b2cc4905690ca61b283290a2a3f1a194c3291f9d0d961b2851b0a2a3f1228dc3291f9909ae1358f870a363df2135c26b1f21151e2a38f850a363dea2a3c26b1f1d13ee27d8f830a363de227dc26b1f190d8e1b1851f1e3d0d8e21f8f2a86c30d8428f8f1c86c310fc794435f86be147c78c435f887e3c921acc35906be144c725435f8a6239621acce5d1ccd0d161a283590a2639221acc5311cad0d1672e8e64867b0cf41a285131c8d0d162988e54867b3974731433b86760cf42898e44867b14c4729433b9cba3982176c2ed0676166c706433b8a6e386a197c363065e166c705432f8a6e3862191c3610646166c70443238a6e385a18ec35f063a166c703431d8a6e385218dc31b06b20af468c833c863709c46a242e585ca0d1419d832f1a2d0b961388d42856b0c8c27d82b5063a0b9418d85468c9f1a1c0258b248a131424597464d946e1d14400860c89133c2c78489fd165907160e281c7013e123a239c9a1133a11cc1d3438b8912))) (q (ReplayFast.packedGroup 6 0xd7a49bc951165924d65988539175e1902499c9fb13dd24c659381e916a6079a497c1410e562c92398c7f70db61cc2496c30502611b0637886c10fee14ca495c1a703560812494c29b150124663a78a9914b1245e59689510705245612d807104c1244e5948daf0b4e24466dc8dce865b2c94665832c8e7319ec6f38687065e11041a2868d1cee0d94745869d1d421a8475a86a91d9210ac76e87c71de210d4780866306c2147c44187388a8f3d442a3490f93da2f544f1479995ce1e62485c7991659242616186388ebf0e4c3af4479850a11e2134c81904d1241e592804705e2040a06cc52501b214b2482caad155e15722e8cb310bf2088c2e843f396521b6c40683f29087255c4ad82088a67256c36d85328b4737146e385a310862cf247dc1c1001a0dfc01e88fa920704f409f8325072516666ea85991b5e36e217ec37305f91ff64a687fc85970b4c5b482ca92030f5c5ce83d491ff038c30948fd8a0a1b9a47dc2050936184a34ac6950ee71dcc33b82ae91f313c401548f7854e11dc12148f58a7a2cea479c94d11e327ec4f244a39652180c25148ed81be23b2422cdc5108a371a477cb2705ce183a200c4850801085e1098217167523b6055861a91d70324065820491d3131c59d48e78d7623962d085c9045d238e7808f5106c217564418f4089670d542ea4101964e06a446540fd820203f412d42698ace12cc34d84c709be09a2470c1850ef1237e36582428b072cbc2c1852491bb2cbc2c1852c91b714fc59748d98dfa1bec10448d782562d9c09648d582ee295a469c80915fa2b5a460c639117e23042ea48d18d8622a4104446788d22e7423348cf8d762792466c0af08d11bb602a84428133026437648cb964e15bc46248c98f66000c11748c78006120411748c5808e0782247c373091d060e0c185249187010c08548bb965a22a4570844a91732b8c56b4279965209f45b08278916f015409748b582e60bc412d48b391861842456c043045d1eae10486c70f550c7e09e831e91571bdc09d8b24914b227c01584c9045d22860238573075d227e09c80a502612276082806f020d08466b88d7304220864117489b89da22660578462812f078404b860e912f28044f3409b84b6026c12f479183120ba234dc13d027e2cea0b8c17102f21402333c0ff045d1946593874f15321802196c7ad065916ee1d68ba50769125635d84f1092a27b22a3cf610a3e198a1a0cb2d0f2e18d215ac2b51abe2c943c88ccb0ca211443dc8340891316ec2a3436589121a6a1afc36509120d7a27dc5bb09f510fe244843e8a630ad4333431d8e8e14c2026c2b50e8e013418e8e888cbb1d1c32e459f856a01342cf8de4868b1d1c1a2467b8e8e19ea18dc2b506350af615a82bc84e3013415a827085770ad415d433b856a1d1c026833a8cb30ad402686588a370ad4026851a86bb013415a874706ba3aba44ac04d056a1942449c04d056a167c6ef488f856a01341a04339856a013419c432d856a01341964193856a01340c9432386ca1d1c2dd84890645145e15a804d0a2e36ea337c00b0cdd19b6005866c8d5316ec354426b8b7609aa332c5bb0cc9147e2dd851e8d3f0d9434f469d86ca1a721b0c48906c10d8e2448f0706c522361b28f3291070d9479a4041964a04ec020810c91030614280487b860a190a437c35308c521a60d981b7040921661698b6f05a921560df81c1040921263c685609083113c6e944f5964e13d433f87d5108121164248845048521461aa846286af0d5c597484d8c6a2fac318484b92a62554104447d88fa03d41174847964e18ec420cbd9097d1e664fd8798890737141518dc688fb11f42418b3a907b1924597437786ee0df410248399662202457e85ee90632024594482f85c20792416c1a70a9d20ae0bb874f04c520a67b18f491e99209e7ac87b31eb5209618280cd05a1208e02682b50672178c228482193f61bd44f2481d945a17b240dc2e7035a0b5240cc3e107c62cea40bca1b13dd20561b3834b07b50aa645a82a90919204604c848c8ffb27dc4f2410b964a041c5ac810a850f0244143826284731fe43ff8b2904720c0c16a47ef9d4216aa3f6c541165d1fae54b8a8a8f832b84335c8a914b1002e15a866b0fd6357c32787c100151fae18d800a8c9f082c6a543659e5a143c79742b59a2205dc689404d809a0ad43278364809b2c9c1b2804d05691f1e7df83288f830af415d475d819a0c243ae47bf819a06ac3d047bd835a1eee2c0856480772c9406b82e7007604123dcc5e31a991ede59783550f6b160429244dd965a1b344e084dc8f6729b453582428f6306e40dd8a828e6f033439b47ad99e2050467747ab914e296206ec0dd01b627923d4c35509c211b231ec63d16511e8602d87a08f4f28b456b47a3964e08242a98741032d1e8601d86128f3f2cc457e85e68f3b2bf4302846c8f372cb445a87998d9e12323cbcbcf08951e560f781db0c691e4e5938aa50e9e1052050c3510661021e050808688a71f443ab830a87db114c597439787da08ba172c7d104850a9e6e2883f1b8d064e153819305c90e561ca839703c11e461b2804b05691e3e74e87879ce63a1a3c1cd710fd635ca3becf5914da3d6a105cd71041635ca3bdcee5090e3b9a3bccb2f05d22e7c29647779e7a3d323b6c0af02551dae6b887e71ae5) (q (ReplayFast.packedGroup 6 0x2c9c16f89df12c628e459689fb115222ec2468a6f11821204242847f090e026404d822f008a23fa527cb25019a011c1e18b2d1152212c35f8357138a045408e8462938b2c94085810d0d76204247fc21703c522fe593809702e200fc102485995c22cb2251c9fb14e110c651c8b2912be2cb21beca39099e2ac44e78b270df221244b184a314721be40738ab1139e2c9c0bd884912c600040b4862d06fa22a4596437d92120d5c45f8b2f09ca17dc2098463138a039c01f837d11fe049c21844a389460b7c2528b29149e1972252c305043a2162251c963147205a40bd890906ae22fc5978b2701ce0b7c596895f15c22ca425185e5015e12923ccc799165929c6367897c94df2cb43678a6e8b371d1c2cd431d8e8e0c72197c747065d19e63a3867885db1d1c176433b8e8e0cea1aec74706b90c8e3a383228eb72c9404b875a94df2cb4573848c894b1284252846294db2f942f644a38c0a17dc2f64233894608cc5944a3b82d628ec39c4a67965e0d542c480950a49299611482e1122d2976057892c92531d643264739956224a2032c7471b5219c46de82ed0eca1ce2031c06300ca118a036c46d00da118a52ac5f70c0a17f23f7ce8d0fdd0fae598894d07d51d16518874494a308c420d80ab010929367628edf0d320d9435086a908561f1c21a86630a3e3d847a885d512f23bc435b8a4b8b4a3b42521cdc509fa02e459d47659ba616642d38764947b017c13b4a3391b61fb41174a2b8d7612f44f2894d16591fc66b887f11ae523262278dce90db1fb446441d3832e074c30347058e0a1c0c423426f8bbe09ba1cbc9f713d906467498e9503220e5a2c2c7cf0f9a01842c283d090bf2f2430347c990be21b459e46938d261f543e44a298d7627dc3924a278dfa0c5a46fc8df165928963e987d70771288e00282429193236c4644a2180de251a4e9c091021d024e594830504f6024c13a476f965e1dbc2c08975812a184246fc8df03b91d7e048875e8f6b2cb44cf89748edf1ed4597416782ce05ac3b787430eb2274a48ac2df122912ae05184aa8b072cbc0c38582942b0a241418b3a9427028c09a4a118f1a1dd448b82df164d0a16594828502fe09e241ec581107928361ed8b5707ad20064008803041128262c7805f07a1281e59282e114072c9409c894693ff134c47449f3860a1cba4f0c2f90a862a224efc57715322c9a4eec0af09ca118a4edcb31145a257a4ecc1ab00691d1e6f882f51bdd0aee3a382bb13ae359a15dc2bb1afd275e6b88d73170e357a4eaceab1d52254459649d38d8e1d4a4e8c2df01ce06b42f241cf833a073c1044507843e141c4404029805a00a40f44347964a0b8444e4331868e0cc23cac1b10f290ba6009800f165e1b8c2fc818505d1031e037807300ce031a4e7ca8b17c22a024e6cedd1ea23bc44bc85d4939735343298b271af635f41058d5f0a25112606d82e708920b3a4e4cb2d13fa18c2478c28f11e1271e49b88f11659271616f82250599270e21f89bf9dda3bbc2d28ed10d5526e65588422936b2c9c3e8874b0c0d26ce1308915013e0d9a4d8c94d165925d6457834092e712ec59d496f85c2036c166484b909620724afc94d0e7524e66e2829f1b8d245e1668b6d05a51cee570865c8ceb2a6439d46718cea19c46e28dc71b7a36c45ca8dae91070b8443fc22905ad1f9611b88248ba312d457085d08d3f004400b8301069e1384231465d9662173c5f485ec86c70d8c34f459b8b36197218dc31b1afd1d1e15d8d808d3f220c34f435991063d0a1a2c3450e8e0d6473e47e1868a39e22cbc3451ced0d86781836081d703ac4b74591965a068c3f287e10b2d0be62c88b2e85eb0bd459382f910fe2c9247ac4c112e9213600a8972903b05ec49c46ff8a1e1bfa3d0c413122d1e5e40e8b308f2b032c3d0472d965e0d542c885248d931e2439646bf92be1afa1bfc37f0d9115fe59785f90afd1b6e7ac8f5b09ce23d20f7c84d1659076e0ed8b2d03de1e5c3ca46538a62194a205c6c30db6102a4d7c8a912f926b612b820492cf259c59449ab88aa0b0a4d4cae70bcd269e57e85e68237046c59d49958a0a141c10249918ffe173a4c6cae11661260e37b872991162024394497b8a062cba4bccf0106c10fbe5988a3b07dd017602e861292ef15d4137497584120a6c3ac87f50e8925ce37180a092e328b457085ec92df03b4102496d81b6043a328cb270cee19423a2c7450c1925ae40c83b692d32cc431684cc92cf0c141c0496195de17fa4aec62d121d256e27484ac8d3b0b7c12f436993f60da2099c0df01c60812098c13116aa04ca1fac4c1099d0d961b2869c87e319a41f883f5167513fe19c888f08a2082c6af41098042007c5d8893713ca1aec27f8b2d13f62c9417080cd072604224a4c9fb165904d60988b570269019e033806b04bd251e59280910aa92236776843f911a3bf421f472380420064594847901461c8a49fca651eb510ee02f843a80e701cc03d825e80df01bc03a825e8957008400c8b29060a0e2a1e0cb2507822f1425542e58faa0b920e9c1d304851d7e010801f003211e43af414799e2051c67748299e723cf47a986a70d5210ac3e384350cc620a428f493d926e27944fb8b2c92772bac2ff43f59d260fd474a4939898222a431c43f19d2a0fc474946af9d262ea474a435f8d5e) (ReplayFast.packedGroup 6 0x36946dc466788da01b43334093815e024a0a7c14f167510861b88420961301b41b342f385e609ba583c78f15750ed61db8b5307692c16523844a96070b7c2db4b0191622b843b04aef8b022cba576cf590f663d6a305c7d10e96182a572ca2d0dd123f620c88fc95bf07cc22549bf9d8e3b644df8eba86ff0294098405980b2032c1bf415582a20552331c663040900d601e803495bb104c25e80db0959235e05788d695ab0bdc269826e95a7033417085e495a327dc4f748378bb619020cfc837033d19a63308668959f1fd43fb820883df268c0f74acd897a0eba14acdc5052a371a3acc0a3045d1c0620984bd0e0118363ac860c95972c9c3ba8a9913692b2659e888706b9271e20989c695872c9c3ea867f097d1cfe37b873e93d7357c4f54ac18456202416f82cc957f13241c5478f9cfe39ac2d5878e957b1e143ac874493d722544f54a75874e1b2c24846bd91521af2526c77b045e120677284811dcd08b6116850093d711443dc84fe902f250440b48c79dca3b9c3bd88c7034527563da88de939322a424647df8fbe1f9c121450782e6141a35fc8a90d7d182630485f90bd90a7e6e2829f1b8d14060b9850092af104c21947318de21cc2485c8a91215184e4a08a1b13d50f1601f8613078a0eca331c38709ed046e331843482270ebc1d98113023520ee53a89c8865b255c196482990762932032c9d51076019227fca7512ae13fa411c83b10510ad64ab8a7505691d1e53a8957104519a64ea8668809b29d44ab87470099167e4ab8a750b3d1a2e4ea868a88832754220427192ae09c232cc95714ea196228dc95714ea146a44ac9571129224e4ab8a751125223e4ab8a75111d0ce64ab83388327255c0c9432390762754191445194ea114228bca7512ae145a337ca750cdd002e53a800b1b2e36b2215c83b085510d641d8434957727547594ab994ea365255bca751b212ad64ea8eb492d71e2454b8a2d08791086210896a8e6b20d439a4ab393f61bdc4f24aab807e00d240bc9fb0dee205a1aec6f710b50cee53a89d512ae0cec3348a7906b92aa62278dae813f2c9c0ba8931013e09823d9ca3304ca1eca553c83b1e721ab477989790baa270c4144aa1966210cc11683868207011c08148d582ee296c60288d4953737446cd865695272a643bf8a82918b277c54c88c5164d2a46598894d0da1160e30185828cb7196c2cd4a8d93be2a0a4c8cb3115c62642543cba3075929fe54b8a2d150529f607f80b5045d29ee275833488c328b43f5409d816602740f44179916211820b7c17902de14024d4cb31129a26a2418c5f70c0620c45984a798d5e39fa41dcb2f1f4e18147d4466d94ea365433642a39b7e166214ac83b052a2ca214fc2a3053e08ba53bcb2d128227ec3184a759b0e08ac6c44841965236c46de884094e300cc1174a6d8baa3d42388c30502660b420d8c1b10e21293e3ba8a88947727ec4be4a398cbe0c7234ac6f50d2927264ab85e3164e08440a384fe852737141498dc693570c14073872e92e70c140d682e7019a18ac16b481b860a033440d496f92ae337c3d6833890870824421863892cb11e413f464b8c96255e65980e9196923fe6d28db9119123462cb8e8a9133255c31c48598132096a3e3c0ad08c51c8654b8a608d130d9c14c88188c97337c0c94461965a27dc225445d965a0d044688490886318b44b74183965e1b8c1aa818287ef0b7c11483f6884312c44b943f1904226aa1f6c60311310df61aa8603113504762cd8dcf1bc502c61be8a3b15622a043c580b1019a2c9407480e711e22cb2058cab115021e2c1be84311652109c39c896507e22ac4540878b06fa10c459484270e72259437c878d0162273c59386f1164a0b9c5978721099e277c1e1824507da047402343f18b9e21621f6c37d0e72259424a86bb08622ca45588a810f16109c26786f9139e1e3412a80b10de22c9c59282e7165e1c843258ad715ea2bec12283c3061e3d242308d5f05fe0c346a682bd057636246ca866d19660cb44e58d911b5219c43d68ccb19be13fc6d28dbf0b3219e46ed8de7065e0d146d78db90332277c1f689d51da23da454b8a8f152a39ac02384bd098e134c2cb8ebb1392183c77c89ed0db6286422e8f390b461f8c6e78d731bc619642cd865f1ce60c7474687ef0a6e19f475a86891d923b7434c83650d420fc419d8d9b096600d41aa8833090a16d4371842087e3275474f8eb31d8a1adc76c89790baa3d447b0851f04d610ac3e384350ba613ec7ae8f4d1e7a10fc7768eef1dca1aac24283f08c972b8459642458b96170c166411d820e1d6c08a811d099102c65588a810f160df42188b290e721e344e786f9099e02c45588a810f160df42188b29084e1ce43c689cf0df223fa058cb2f084e25943908b27164a0b9c4ef8b2d1456011c0838105068e078c04b81e10c96091401980b105aa0b34117811d12be170c26448ff92ca2cb44798b2705be1b442dbc2290c5a245a218c37d0e72259421880e9019a039c4f28b2513f62cb2218c6f9060a2ac4540878d139e2c9c1e4c2df07910df651c86f91562273c424837d0b6e10c2460ca6d0bdd16de1828b2712c60b7c10e82d501d203344f28b2513f62cb2218ca39099e2ac44e78b270df205f4424896302d210c416f8229122e16bc2db85c30c32188c42c8a4f0452)))) (q (q (ReplayFast.packedGroup 6 0x2cbc03282f90e762cc459382df1652180c3c686eb082618b40ce84328dd72c9c3c68b3116520b7c4fb88288dcf0bfc11282d68cdb2a6c2278dce8b8b17142d7825a824b049417c87890e7507464fb89e4824b019459382f9024a07443c681ab034e19b234cc4e5166919b654b866d145a2a22336ca9716620e1c37f8a88890b3b94773847f88fe121459d41d1824a2c9c16f81d1059a08a44ed41d193b601945ab81d0854b2cc42fb895683a327dc07489e4833b08a4286850b01d5049609289da83370bfc16a4125964e2cbc032866d13ee051416f82f90c5a08a430c89e501d21fac09280650dcd049639d878d03a20654539882905aa0c3c17f8699070e16b40b98501024a06241fa8b39033606743628b25086e098402382a516761a6c263810a8dcf27dc3168b2713ca03a401f89d88d330be43f585f7145a175c25a8a970d6a06641fa466d85f2143c3f546179bce0cba2a3cb27042e1bac52644bb9eb228cc7ad42f38c2e12ec17943c58dce081208cc5f7040a0e1c437406580ca0be43c4873a80cb0f1408c8b4100c910c651680b082330be44ef88bf13be0be408c878d150904661148b2f164e3ce44ef83c500ca0b7c6ed8e6b1da2353415e82bb157219b417c8f6908623be40668a8b0e760b3416a850f03a228b45178f4919be3aec3d6887b06120bfc0c98b291b5e272c3c5829b156e2ce46d482b50ce236f454d82ed0eca37a46f1867b065e166c2cb8e730fde3a3455a867d0d163b2476e869906ca29440a282290bee2c9c79c857502320b7c1e383cf006a0ed447480ed098e176c0b9816f0db6175c2a38930917f2cc45168a8a8a8f085c3508546878b0be41e2878d0e75208e6bd8ab6878b0f1403280ad166e2ca226acacd075d0f165978b2700ca08a41e281ab034e0e1c076808b11d90f160328b2f078a2cdc26a473b950a301454043c584522c9c02386d3078a0e1c076808b11d90f1606b83c489ab2cbc032873b1b5e2ca411484310b56163473f8b2705be39ac17c89df0aea3ce441180cd14a203b40b9850102de24c428c82171e923d6477c8ddb1a9a0af415d8f69169a135455b89cb19be064a26aced1157219b47ca84d490472c9c032804701ae276239dcb270a1a142c24d873b13be0f1452886e28e77143c17c8a8a80cb2c94032873b10462cc451680b090b3277c5168a8890470be45938823043a18b44d5482393f620844f280e90de20c141e4878d09822a0239dcb29104602b417c84130c5a1bfc39d878d1501208e59289fb00ca2794378890f1042130439c891d10391cee3168229164e0b7c48b44a599922c946a68b2708a213fc17584f888f7277c1fa4065965e11ec0328b290c060d5459384a50356069c18089dc894b2ca459382df09490196032882308f62ca410e806516622c9459382df11e603a439d48238f1a2cc417c8a2d15011cee18282d488f70194056cb31145a1cea032c4ed165e0d5459385f700ca06ac0d3838708c603b40568b29165e17dc2768355164e01940d381ab070e118c07680ad0f1a0be423d862d0dfe2a0223dcb2f09da2c9c03281a703560e1c3c68f490c9635342c78d5f0a26272c55b82f908f628b4540447b8b5639ac6ed8d4d057a0aec3368ab91b5219c4176867b1cfe1a1c6d78dbd0eca379c19785971d163a8455a868b1df20d542fb806d08da16342be8b271ed23e5423d82f908e911ee21985d71d7618642ed8ec910462aec3c7859b1bc62a6c2288d711ae6084410a847a81db0fec426406584522cbc2fb84ed06aa2c9c16f806516521f1c42c862d06e20b3407686e3169e213242ccb2500ca2ca459382df13f620a2411cf391da23b7434c83651d8a1adc76c8979104501965928b2705be2d5c4fd80651053279407483050785208e79c88290baa3d647ad877d1046150422ac8c7111901965928b5700ca28c46028b5280cb2c9459784ed16ae27ec5aa82290bee0d5459382df05f201945708a8111e61154074829b059a0f145ad8001115216bc102817314de216424640659b5e2c94597858d09da2d5c4fd8b551df208a42fb8f490b560d5473f864b13962adc59382df1bb639ac7688d4d057a0aec55c866d05f23da47ca8a8113ca03a4378891716b60f1414d86190dc6000445f82051d7605cc28089310a32085c7ac8f3900c92d6e20d8b3496b30294243846496af2c0c5934b5593be2c945aa8a3116a52d5617c89df15152d4e4108b3907e92d3e0b98880969b28b45454b4b81da0f125a4c5151ae503ae07582cc8f8f106c3e3484d870e21341024b479d3a2aea5a2cb3115ce200c2e748ef808e23ba5a1c31106312b361de83ac919f2b3446783ae96830f1c1e7857a967f144c228446780d601ec23345479da2170c75d8f951d921aa476e842b1de20cfc4bc83290baa151c21a43c586ea0f12474c81911d12ce637888f088f711ec59d48e991d20ed259bc0cd10f5085e7728ee7149a121423f8216966b02ac231425d84ba2dcc12f4b3388a23692595c4510cad2c8e27d8b218ba610d258fce751d0d2c767438ed916373a740f3cabb1d89049608c812503cd1c86458872096330a7c58bc00511ed2c560ba8366962735c46b9821104ca1f7a54dcda515352c4600284f8953736bc4898db91535135675d806488d311b4234834909a92c3e5708ad6961b378c2cd4b0b88a2) (q (ReplayFast.packedGroup 6 0x1bec46c871312510f2e50d8396878f015403b43bd9b36368c32a866c87233b7c778438b95ee18ca10acd71042a35ca19dcf5d08690c8e6cd851b14722aa4449422d952e2a1210fcbd10c6d02de05b878905f21cea10cc689052e20620ebc02102e3028c1c54145831a062c46f41439a9a2c9c51c889308ee04a65a48d70816f02dc03282f90c5a27dc4f681d10e761fac3c584c1033226142484117834e087a089c92b078504367ac886d1eb502de5938113016e18b44fd89e5104223ec23d8065121e0be439d829b103a25fc48480470e0e2ce426a40b7816e2cbc59384df0afa2e7c08b8b27164a011c16f861917220be40a283bd07f61cec12a808b0f161e3423d810d012e0e4c34d81430bb61a7208bcb250cbe0b7c2be861917220be40a2873b0f161e341e182ff11d203b42ed825508f62762089c0b7165e163c5938b9108ea3d2426f857d173e019412b81a7043e05c42808173031214647ac81130c5a2c9c16f882111f608241fa881d118a2422089cf391b36353415e8d5f1ace337c0c9851314a2368c6d78db9164e0b7c0d383c305fe0c3c0b989311cd6376c15d800b1b4e19c421585ab1b7e166430b85970d0218b477c86191722169417c8f69028a2c946658a03008e1eb436988c509fe3aec1b381cf0cae11045868e730fde29f4347836502262c942d58f69079e0e442678e7f021628b409f8f9514860c8a089c8e909fa176c51c82610a6e050c5a38211045e3b1419d82191dbe2a9c3e68f950f160fcc1fa40b79722137c17c8b27016e0b9c1e58e6b1bb6353415e82bb00162cbc2c78d5f1ace2e443168cdf0326144c5288da90ce210ac59380b705ce1eb40238f490b56137c77c80650b4a08b408b82b5034e36941e18f391b7e166418286171b5e244c2cb8b0d0d0239cc3f7868b1d7629f43478365078e16ac0328b270226075a08bc0b700ca137c59380470c5a045c1fd82550251045e593865f05ce2cbc17c873b0f161e345788b27008e03b412a847b053615ec26a809711520f7c4fe811687972ca418283c30f1a1cea1e3c5ab079e075e73f812515e23ce4597858f1996169c6af8ef900ca16947b48d4d164e3aec0948ec50fee3b7c77889790baa3d4435381d51f2a1aa4553833f0cd20ca451c811b0cb2147c6b88d731ec2280c10c84ba83ab2bf43d3412985f22bc439d878b053611ec454881d09aa27f44f6897f0895045e1cd848c82270f1c50d83b513fa27b205ccd710fbe35ca05bcb2f164e197c26f861908ea15f45cf858d00ca2c94584822d165217e418280b905d2069c0c2895d11020f0c13e84f1016e07540eb812909aa044c59d83cd022e110a05ccb2907962ca45cf80ed073e02a40bf8381026a01d405c8367076a045c2da8143099612521e5c3cb01520fea116c62d15e2208439888a9045a207226fc62d01d2033459289fb13c911d659784750b7e142c286850f05f22c9c09982df059a1e345404475965e142c286851d0afa2e7c2c68065164e11d432f81330dc61cbc17f80c9164a27ec1c384cd0bb6177c59d84df11da02ac04c846f134a124223ac2f908ea2c9c0328b2f0cbe1b8c12a829b103a032448449d9964a28845b18b150af52426592899312b908b64ae86cf12fe28ea075c2df0c5a08b407540a1883e02820c1c013001e060a425c16902fa212a0bdc16902f6242247dc16513b1059e0be880b02cd19e6008800f11f50d1633c834485db0bb41a2467b8cf219ea215c2ed0cf50cfe215833e866f10ac19b468b956a1a2a55bcab51d9529f655a8ec886370c6c55c42bb85762ae2197cde9065d29466be8ab68c0b181459743238cde0c8a0cfc19f165109a62b582688b0b0c2c2c2421f843e2d3a305c60b164d250e5808b2c8d7b250c35e473f81d21cfa4b9c23712e5160e2c18b2e93a318bc4e8481d82d220724afc95f16610bce2ba82f28feb1fd455e4035819600d2064c0c914a127864ef89e08b3f167c54d49bf937e2cb247fc07b14f9073e47f8a9a832b06540e7495783562d2a32fc1ab12ad0c7632f831c96cf10fc3568eec96cb08dc1c446ed82761bb25b1c2310116096a5b0c08b0c8d179616f892b0bc904ae054812a941f283c49d489391260c725afc17503bd2d7644587f310b52d6e13a806b04f929ce6e7865a8b3f29cc47f459b8b3e166a2b4c237060a15a22f2c0e70bc92d5e54b88b114b12d5637886f504112d4e50d890e85a70b7c11482d2969b08744d543cb87960f340954b4188a2195259cc9fd092114a6495852889472bc42514b35860a08dc39747318e6223d2584ca1b12b9197e32c844f0cbd2c164fb89ec957718b455d4a45948a2c12566c6690d592aee11b89aa8e9b2ad43a689789397272c55b4aab9d3e2aea41dc62d10750e26495838894e723246e7478f840a089c44041e78f1e079a537c3551611286603d84648ba733c40a58cee886b09ac27d842b0ba60cfc21a832887e30fc405849dd89da2d6a4ecc16b1671255e0718aaa84db27c450c89ec829f09b434d414d829a053a464c5a71b6120a6414831c917f24ac166487b91922ca2437c3591ea120ee270837115b920a6595865e894b33246a684a508a2001441d46699cd639fc2d586688bd717ac1fe46eb8936153a092ce87168d019603282f90e7501963c48065024a0be451687ea87930c141e44125824a) (ReplayFast.packedGroup 6 0x224e6d8889290bf337c3d68894825b2c9c2168771025a1f2442f412d964e1dc4216812c9197143c5ab46c5965a253c362461b965a021430d8b25013227ec24842118422178c5934847901217ba3dec2e1043a209236ecccb164a337c3d68322839727e449d41c98392072c003459b8c9614c46b388230a2611441de8d9b0a36166c554865a8d8715bc3de46838032006c00e85628cc7215456946158d06211a2b2c1b10ade159202cc05906e5162e1a586108a0b2cc45708504897f1a1425f45058d8e173a1e5c6690d5502064a083ca80b301645988615010227ec37b894d13c90206274805f16622b842c58b2f06aa0f741ef894d0cc6143c282865d0101198e07280ad1651185602c8b25037a2ca4598894d015902261ef88ec80b3162c02c8b250112017c2768b2f0a060d542fb88cd07ba1e8453743a188821a32044c059164a022431489fb0dee25044f240898112140c597408980b22c94276805f0112162c597818306aa23f44a083dd0f42232c1c183a10db9137e5518a0e87831b0c1e040598112162c02c84df0192060c33145678ace0f8c2bd456b8c2a15aa480c4f109d204422ccc4bd0752166210cc3df07ca086247bc08b040923be10182008f2b1e54102429d90c61d3c3034219853a08621adc6cd06b523b61a483da8c77250457489a102f117d62fa84f30669115e3be8a75104d103656183a684ff27ec4ea416d828a2b0c4da8242825b1f2431d412b9342115a078c8a9123103861a5822e81130dcc0b688ed0a1e0224598894d12be2ca40de8b250705030e552874f081902262c584ed00be03c447680c30a1e05b44af808189da017c2c58b29015e0c445a1812d02560384040808904fe0804019847891db039447640c788f2031c11748ed965223b40b680ac91db05b44a68b3091d32cc440489a691bb2cbc0c388dc80af015c1ea48df953228b452c4457933a0e9c341845688cf25c459842a188ce08ba146c28d1031087e22383a7043d0a76150829d045d1c8e4fb89ec82db05b420989510e45235e24c856482db18ac0b648cd965e17dc53341bd80be0c440de416d82da140c59748cb8372159222bc457097d05b60b684330bee2cba464c93f1eb1031e04880c68f6f2cbc2fb87b68be717cc53d45398b2e14e2448c18704e921b66d18911161906962b781a48ad715ac56a48378ca6178c411416d82da2534391c69f164a0e0a34fc62b019a20da0c1cb2f0bee060a078c0d101e20f722bfc1391425129606880f1141906f627688d6836b0f94480416d82da140c597416d91222c9437b872715c228b454c8a6114b205dc0de8a2d15c2224459289fb129a1c9c2c5822302da06d425288d3165e15fc2fc872310d906f63948b28836b017c2fd8b43015e1a7c070412b837a06d410280e10255224620984bd0c520e142cc485989c212b241bc1b90612220a41aca2d11a51fbe6e7832e8bd7176c2f542838b2e0a0a29cce8b0a711d5e32587568fd7011c25e81068fbf2c94665896e8fbb3a8434547db9472169c19147cd93be29623e3c3230cb2169c51c47578ca6208a3a9c8ef164d1d36315894d16611cc6458890c8e272c9c17888ca8d97090406f872e8d7b11dc241812888f71d9423d876b104511ee6e98b1708f51ac602381a70da5049673f85ab024918fe44587890c7d002650e8aff1122002234eca8b150a1e2c161422585be089448b46899ce62c72336ccdf028511ee6e98765090611ea19fc8f700060a7a194c33f065118fe432835c88432ca444587f3084107be57881ee8c6f196c464859a8bcb0cbc1a241ef8d9a07ba1b0c9bf06c11666067895a8af306b422445518fc23a2a29ccea10e9910865948757106a1082291c7130ea5141e0648204833b177c0ce41439b5e2ca46cd8d5f1a9a3324325851302862c92252c6cb134625f20d4c1a90a0d050e2528657028514762fd88cc8a3306b41fb8b6d05a513f625a8ae11269028657780a089f703a4501435b8fe61cd44094337866e0d6a26fc0c900b2126223dc211104511d62fd87c6886f17dc5508180884310dc5e9863e854f1f6c3ee8b3c82970dc44ad414394720a9c241814319e233bc27c814b000a0a7a20fca2f0d790a260c9851285073a2c127cea114f908b62ef84d312ed028605082f90f121cea0cec5db0d35028605b82f9014229943c6873a82b333c40ac8cee81d717a441b40a1965e02dc59380a1045a0be4592828301d628b4540878d160503ae59282df04520be41418a0b11622a5c127878d0f1606741fa86c3091a12d429c8641083e03aa127c2f90e75028623a8a2d05f211ec5978789164e21642be858d00ca2c945598ae111a62ca42fc82f30452093c050852104f102865978065164a11d423d8ab315c228b446982f9164e1e2442c8229016e0282116c2f90f1208b2075c52301d50a0e0e886f10dea13043f5424f85120a0c21040a186e2028459485f912ae045c2f280e7075215e4054861b049e259a23dc475145a2c9c16f822905f202dc48b878d150111d623a82f90f121cea23ac47508f602dc1528b2e88eb2cbc2858b270cbe08fc23a447b964a2acc59780b7164e197c23d822905be060426ac1a7122d11ee285822508e902de2a880b6886b3cfc7a68f630a3e09ac19f8329164213ec7af8f390d610fce35689c2879f03fc1a48464879b))) (q (q (ReplayFast.packedGroup 6 0x26ce09c89d2917f03d40328b2c90e3357c2f18b6a90c324ec30b47bb90821d946de8ad31b5d1ca616f88be8e030dc4380456592822cb211ec23d0775018e0318b2e8a9727ac32b42bf90c221c459e4063819a2c9415f82c900c60b14073897716590b1600b80111662142c0c04063819a2c9415f82c901d22bfc0318b310bee17344e3406380c60334592837101d223cc59642ab93be152c267406380c60be42c08a2d0f122a02031caff057e0b245168063140a13f4596406386aa279c27882c9058a2bfc51687bb07a225d457f890306aa14943088a2d13ce13c403180cd164a0b1415f82ab059203a433389b102662c5c03e8b290e5218fc59389310aca10c41ed89b3096a16cc32e47bb8f121be43dd843c96df0f441174a7b8cce1842340cb25037a0ad666f8b250f5a0ad233ec67d0d0229e4745434f89da02bc1a78a7a8407192c289420185f20364101820096db0a3c050487b90f62c32499c941126511b606880f508d92dae6b388229693143c5418503165d0f0659289fb0de20f02049c09316511c76445871c917b2cb422589fd16910c1e3018b2e85f70bec1838b3a8437086c3ec8b2691470be43aa485390a6278a0c1cb2f0b1e060a251c97f0945210e45e88a31085184e4fd861296d32ac439d4b619b7a374a5a7c3d10ccd12fe54f84be960b130447e47a5952e1e9257fcb2f019a2c9407380e301be1b8c59880e911e62cb21ecc3d907a60be45434adb9ae235cc3f187e91679081e442885a808b2c9c103804509852a3e2708088951b27e44f8842c89d713ac59d49f593ea27a2543c3730e7528164188a5493cf03a40738111165910e621c8b308f4b2aa44ef87a48f77277c3dd491186660282255c4ab16510d763bf835c920703a40668b2501ce2cb4422c9fb0bf91e9654387a48a8b143c2a28a8c80af0d9c2c7805710291e964ef8aa9075d1cce17c83da8bff2a544388a0515b617fa353caad151e2a2232dce7f03221a1a2fec9e7180227922cec74f0f490a4e32c844f0cb501262fe8b3080630a4c2ce8844805300a42028049006114d648185350a761a6a21ac6a7086908d611a8b2e8c1b1ccc306403f964e00fc48888e50c1d1e4e59785810a061622342caff164d146631585188be70084011837306ce0d2c2c08a0c887317dc21c4471964e1a143c9405d81ae00f402e4163844611c20b0c16302c216d42f946e989821ba24b1c1ab089117f651685fc8d272ac4349473f92822c121e6c6fd0df61b1c1e68963132117f657185fc80a7014c13b46d5843a1b5442b86fb0dfa141459646d581d206b431586d50e7e2c92282cb31129a14125a5c56f008e1682185c7d906152d2631a83410132041240ac815045d153e495854e967f1ef45c18b36961f2bf44a28a2d161d2c861aa84ed08dd282e5058685154a1cc243fc2df10fd2c7659885030c520a92100c31100be080258bcb2f06aa1aca4f5c64b13d51d1e3a384ff164d2c561aa8b0095bb2c944758a0292232c9c01f80968dcf113c23b8b2886370c6c6b882bb057a35346a58b851ae504ae0958b268c6f18dc2cd459986e2166210fc21f16590b6616c86e68e7b05ac39e488f911e244202ec01100b9293e5978b2902fe09e405a8778941f223c507445788ae2cb221bc437166107564ac81d4910318b456e487d9562293a2b3c3730acd17ae2f58b308fd71fac59241a586e60692116c2f7045913ee37b84fa81d703ac59841ef83de2cb231fc7f30c7d05160c7814482f305e4596423b8a1a08ec44045fd966217f460185ce810f106c12080d3010d13de20c84f68c7718ec59644df90fa137a110c22116c105ee4b1817a864f0c9c7724837906e272a584c01d00320842581c023003e0842580c60308c91f2e0c481f90f952bfe02386d295df012c0824083945a299a013c0c5004e020a1e8c3db005e0f42575ca2d132105c61428683165205c42b146e18dc22c9a1b6c72706da2cb256ac5f9165d211e4238b3094df29bc1aa83da957b2ba45758b3c95730be454449eb93d6296255ac2f510d60b42018c03103d11d56597861116f614aa2bcc62f0af10c9e77383268e7b1d5439e4aa995322c9c02345d78b1e017c2eb8a08954f28b45494aa3964e21ac3b884f492cb25945944839966225644748c0710712426570890895431d3c5718a5e8ec71dfc3b14a7b802e00441c385fb08c5299e54b84ce94c3208c2f189ca94b3357c5938d4b0bc62cfa4bac9750a49238659785f911c1290e35d859e894b12941ef857a947716041a883d094272cbc1aa876e86630ccc198459f964a010c09d8106877b167c1de4a0f92222c324ecceef087d22e63ff88b8868728341ea805500b608bc1a18204939f1aec4f249c3850a132a4d3c285134308bc1b3834b14191e56064879492fb061c188828092ef25341c1479585c61e523cccb2d129a1e622c5c58b045d25c61788479018e05d4238495b812a199a130c173043209824abc5fb1135175e5d183d28a232cc42fb86e30bad13de28884f6820727ec4fe8102927f143c4e78be311f90176434805c9277368c4208dbf0ec9044e173811282072c94173810287db0c041f6492989c2244e1aa806c9223192c2988d671046369428b859f0b3524361a983ec92132cc44a685ce91fb2a6454146378a3618da476c32f15a62a6a1bfc13906fd) (ReplayFast.packedGroup 6 0xef4128ccdf0f5a145a113c1f100ae2cc443286f70f122d7459482371cd603341138b310c5a1c02113c897140213c42fe89e5126e17ec43942178ce2089a0f8ca2d03e2015c735821704a20ae4183843b019a06e4184875d059e352c17a883708e20cb221dc8710a62337c0c9430792f6376c3e18da905da185c3de82948573015c73581f1154a2b8c3a7877110c60ae40b38b5d0dfa1bec3d542b983e2337c0c985310576015c7358217165236c45ba8307035a06e443882b8860f094456942b994b236a442081cf0bc9094602b8e6b03e2085c57189b10c562e0c32e8991166e2ca2126c61705d9089e43082ec842f1dd454f8a8283e307c44e58cdf032507c60f88ddb1a9a0af415d80cd00ae39ac3e18da905da185c14a83050c862cfc3c68a7e83e307c466f8b271652353415e82bb042e36bc3d6819313961d941a2832f153613fc31f8cca83e31ffc59380571cd607c44b98a91165907c63c48a7e80af089c6a682bd057609341138d4d057a0aec21d867b04a2089c21d842b0cf6015c15c81f10c96272a0f8cb27035a07c46a682bd057636a43dd42b980ae10ec2158ddb15621e2439d42519b36369c49d864b139509365ba867b1082353415e82bb1b52192c4e541f19bb618746a682bd057618946ed82c105722c9c17382c708f618ac59880af0e2609343f983070502011c2618d4d057a0aec12883cd03e2272c6af88930a2611446b987e90fc61a0457a8afb165a253428346818c5626a459646259b5e1d9432589ca8c3b1e245b445078756279223dc62d0c5e2cc451686f88877089c6a682bd05761f0c4e58cdf0325094666f8192844f089c15d864b0a61089e02b800b0876015c2838d9b08f610ac33d8ddb0d22366c23d842b1bb61b5433d82270d3e2cc434088630ee206e4569861d0c4a0334170869f043a1fcc1288ae31661094632e85e7165e143c302881f015e237442d897d0a6a1bdc12885548d2336bc34887648a0f2ca45ba842b0cf6376c1078da9114a2cc4283877f16d110ee6d38671085619ec49d8ddb041e260c10789ef19be064c298843a93df376c3bf8b6893072cc466f81930a6229844c18ccb16e125260c98530914b2ac457246918c9614c45b98a608d03253459642278d02089c6d489830d211a065988cdf0a0e25cc0c98da914b21a02449cda90d011b5623d842b1bb61dfc5b480568d230ad4340cda5054511ee6cd80570f86085c23d8b3f0eea2ac439d45078d3e25cc4388d4b057911ee2d38cdf032614c453082bb001619c43398da71b62366c31f8ccb16e1089e3f98863044e192c41b8d4b0daa1c72113c8710c9614c2107cb291b62113c5b0405780ae0af415d847b00ae0af415d800b0a0e083c113806300ae0af415d8cdf032620dc3e18da90cf60a8c3b28da51b5e229452c45079b36369c338867b1276192c41b447b965236c45ba844f0cf6374c6de8da90c9620da14acb291b5e169c5b04031852a2c243f8803088771a7c6af88711ace2c9c23d89731b5e36f21aec34f0a0d089e3d6820f00ae0af415d864b106e1f0c6d4867b0546369431f8ccb19be13fa107c057057a0aec6ed842b0f86192c41b405780ae0dbc1078d4d044e35341b8835d1a9a10ec325853088770dcc438893f01c90d765948daf0c9614c453082bb10e22dcc10b8d9b0cf6369c6de8dd30d02222c031886b0dee0d744028b2d120223c43b9843b0d2204ec58c468199962dc2113c22713de36a43e1867b05461d9449d8da51b5e366c31f8680844f2ca44a483730636357c49f80e4841f2ddc6ed842b041e085c11387c31a960b9c6a680cd13a621c4325853080af353432585310576002c4498b791126015c6a6805916592de64388da90ce219ec420893b0546366c6d287f31a9a218c445835d05692dde15d864b0a612dd66d88b290016113c33949ef8576192c29849499b521f0c420867a8f87002c6d4867080af224c3258531057606f45948daf042e19ec3b28531057635345308b731b36369c6de8dd300ae35344358ccb16e1015e54c8d4d1272120c5968b7511161dfc37b835d100a2a143e18b2f0ee6015c14784f113de25225bacccb16e11d966d48dbd0ec9211637b884496e718fc6658b7199be1eb413848938c9614c415d800b1a9635346ed842b0ce236a443881a11bb610ac0668217060a190a306c2c30c19083e44983750cbe083a449ccdf0325085e6d78b29001619cc33885a71b36369a107c5310576002c0068d4b106e36a4338867b0546017452c8da4841b085c106820f09091f6e3018b2e883b0b7c20e451b8a361f6a221c05b08851f6e3ed889296870eac1dc89ec914b017c5a14873965202bc18280931149013e1178393009e110a3f3c873000d15fe06683050afd1e7e06686ec8c03012c0238600898b17dc26242078fe6217410346af9ae235cc58487e715d9049609286af168d00de115821d0f3e2ca2017c02f006e110a4b4cb31082625a2306c2090e821832555c62b0a061762331c62b0cc519865a38aab14f21982279c4f3066b163419a4aff9472281658487f1163127d650b89f492f70aec3258530907f06243dbc97b0f6d0a2e41f828b165126de77289b71dcd0ade5938a99056d27ae73f86870b5507160e281de82c705d40b141378276015409b49e7966208a40648729058a2cba4e9c1a107fd)) (q (ReplayFast.packedGroup 6 0xdb640f8b2e802b00541b641a5831606920afc7f9137d05760af815c877b0cb41de405d801a0172196c2d706590d6e25f8b26858336e438d8ec484e309c441142ad88821a3a11ec8af14d6295a0d2c18f06b502d657b863c80e314d413b404589a20114597850316621ffc28783eb1659011602284d100b22cb2022c04509a22c9c0d24045858201c402284d10c5608f2038c5c1165d011616080450b822cba022c2ad09a2011438e80af0fb60b241608b2f0b0623744be834d016a08bc03a80710c7e155238ec4d10c562ca44ed8b2c847b218c59887ff047a1c720a8c6db02a204320ecc1d914c5207e117834d14f51fc66d788288f07332c3e346998d320812146c28d06cd1ade3c187f110b5145e76885168a6313c427081108a2f1adc76e8517103e14c2268cb2f110a2642153c4d1136e0a9a464c8c910c22cf2511c50d02dd22163c48ab10e75164617388c4854f0a9c2c848678826105c368485d8f122d72092ce751d0e0492145cdc70516371242dca23042110fe42d843e9067219c54a81ca8e632a5c4fb8730800f21744428833000d23be5ad88ee94b32d0448946618cc23b12348cd670d21255e6d8895716511db6278876c947b18dc2d387ee8c6f2ccc31b49ef968e14c24e5ca9709822a0a4dfcae303a926d62a889648ad339cc2b449579666255a4d7cb33168118966d186248ad3141c2b449a989e2139448742838b560a0a4c8c35509da175a4c1c0631bb503d659785f70dc61842068c0d101ea11924a9cb27164a1b4c372820483af2ca400c81d691db254c57089ae91230be42c088ec86232ca418888908ec7357c30688950ec525ee4a68ad692e72ca46d8844f10510c9e1938f3c92cb093c2d5486d889e21b24abcdb91227113c08e44479282111a2f4c5f10bd22cea30acb27154a26d4172861504850e5e27884e5072d032e2d28ed11db1013e065804e921313c450d80af09910b8e2c082e2893f13c424f89e291db1e2454044978d76125c4f24657852a366c49d44c59ce61312235c0610cad11962328baf08d523061848a3c8483090442a4031947200c418e45379cea14da452c35f086b0d647a884348b9b25444a685cc8a572cbc2938bb90a55225e5938a99099d224e2f485db1555223e1ae8b2b028e04a2377c6ef1661219616a8b8305a11d66594875912c921867ac8a691eb5216e76889be90a317dc489484385ae21c46a648378bc60a24595460d9abe18322b4c24f0ad2207e53c8e868fc313a437647c392fe212a3ddc3fb0dc62c5a3d5c05d040900ae057802a8633016c18c476585ea218c16643dd80aa0f723b1cb330f720cb23aec4f109c227b23abc3e109b60f6a3a3c94d126e10e2029c13b00a51cf6596828f09211c7e49b84908e37047458342d785ae208c52889d7040513be2e6850f09dd1c4e51c821116551c065a0811d09861b56227864a864f10fc1938eec8d23208c32781928d172cac327835c8d030dc4547467d965e16043aa4635965a2bc431a465780be1f1232ac5f706aa27722f0c5f710a10b8e1aa84ed05c50a7614e8b26896f178417242e385c612dc102447190ee11c2329c2031655192e6d78b2a8b2b2ca444585948c6f2ca46d8844f0c4b36e43f741938326208c52889d7051118364a48d6714a221c46a682888bcb2c9c6a585e30ead16661968b330bc6353210bc66f042d09361e6843b0ce20a541264597879a10ec338884104990db6008872706da030424684b50a2109c64a482708ad33a8c53e45319d462ada28ecea30d15145e7508ab68a271f8433e45078fc23a3227fc5970cf913162cb8e8c865f374419744c39ba22c3223dcdbd1ba90c6e18d8da688a30c6c6d4400b8636002a15dc2bb1b4d10ee15d8da8879b0aec00543bd8e8e19521aec7470cad0cb63a38da485af192c32942cf8c9614c20c9c1930ca50b1e400860c8573210c10442b58c5e1c6c42c4293911e0a4a11ec3cd1661058611e8b3082bb05740b04267911e18da128c4c5165d00de1148036844f2ca40578966843f2424598405d86ea0172100c17d0e7907be5758b30839f230459840d583e22cc402b8e6b044e192c29882bb01aa073c0d0820b040235344e587c30fbe03342288893068a1794476862b04ce1e240f7873a840307c459880d5039e0c24066886303420b9c02b8e6b04520b5c3158a9f0efe2cbc54287630a1e080459487f30e3a1bf437d84c0840306842fc81870afe08020f7cb2f03422a6c50385f9030e08020e7c0d5044e332c3258531057607c459880571cd6352c41b87c319be1eb43a388930bca073c6d8869f164e1fcc445871f0dfa1bec19640d583de0ae40f882271996192c29882bb1abe359c53087c31662015c73582b5112636942f28a9b039e0ef42bf82cf1b621fcc4458b2d0e3e27dc48081d10bfa353449b82510a3a255c06a821083df0ae40f882271996192c29882bb1abe359c53087c31662015c73586fd0df6337c15a865f112636942f28a9b077a25cc2bf821f058e0d745968941065a357c6a6825103de04a21aec35d02e608ec597421f965a27dc59889730cbe1eb46af8ad3034e0d744a0843b165a1dac17588b1043d10ee28b8d4d153e0fd2196ca9f07e90b3e32f82e70c5a15a40d385988573089c665864b0a620aec6af8d6714c21f0c5938d4b14b2178c4498da50bca) (ReplayFast.packedGroup 6 0x3945988945015a0b3c6cd82bb041e29d46ed8617068a2c940b6867513d639fc0eb8b2f15c200dc5948a2d0c1217bc73588d10fba113c6d88f6919be3be42d2805f05963aec6d1824f1b721a3c08e8b071d8a0e444bc8363064e1ab433487d314d504863e98b2680bf2ca4182858f00be061c4e9831103420484477834b0bad0fbe59280e502da2cb4598894507de1b442338803121e2084104898f1095075e59280e5166205b433a8b2d128a2cbc1b98a610be6276c5948305043a2b84304828503ae13b4265416d86e22cb45988ae101ca251459780ad145a00dc594860901ce13a4142830503ae1a6418280e7006e2c9431789d110ca28444fd8b2705ea1ed454c816c8d33194459383c916d21a0c40a82f91501194654c8775150501c65988ae70ff201c22accb2710ee19421f8c4ab134d0fb64c88d5e87bb0d545ac836707ba08ba092c3550cbe1a62072c559165a2cc45928a2d07da1f5c4aa8b250ab22cc459683ed07e216ac4ed8db1165217bc7358e7f1df228b47b48ed1165e0b3c6ed89911abe0b2c75d82390b2e185c34388d10882093c33887d31a9a080c3618d9b089e368c6dc811d160e04940724955964e1f4a3ebc6f711e51b0e598894d07de1e6436188f28fa71dd447e43ed87da15645938a990eea2cc45168a82896f1f4c3eb84b687db2cb459783550cbe276c1f6478192aa2d121f6c4e5165202bc182823307d90396762878101c909c613882ca8f033b6421f8a7911191b0e4548b548ab32cb45978b310ab22cbc3618b29015e0c14119831914b115664ed8b290c060c1410e8227012602bc59289fb129a2cbc1aa84ed0b020dcc58a807b06ce283422689e512ee258402a80e9164e23fc39785590cf91b0e4ed8b2c8a770dcc36144d982fe149c26c853b05f519fe3ea867f0b3919463c0865094031dec44645ef945a299a2f3cb310bce17ba413cb31145a17ba072c97906c63ce40724697821a062c41340e59e7a1a5c46085c11e9203922f3cc070bcd27ce1aa83d0916f0cb46dc476381d227ca395c5f701562c820a3ccc905962c943b18b3319e233bc0a3872b025111c62388b2682931b6c25d82ff029222da38dc6f50de213022e7ca010b9e17f2380c5831e7229b438d45cf8de20fd221ac36308690a2e66f8d9b19922c942e787010516047235bc4830d6d0d766cd8d4b1b5e0d745948b2715fe0c8a53ec2f510d6245a53dc62b01050a2e44a828b162121e61a8836f07ad0ce66cd8d4b05ae368c59383bd067204742418d9b0e02047435bc6e70d6d174e6cd8cdf0326368c6dc8cc910f204742618005053e174c1ae49d385be274a43cc1931b4633245928db9023a130c145887894d30fec534431981c60c6253cc7130cd129d615d863c94d713e451c43c98f1a1e241e44a6980b61012017c055005e0f52531c3230cd129864a688fb10420b0a52bce731cfe3a1c52b4a5989d20d541f646539abe194a27ccd5f164e353410184f894af2d1c2d54a5196520c1410e801f004212ac5bd87589383270459647139b361dec24089c10e2514fe6cd82cb1b46357c5938d4d040614fa4e0c28b1272231a4dfc94116a525f65658a75048524be4a089fb13d203a459a44f996561ee427c438992060b7c1c4451f850a147a36ac7ef0daa0cba447ccdf0e021aa46788cef028e24bc094451f89560642193cf490b4a22344378f390d4a0c9c28f4653964e352c2f18652824b366c3a4866f1dca3b9c3bd8ed9138204a4762897302491b1e363897a87e327ec4a6867507e113e66648b2509f22caa23bc7ef065e11dc0948b2a89f30bac1ae888f031e13e2413cd9b0d5e209c59586e7147125865588a2d1532108a354c53f0d5229643dc83bc91bb2a643ba8a8891833d24352487989f20d72421cb1914711aa6489853e8ceb25645a945cf8e02047444a85d3053d14fe6d78db91652047435e870085970b3c421407196622bf4165404580e22cc4596894d008908e62288840808b01c45988a2d008a0b9c0d086ef019a08e2165c9450bcd03967a683291ec61aa2022c045165a01c45988b27129a02b4594830315c6039428785cf15321d3c25687b10a1e08ac40182cb0ab219d2072c53f01ca2ca229fcb270e9e01c45988ae3153228b452f87f9165e29541aa858f0c2225d429f8878915b28b447e4879819a0e4c460485b99be1eb41de481f945a23f228fc5c1103d0d6608d8328867729b47b0851f0d1e22341b28f3d06b23d3419d48298216251c4564823819a0ffa327c64f05ad0a467b4851e851b0a44146466b880e39fa256ca2f0cd5117e79c87768403080412141578976055c36d43778a1e23f21a9c4bd06ee12b20fbc9f910f22582038c0450612033403882e1078501c60fb80c9036e18643118b2f0bee1b8c03841f7808a0c2406683e880e32cbc18480cd10d20d4c22f81f700e107f63ba8b6883ef07dc0fe8524864f3d247b18f4d064d1f8606787e0903f1aa4194464f8c9e2daa3edc4bf06511c7676c85ab163509c60c9864f04e11c6e7b083290a3e12fa354c51f02351a8e6b38a5086b30d64351469786b23d4a2eac5d50d4519ce76f8ef28ce33b7434b466f9dba3bca1e6c3cd0ce5199633786728c7b0f34338400b801619c22e0cf930d51046e7c9811a8b073e5435444d19f2a199225fcf95023507d64f181f513c9))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c593878d1abe353410180370caa2c944fd8ef9045213b47a488fb13ca08240748cdf111e00041e48143160e39cc10286690a2e05cc51186ab087e0d840148a4d06be10d219dcb25165a00dc4fd862b024a2cbc1aa84ed0bee0fbc3678af106761e6c05b863087df0494593865f05be00dc31186190c5608a41f7873a816f02dc4ba808907b90fbe59783550bee0be417a8a0d0b5a09841c343a9965e00dc09286550c5a18ac1aa87890712143c28686e307f6197c25c8b27153219221c4cb25024a1e2401b8b2d06762aca1c1cb2f006e17dc5928a870687271c17a433b965e17dc4a8873b05eb2cbc1aa84ed05f214bc16989751746199c177c05507b10b4e597897514dd077649287c4824b2c9401b8b2d024a07743ba8ab104522cbc34a896105a62a644dc88fb09810b4e2fb8413163a13ba0eeca990c5a18ac47d81dd0aa6252c517890f103a246c54541dd91f62c1433b88fb15322a1458286f5055e248c0884125965a00dc59381dd05a614642188b2705de00dc1148b2f0bee104c31682a5058a143409242ef806e2c941148b270a3223ec5b4829b1422252c40e891d12b90b4e01b82d30c561872169cb27006e2cbc44282c18a0614ea0eecb2d006e2c940ee862d137d07765938003165a00dc5978b2503ba2cb440b8b2483bb0e2411481dd083a250416281a7035624ac1c382bf81561cac4d2861a85172cb4578894b121509d631f8b24849325345168ae111a5077616f8b250712253433a8ae1106a0fdc2db878d16d105c6558829b0e75017e32f80ec800700dc5978b290bf20c1411b8003015e089c049823300be047e057811f09da01ec58a405f964a2cbc01b8b2d1652000c02f862b0c5a27ec18280af046617e447d817112960a6c5b441718c5a2ca40578237060a2c944f2895d135203a447c876d157e016c1c3405f80062ca40ee8305165e02bc1198037046e17e40498227165a12ac08f8171006e25345948b2513f6017c4b08b2682e30b143888249099a0c641c3411f86fa1954276836714d20e1a02fc23715761d8c4f24003965200dc0ee82371bb62cbc2fc8db11d762cb47a482cf164a169408f8d9b050a147c25582bb14ea083c30b8345000618ac3168f691df226fc4a089fb1cfe196c2208171006e000c3158a2d04ea00dc001862b145a1f4c75d81dd165200dc11b8b2f0bf2047c28f8ddb059e366c15d820f0c2e2c940018b2d0c5a18ac4df8e7f14f639ac468824f0b4a250457087b513f6051405c8db100be0b2c6d18db91abe0a2c5838ec507220a1453a83450956196c2208ef912f2043466f8f69089e3d2427c8a390cd21ab479c833a84eb2c9c3ba88fc82e302840998e6b11a2093c3478171165e00dc59485f9046e0a1416782bb041e29d46ed8617068a12ac32d84410a3e39fc73588d1049e1a3c2278db11e92017c16582ef1b460b020b8cd4b0ba62c1c76282ee8267074438d8a66814304340c584568007077401b8b2f165217e411b8b2d060a2c94508894113f6028459380030a1614340998ab509ea2b2c4ea81710e2d000e5978b29000600dc2fc843302e3116415f40a180062c94596817113f62504594803703ba08dc13a8a11165e17e414284ab06ce0c1439786cb125e0b4c32f892b0dc613c40d3836f0c8210cc4e18405068612d406080050141000e5928b2d02e227ec4a08b29006e077411b827514222cbc2fc84ab050a2b8451687b5028a000c59289fb006e2ca411b87630bf9000e59382e5056e1d2c1218003045e17cc47e4171965200dc0ee823704ea28441828b2f0bf22cb459289ab01ce05c45938005128227ec55a84f512f909d65928b2d1652077401b823707062c9c54c830507120b4417a8425035e107c27a8acb074e09d45928b2f165a2ca40ee8037046e0e0c182838905a20bd45658425035e13d42fc83a9164a2cb459481dd006e08dc1c18961164d0ea64fd894113aa12d44b44275928227ec24886130e062d543a18414823f2c94596803713f6250459786cf0922269415f40a1828a0be40508061023e0b943e582748713039c074861287072d341c1416d90ee27ec0b642bf96520c142fc80af16420c6415f43838ec6184a19ac62d137d0c4659785030caa0d3c18841dd83ba2ca401b8b2f164a1e841be43118b022c5c17141dd83ba2c945968941070507765978037164a2ca418881dd154608dc59689fb164e21ac56583350a06143c3284335965a17442ad89d4864f22a431a43118c5a00da0eecb2503ba2cb44a08ab283bb13a41b88b29165e00dc0ee87890bf20bcc11189d11206197c182887f16d20cd40b881a70d060fc41d4857d029612c450a827912ce148405483310711077659281dd0dee2cb44a089fb13c90bbe1c8897906c61a8438042bf84660e1a0eec62d006d03963c482bf159100de01b8b3101ca2c943eb8b2c83af2cc456c8af30bd903965988b2d15c2039401b894511d22ca459287b5165e28b43c486d106e21824115828503ba2cc40728b2d128a2b8401b88e9165228b43c481d713a215820ebcb2f1662039401b8b2d15c2251447483710da208ac34181d683bb2c9c551886b15322b2c4dc82430d060994274883d1029075e5948ae1128a28b4304889107e1061e43b867e82db2cb436782ef15860772090c01914a100de59881d7145a04842d583ef165a) (q (ReplayFast.packedGroup 6 0x117e196845088bb0bf42284225861a188c112806310fd11564fd894113d102de4d7845480532cb44ed8229005202da22ac9130c96130a220ced1111a27643bd84810d560844531443f8452245218cc979063110d673f8ed11cd62ca42278db1023a1a241e5ced1111a276438983ca864f0c9c596442b9b622ca422783cc87131d24211431986c60e22146c305063109f6146827c884b1d2420ec6a112f21072211c36512f20d6220eca6d05820b8c25f8328882b1e04598440b8a6e198214bc27514960a5a1acca6d0baa0d621fbcadb137a02e21acc2bf05c60d621f7c337111a12fc3bb8290850323fc14043dd814e121c58a43c18afa0f8c1ed43b38eee3d741d4c6a505220b4c15b832887070b6c127874912f20d8c58f8b1b1db2223443786a505820e0c19b43438e9225e41a143958fde1af436a42f386ca25e4179438990de1a941608329070712fc22f829086ef0a2c1b283608297366c0a5833886d312fc1c888e305c50d8676c83610ce6006c00f897909760bce53685d505e60b8c3ed43619db219cc4bc8a6d0d4a0b0419484bf05c60a443be84550eed0d0e53682e3097d0cee76c867312f229b446082c1066e12fc1718291021a28043bb404d84ce146c73a804c865b0b3c32782ca85fb18344a4869085233d8c14842f39ec21342135cf6104d50b8e7b0829085b739d428342d39ed22c8a160cf690b050afe7b485c0856f3da424442a38fba19c214bc51d0ce10a2e220867084ef1f7434742758a3a1a3a124c32d0545082659982a284032bbc592414b82961aa20a3c623028d07de31582c083ab1e24508419b8a060dda0aec68b0a95053654e81f6829709c42cc4145964e151c2b9848481cb28b437b85ff0f121ffc45c89f50d4e051457c80e4828f0c340ae414595b22bcc56b4009955e00220a1c9df076504963ba8a9910ee1b0439d83f50dea19dc3b987af0b3903b6360862d1282257441082091152128c40e40eb85b6066a073ca970b9d038e3608b2d128227ec59388770d9e2bc42ac8a9901be1ed42608145159e08243d1820081bf2cb457889c8806f2cb4145882111e90056596894113f62b8420581d51016243c41082090f861172001c037165e000c281850f002a04941aa822900520dd40a140298a1a1b8c1c380de800700540148125165e13b401b85f7165a2c9411484fd13f617340a287b501c62cb40148037024a2cbc59282290bee000c00a85cd06aa197c16f853b016e09245168a11122e2a040d382f9070e037c49583fb01da0004506839906861b7c41040e3964e1dd454c84df05ca0adc3a5874313aa13d443a8a7d01c628b4541842305fa2414030849108ba1c143b940e3965a08a42fb85cd054a10cc162841b10aa0d7a05bc5f7054a10cc162841b12562114112405f9eb604345208760802b2cbc01b81250caa0d5400a850f0a060cea00ac037024a2cbc114802909da17dc59684fd0b9a00543ba8a9901ce017c12b8b25165a27ec0928b2f06aa13b401b85f7016e20842f9858106e61dbc1ee845c80bf00dc09284ed165e00a400a877515322cb411485f70caa0d541fd805f048e0044071805b09720b8c202857d0b1a192451684c101d619041e085df029a206417f827680bf2cbc1aa85f7086e0e1c516805e81cf2cbc1aa85f708260dc437f805f907a0b4a00acb2d005200dc5978b25045217dc2e689fb0caa000c59382df0cbe017c367827509aa005202fcb270cbe2cbc014853b165a00dc11484fd00be2cbc0148125164e14ec16f8b2d006e17dc2e68b2513f60d5427680e708260dc4179814b12521ea42ec82d30962176c45f80650b6a158c15482970951017e02f8017034e0e24112405f824a197c16f8b2d005200dc59785f70b9a2c944fd865506aa13b408c8387002a08141fd805f014a176416984b301320cc439385df0afa1634265834102ea11fc14b826280532c9400180370c5a00a415f8b2d128218ac0a38a9906bd051e75d81251cfe16ac5928b2d006e18ac316802912822cbc4c881331cd60b3c165843b0c7a2c9c66f8d5f1a9a080c0a382a30cf61a1c22089fb0006366c5928b2d006e18ac31681330b4a3be47b48e7f1d763d2466488fb156620844ae8ddb07ea26144c98617111e291440e89b5160e3d6c79c868f1d8a0d941c886a112f20d0c380435f91f620841fa42bf965a1b3c3fa828b15e20d7c53b40df965a250406f82be86bf2d544c283688687109c5874029965e00dc09286550c560d54014850f067500a601b862d0c5600a405b433b8a1a1b8c1fd81438cbe12e408bcb2705f2237205bc125165e1dd401b85f7165a2c9447d8b050e761bd41a14015840a005407640298752376c5978037024a19543168ef90c563da4311861913223aec5968f49164a2c9c16f802906de0fec47d892b04ae045c0b983951262083405b828b05362d541c140b79da216ac7358e7f05960b3c21d86570c2e234412787490c7a0d144f584410d1a25e41b1853f0cda295c33486ab087e2292014cb25165a00dc4fd8125165e0d5427685f706761e143c5828f00521b3c578879b016e1cf2014cb25165a00dc315862d06761e143c5828f02662c9c32f82df0752376c7b48ed11d76049473f85ab19920b3c5978991059610ec31e8e6b08561a1c2208d9b1276185c468824f0ce2368c3c28b2d0f16) (ReplayFast.packedGroup 6 0xa2139ce7f0b561e1c58d839112f20d8c18c888d0d5a19a41398daf0afe0c1479c802a84e71eb46a687c70d5e3ce4014418b8f5a01146af800b1a9a0af4596818d04061a8c4a08af1164e0b9c2d38ddb16621f946d7827303150c1e5aa861285db2cb43678b5514ee261422a4209913e0bfc4ff418b8482002c59382e7008e2cb4578818d019a09fc0228d5f1a9a0af410186a3060e376c2288b310fca0a5430b85131b5e1eb466f85a50fea3aec0c580e3199639ac2b482091d760ab47358f491a9a376c77c8e7f0b561e1c79c8b1b072200a418c86af111a1f1c566420984822cc4114820884ff2cb44a0881d1152262445e4273823a12a4585824d99960bac3b5827e841b0be459783550bee11d4371872d162e09cc08c420996d20334364418d9da2002c6a682bd164e0b9c2d38ebb0482376c5988ef9008a357c66f80cd0c1a11741448f39165e17dc7a4818d1e923ce40228d5f19be117430680cd0f5a09043fa800b1a9a0af459382e70b4e2cb46ed8b3104122e44311861916d21e343c582d5051e0c146d78295049a185c1768e6b09fe00dc66584a9023a0cda104cb2f019a002c59382091661063673f85ab0cbe051c32a86e3030e36bc14a824d0c2e1a1c1b48619041a2cb45788a9705da1e2c54282f50a5e24dc29a818c841b39ac468824f05160ddc1b28b1b0f0e04741068b0a86d32cc459386550cbe1b8c1858017086d0cde7688ebb1df215a4145837706ca102c3e3820d9ae21abc1068424806f2cb447d803685db2a5c36283f4841308a406482c50e51061e0668305069e044a0a6cef90d0e26d41458749083904962238b2c80533be415683910839002e0228d5f030e090459880290f7a0494665800b08be0b2c0fe8623060a2cbc5968af1019a1eb42d585e31bb6337c2bf885f0412185c79c814d141e352c32f8b37034e033459884ed06aa03241c38a5d07f614441e0819c829b0bb40fe89eb1cfe3d2459685a51d763be44da82ad06ca00ae59685a51d763be4276802b01c612ec73586a10f0e0b0458d8369065100a66ed80451abe061c1208029024a332c22f82950c2e07f473f85ab05960b3c1268687166218643118daf1e922cbc5968af10b4a03343d685e30b4e3aec77c8cdf095204744da82ad066e169c02287ad1b5e049466584a9023a07f473f8a99165a2bc44a08009019a05343ba8787163e39ac23886b502f22a141738557133a267c25b8aad120a05043a884b0866f2c6c1c8897906c60c6444686ad09da038c3348f390f8e29b46a586a505ce0b045038329097e0b8c25d8149098e167a071cb2d128205e44c2873e805336bc0228ddb1abe337c4a4860d08ba093414a86170482011459781870f5a16ac2f185a71bb6357c19b80e30cbe00a219bcccb09520474289833719be03343d68ddb0f8e279c6a543379e723d245968af1128216940668ebb1df20b6c12782ad06ca111473f8b1f16360e444bc8a6d0d4a0b0419b84bf05c60a447ac8f5b0eee236c3f6888d0d5a19a41c986b505c2155a1e3c13b078d0cee77c851307420d9435082c1065212fc1718a6d12f21d242b4833b13690e0e77c82db049e0ab41b286a105820ca425f82e314da25e41c88b1b08162c7c19dc66b1cd5062e4fd8b550bf9061e5988b2f0caa061c1a7837d0f7a18642de833a830f2cc412085a71bb6062c08e84c91b5e1d3c54c8045165e17dc32a87ad0eea337c25484871996197c43b81870dc61cec59686cf15e214bc17a823d126e1cd401b87f710250cee597814709da03341468a5d040a14d4470418b899239fc06685ab048201142f18ebb1bb62cc477c8d5f03160c141a78b2f1e92051c32a81131a960af4438845107060cec73580570f0e1a1c58d83ef0ad2185c101820887df3ce41bb43838f7a062e2648e7f0b5609040228ebb1bb62cc477c8d5f165e051c0c58f491e720cec73580570f0e1a1c58d83770ad2185c22f829486ef3b4475d837716590cee54c874f165a2bc430c85f7019a1dd44658a850a5e0bd429a893705c206362ab86b48317132473f8ed1019a16ac12080451d762cb46ed8ef91abe3d240c58e6b13ee22c479c8cdf1292183422e824d052a1a1c30b89b5051606344f38470831b0d9475d89b5165a2bc458f838316363b9426e833a831709040228f4916622cbc32a84c91cfe3b4406685ab1d762cb46ed8ef91abe015c3c3868716363b6479c8229058a153c6a582bd10e2114414a8617136a0a2c339836512f20cec536818d03161a940d182c107dd13261208ab10eea1cea222cab10eea1cea185c0cd0cbe14a203bc04307ca015409d8077088a0c2a20ec36508390a8626482a0878f010c1f283c689df18ac594823705c220920b6cb2d128205b2274ccdf0f5a196226ac37911c90906598862b165e08a421c82c50836215406682e1059908fe11f82410069134632a884c899b17cc26541dd924e0772179cebb0ad2133414582f2899b3aec2b487871d7619bc38e44c3851202da05acb29025202d456d44b191121f9a238cb270bc6337c3d6847081f703ec5b744a999be18346af885f094722dc3dc8b0a89131eb42a544719b5e2ca46af8d4b08e21e0a223c9f7088d121e3068d5f164e352c2f182891615032e1c880cb0ce5121679c87768903047450280b6836b01540da400b88be002a23fc31b0015))) (q (q (ReplayFast.packedGroup 6 0x293c29a822f0e760d2c4514141826e2a64593413f8b3e22744d041378126001c51684ce818712540834093965e0124003862b06e616040fb8b27165a2b9c51689611532030c48c8aa10e4e159c049879309ee0d5429e8757047e19540a3885505ba245a049c0070092057c277407183a6065c13287b3027d01260038a2d1e7201247688ddb03e23be40228d5f165e3d2403884310bde39fc73585ab0d0e2cb44a683eb12be073c1158b290c0a03342768093044e0c140578ebb026e2c54526807b05960e8425d823906ca0d6430b853880e305040038ae3145a2cb44a680708283001c5168b270eea23f4593877515322cbc0038a2d12c220f4024835506e613b45068b2d129a0fac4af81cf04562ca43028093044e02bc1b3807b160101c61f5865d0456206c5944049800e376c0f880451abe25647a48b2d1d762b9c0388b291b62050417380471e72012451686c30f2e075c1158ccb15f2337c165885f0f5a0334182881b0472128c16a8083099e185c43d88491cd6144c73f85ab0afe05847ad810d148e268c45e41619abe337c30682390c2e169477c88d1049e0ab41b2835912f2265c1c8890f13da2c6c66589f913e21e1c42f8adb12ad05060038b2d00e22ca45938775167e207a09fcb2f0ef219f4070c17f01c104f606682e10b3d04a604c8715040104960f988bc823f262c76840df8af61c9c3b0405f8976290c02f40d58c562994064885480b7222c3f98a9901be1bca028c05b0cf100c65938d4b106d002e1ba87ba800f001c5988b2f0bf2002c3c48237060a0354593812505f2197c01882570ff61fd43a28189073e1b8c10283510a4900c60058b2d166203545788b27008e0b9c08f8941019a1e240188b4900a22cb4578827f11b1014608889e50d761e943938985117900c6596800b023e2504003803101aa2c9c5988b2f024a0be4558857f156620cc5788aaf155a011c17380cd0bf21e2411b80b503a207d44f289010d761e7c083810500a205fc527852d040e1d443f6890507162cf2028c13d027e197c0238b310bf20d9c1c989a1069603641b78755030a03dc10283ad00a215d40b08623064902d6596894115662bc437e86fb11b20fd4454881d016a22f41ab88b3115625fc4ba822f13da03dc35d87a4824b00c400587890e750356597800b0f122cc40cd80d50e82002c3fd8863006203340038b31165e17e43c48237165a2bc43fa8a310e8a2a6452781890c022ae413c80d905c20e6c1c640d596622cbc00587890336002c43180450bc62cb408f89410b4a00c466f860d019a1eb47a4800716622cbc2fc8789046e3aec06a8d5f1e722bc430e8a990e9e39fc30084ad0b5615fc46c868703a221747358db10472293c39d8ab313ca240417c8ccb0d761e7c42f84bb134208bc31b836f06ea03644688185049e08140148b1b0f0e0a4c3728d4a823f2cc40038b2f01c702bc18285f9046e19541aa828d09da1b8c58081190f3e23840c2828080fb12542cf4031800e2cc459782370c560efc162841b0cc5001e596800b16521fcc4458007164e1dc44318af10e9e069437987f515321bf437d88d9051e0a7426088a9103a07641724007801600c43c4804705ce2ca459680cd15e220cc3fa8b2f00fa10844a080090e762ab400388d9040e17f40fa855d16861aec3a888bd15ee1c9c31987a51482133a003caad00122cb44a0883315e218fc05a88a9028222f44828473000d01f6005861d0cbe03343c4804705ce222c3f98b310caa17dc0a386e301c60bd4396852f126e10641c3807d1256231406f86f310ba07842ba8535095e1aec4f240e380161e2439d40df8dfa1bec1fa4031966207dc597402b953e2a12005cb310482002c0158b2d15e236c46ed80451abe337c3d6860d01be04944a08031165a250466f860d1abe178c54c895710be332c1af40319a9a080c43d8957049a128a015cddb0056352c15e800b008a357c59385e316d6165c2288841023e090459682031b622c2c51e851315e21dd454c816d19962ca47a485a51d76337c27487ad0062038c0158b27048207f2071ce7f0b5626d458f82ad16360e4459685a51d763be418c888d0d5a038c334402b85ce2cb408f85a515e2002c5948ebb0482376c5988ef9008a357c66f80cd060a2524306845d078621042cb878d0c2e2da42898e7f0b5615fc4da82ad1e720d947a4802a823f2cc40058b290bf608dc1208305015e024c13d8125164e2cbc11981fd023d049606680ed965217ec11b8305015e024c276818704f604dc20d82a081bf36c45948487122502d65968557020e1aec06f400b965a06344a080450fea2bc40058b27008e0b9c6a685a71bb62cc46af8cdf0f5a03340c580ed199602d408e8a0f095235c4175876b1b5e0e9c0928a07166e22f40948211038e1c9c36683df16720eb205acf49019a1eb466f80451abe002c6a682bd04822cb40c682030d4611442d287f515e22c9c02382e71d76376c77c827f01c60bb47358ccb00ae092430b85130ad20ab41398b2d031a169475d824115e2062c0718e6b00ae376c3d68cdf001635340228d5f057a080c35184510fea2c9c1738047019a09fc1768ccb0492185c2898569166218643118b911e922cbc4a08009143605c45b4826d13da1fdc3c686bb13f203ac16a8107113a055c1878305016a36bc3e3840b1e72) (ReplayFast.packedGroup 6 0x71413140ab89da18145978afd06aa000c0398137158a050459783550b8e118c0558b2f0a1a0fea0a0c52501920fec03f82ab0d0904de039860515fa2b1403384ed0282000c0028229164e0bc45978355026e2c9c59781f7016104de40a8975026e142c2d8892b013d05065978b2706aa0f440fb80b0826f08c4001808b12ea16c404d4095965e12e404484cb0dc625d2039cac51532133c3028b2f06aa01cc2e3876f00ce0d9c1b9858112c22832039c13715fa1edc3c9809500ce0d9c1b9862b000608a43028b2f031216043ba8b2d00e60b841aa8ac715f62bd44b0842f169e0184298875d01d227e44f8886503ca0c3c21687ce826f1dd456288fc80ef034c1fd40738efe2b140398a9306e501ce562856d00c6019c5978afd0c0a16043db8503119a0624596805909da2cbc0018a6f00ee0db2033c06705c2000a033c003000a2cbc57e83550c0a01cc2e5806680e713b403640678b6601cc03384ed08c904d603880ac81e718842c385f48063357c01840f18df61bf446c84c1114e2262076c343065103962768419165e1e4c3db8535030a0e1c47584428173286c4a089ec816b0e841c440ad855a0e441b289790d4229b416082e3097e0ca2054cb2f162e0f12024c9fd097a2792003c2ff063d00160028049000e18b4598862f010501c658f805b8b562c6a024c005000e18b45988b2d129a02b4024878b1652016c1738005097a2cb406d804707f2001c3168b31165e28b423386ef082a180c40088a909c201c44cd817a80e30c9c1ee862d16621dd41158be306e22cbc313861f0c5e01c44ef869c80930014594857f0092001c316805b008e0b9c59884bd165e18bc51686ef0ac2180c11584e1165e0d541b886270c3e02a44f0807081532cbc1e08b290eae1a041e884d9045d01c61d88b2906ce05fc04b82b104f9012600280070c5a18bc024405b800a2c9c3ba80070c5a18bc0244007800e001441d4007966201c45988007136207ba003c005000e11244b181a70602016a038cb290ff22a44596405b800a036c1b884bd10b1001e002883b000e276c596400796522c9c3ba80051076001c024cb311159001e00280db165a20ec5988ae706e212f442c8417165e180c1aa84e1164e1dd42c0800700b62a643a7886712c207bc51688af04560f4452f80490eca01c202dc74f11bd012600280db0abe0b841664045823612141484037946a1f02003c3850569001600380370ffe2cbc02482e7008e018c5968ae7129a03b432f80a906aa13b43b48a2d1522195437180b5165218fc07280f10d7600140108b5907361242002c045006e001c02482e700c62cb407680a915ce2cbc3ff894d0ed228b430e8a910bde197c32a86e306aa02d4594863f09da039407884c70d76134c79c8ef91d7616ac0f88e7f0d0e3b447358d5f1996117c14a85a70f5a36bc3c484a90fde2344127828b06ca016c6a6888b028e3d240a483670d420f6402a8a4d045e1d24002897914da0b8c135832905a63d743bb888d1db22c6c3c38a7309d2085405c83250f22067a078c0470b3e227411780f081cb2cbc371878912ea0be439d40b591360d3c2e18b648153012432f8007006e2cb40318b2f0ffe2a440af8b29060a08dc07280b50b8e1b8c32380a901e604d205ac007006e2cb43ff8a9102be2ca411b8b2f15ce28b452a8a4f01ca1e244a687a700920b9c02380ed0afe0c1430e8063112228ac24a80b50f3e205412b864d06f60fea072c007006e2cb43ff8a9102be2ca411b894d15ce28b45978a5500920b9c02380ed01ca197c03181370b8e08843714137913a167c527822f01e32cbc1a58891099e184407b87a481db2cbc3ff81f71521024e44e88e48093001c01b8b2710c6012442e86fd0df60b0c1638b2d15ce03c2024c037164e001c5538b2f164e01245948007006e024c4d8857f0bf208dc18280cd10c61dc43ff850906e6160402885f3149e26841c9836700aa0f1c09a88790fb202a442a86450f1d024e4b080068093001c01b89b103dd00de2d5800703e201140498161086239fc34380cd028201240768137165a25343fc8ae70f4e2bec2f78e6b145a13b4597865f02da21442fb84b30caa061c6d785a7028e3b4475d84c709a61eb47a48ddb1df2357c267803719be052454a8a99199611746a684a904923ce43f7811d11a225943c3828b16360d9476c86a10ce625e453682e3056e0ca41698f5d0eee22344ec8ee7136e1aac4dd83f70f8e19a20b6c5c30b9620b41c34161800e04dc35d840902820b9c0668093165e01240af8b29046e17e41828b350786188c2df878d034e293c596894d09a6033459784950e7615fc3cf82f9045e26841a583fb0c2202a429a892c82832c9c3ba8007012622b209bc049165e050432a8161030e36bc00380cd01da1fe42d3804705ce3b4409b87ad0b56024c7a48ddb03e23be40228d5f145a2b8c2f78a9515321e942188e6b1a9a1c9c73f8f390f321a1c5968ebb1996167c44e894d07f225ec165845f040612ec45e848d15f62bd414a81fb0c2e2b6c4688b0b049e0474145878706ca2c6c3508ed90ce625e453682e3056e0ca41698f5d0eee2764355866919be1f1a0b0c13715322c9a0a0c141008e0b9c09b80cd01262cbc024800702be1e945948727046e17e41828b350f320f0c31186190b7e167c083889d0f1a)) (q (ReplayFast.packedGroup 6 0x8fc2688ae90771005e2678a2f145a28c45978f4903ba003c00b81a702e608ec75d86d3165236bc2ba8b1916c203d418d8b610fde0b2c36c40f5868a1a1c0db8ccb065a1b6407a88d91bb6337c08e8489136a28e409a40f59b5e00146cd89d7065a1b6406f8e7f0b562c243b58b2916320c6c5b0847f068a1a1c7a486af03c23be401d82eb165a068c0f185e3164e011c0f08b2d05be35cc6b887e304361fa417c8aaf01ea17f44fe83ab019a08940a7810681eb0784596811109e236bc0028d9b13ae07542f18b090ed62ca458c831b16c211fc1a28f49165e037c2d58b27008e39fc01d82eb03462c0c76883550bee03d40a686670a7e24dc4c189e5044a14d40e741e38e761e243c58ddb051e04740e889b51cd6078a0eec03b099e2cbc5188b2d07f6077406f83fb00762cbc0f08b2d0bc62c9c5818b0913ee07cc008816906be03745038211122226820f9c92b006a08120eec1dd03e60a3c1238169040907ce01d84cf165e28c451785e3164e011c06f81e113ae00146cd831b165a2c0c584835f065a24ec30b8ddb13061e2446c873b13ca044417c89fd09e20d1c40a41dd81be0fec01d84cf1e922cbc516850f0d5e16ac2f18b271cfe078477c876b05d62cb40d18d731ae2086c73581a511a2077400881691d76093c13b83650d420b0419484bf05c629b44bc87491da20e1c426806b0a2210dc1d38727096a094c311844b033a040a0eec5e3164e24ac01a8204839f27f408541b7899e2cbc5188a2f0a1e2c0c584835f11f62d544a889410536044439d84f106aa17dc333852e81272c0c5848d711bb6260c5598891012627f424a89e509f6205203dc5e3164e35c40d381ab038624ac1fd8b2f0dc601ae1a88229000a178c59382df042a35cc6b8821b0bee0e1c1988211012210fc13185df0bb601ac03d81dd08dd05a63718229165a178c59382151ae635c410d894d12a2250419882110a2217ac42885df03b9037e0f0803b13ae00146cd831b03aa1dac1758b2d0346178c59382df1a9a2c0c6b98d71019a0b2c49d8047036e39ac02b80df04aa23ec6658cdf10b63aec50182110a2a1b9c3f784ff0d5e087c30e8b371bb6197c1b38f391b5e14fc24485691472102c0e784cf0aee1b4c10283fb03e5037e0f08b2d0bc62c9c01d822901be252c0008169036e011c066821f03660fd4260881d0aee1c3c48e8b1312ba27b44fe85a106ea254a0f9c3330af5073e5168f49005106de01d81cf165a07846b98d710fc61fa44a781b704da08c40cc8a1f157a1ad20e7c0df02d22a5c1fa40df95620a6c39d403b965a00ec1148b31129a08da01dc5e3164e00ec59781f680772cb401d8467165a1d344a6893708722cba01dc5e3164e06b459682df0ed62c0c584856f008e073c1b9832b165e07dc2c08b31145a2b844a680651652090406f86d70e4a2d2c24787271626024452d87b303e60d0445e803b01a6126c4ca824481bf2cb44a685e3164e06b4570856f145a011c19582490bc62c9c5968ae106e615bc6b98d7100420f7c06f851484932c4c11f4245817a1d52120cb2d06e625342f18b27035a2b842b78a2d008e0cac175876b13fa08fc1218b1307be037a11fc8af15be296a06fc94d1286037a11bc229166208ac10e82370bcd08e6598822b043a104411bc065165108ce4ac8b30846327dc4f6420b85c2208a0eec4db09d5075610585e3164d06de0e88b2c835f06bc3b882cc82f70b840bd891f1242247411481e103aa1edc0c4869f019a1b240db87c483ab08a40d941b7861e214c43241b396d20334364417b82f62ac411481d50e7505ee00181e1165a06cc0db8b2904622b840bd80cd0d3e29944418809061e20fc4bd8a37146a0772118c00300a2000c0f08b2d036608a417080cd059a1a7c41f8883061e12641188257103a0772118c181165d077646c89e30f1207720dbc1b315a6000a0d9c229037e07041c381ad164e2cbc4b0843880a7000c11482e106fe0ffc18481b7037606cc3d880530e760e1c2878b2f05f217dc1b6421f8f1a2da2103c8090f4d080625a872083f7277c34241f1812e0acc24541ef964e0b941ad41e9963616aa0f2c0470dca24aa0f0c1e10005078e3c38b1b015907862728371110105864d7816083b32ca42fc828483af2cc4032884683172ca42278db11b36252415d820f0315074e598880900ca25342f34013837e003c009862b11ad073e593856f0d09071e4ef8003154e2aa45af8b2680cb28b45f48065043e2cb20e2c091032e097a0d2ce6b0b56015c343419f8326357c2f184c2816b093c05a419780d628620c6c0cd1365062e0c98624808b21bc35282bf008a0ca20bdc06513b62cb204ec09d03d2023c293415384ca054c0a841718dca0de20b0cd9b0fde1adc36a415f964e0bc44ef8aa90dc1050616b86d9000a366a05fc3cd0c7a169c6cd82ba81771fac44e85dc8163033c4d940ab964e0bc4023856f0d0a025c26a81e280e71eb44b78cdf000a052a033c50d06a5019659780ab05f2160423084ed158a2cbc055858115fa02c42c6857d05f2000c0398b2705e2019c1aa8ac70c0a011c4488a8115161e344ef82290d0a025c3a9836701762c9c17886bb01ba2cb4122806508da0e3c26540bb875a0ec405f837507f61bac24d838701161864087879d006602ec23e4137964e0ec41b38175012e) (ReplayFast.packedGroup 6 0x2f60178b2d010a28b457084cf00062aa454c89df00ca25ec115801516ae01f40638001165e00bc5968a2d15c22d5c4a68085099e277c00a800315520ec41f285a10f4a1c9c52d8a99164e0b84032897b101a0784213829b10421cec17c80cd031a1d6c09f8a3303ca05d405e81df011e14aa06ecb2d13f623cc383848c818f000c0a18b2705c2063432f88f7026d021600a8b2d145a2b845ab894d0006078404280e1164e011c09089df156604f4372814307f616841d883e5165e2ca403e822301c22c9c00180c70b522cb44a681e1010a048455989df008e0b8400a81f101ba0d1c11741438d622c9a09ec0cd000504860428789005e28b454140e1810a00bc55340b9965e28cc3bc80e10c210216594802f010a03340014085827a02141b78102810b01f45968a2d15c22d5c0368003008e00540908003008e0ed445083af07c202142ba80b8827b28b45938a99099d04861d887270f9901b600183e107c602142d785df00d903760668002817316bc036c5db05f60fa201bc5ab1cfe39ac594844f023a1e1c58d8d9b12e610d433485a516cd005603e8d9b165a27f44a6802f145a2b845ab8003097a337c4a482bb092a27b406e89e50172376c0088ef909a6131c73580571d763ce45978f49024201944bd803715322c9c6a687370326357c49d82890c2e02dc27f84c50ad200542048430802b16ac73f8787052e2c6c1b280cb12f229b403685a5002a281c36e86690d5a22343bb83a91eba3d6c08689a3148901b632f8f49165e376c75d8b2d1e7200bc03e80031da2038c0b685f7028e0d5476c8daf00da05241e583b2806f28b401b819515050486114802f145a000c594812103b20c143de8b370bf2170c11088731436133c3c6879f13be2a6439d822f164e0be4252836f0225040e0178a2d00060c143de85c30442044c44b40b9845200bc5968a2d15c2000c25e8b5113fa253403d8b29154e27944f68b270df6215c37e810301722cbc56a830501c604f432f81630a460dbc46c837b135904f62788b290f3e15fc1148b2d165e038c1f881d90f12260441e8367148a2d5c52d84e30e4e050a05cc02f0c39026e4d0801d80320074265402f965a00bc597408584460f941ef80c680fb0014001402f800607dc59381650c5607dc5938a9900060b8411480cd035e0dcc2c081e1129a00bc281800305c203341b9858103c202144798315120228ac501813d119a2052017cb2903b2048459f802f0206053c4278af315f201f435f80b911b22a3404d402f862a2404017416589da25840b2409b8e86181a03ec3730b0217cc4d0807d099502160fb8b2702ce01943158a9900060b8411480cd035e040c04289fb16aa1c24383870b0c16103447640858c5603341f4830d05c208a448b85810ad600142818a0302d221540458555027614d408a80850b6616e404d858a82d30c3417f81f7164e0dcc2c0856b045210641a8889310322584506410390ae1bec37e8102805f00bc40a416586e6037c2fb83550b02001417082290a0603d450985b3038a20520b1c8a91176261c31c415f8d7e10a20a7c6f7167d053609d88c2826b2c9c2f18d5f1a9604d46ed86f719be332c3d68266826b2c9c6a58cdf033d04963c381e882072b8436340f5965e1e4c3db80df0bee0d544ad40ed83c22cc4076894d165903b60768003035a078459885791652019431780db1582209a063c47905e2058c06340ed83c22cb40e989d11651037e2c089f2816b08ac40482848127011c45e4083966228b40eb407b95c20194103407599be1eb4138406f837206ec0d088ad164d01ae54c815e80773d240224017896a1ad40e681788023000c0088b310076020c03584bd01b628b42678aa90bc62c9c2bb8b2d04722b8400282df1ae22c0c3d28371129a1c9c2d088e5162602444b68125002d01ae01d8011166228b42678a95010639ac35789d7000a366c18d876b05d62cb40d18d731ae21f8c3f48ef9129a276c2338b291b62083c227806f13e2103c1968ed108623d2436c8e7f0fde16ac0d288d11e7201aa037cb2d002200ec4ed8b29089e2cc44a684670c0a36c45488ef9010639ac02b85e3164e28b411c86af000a366c3b582eb034635344eb8b0301ba279466f83c910ae12ac17e818b16d2376c0c8865b0db239fc08e88d11e921e1c4f782751d762c6c1c88f39084501ae75d80b480230324008401780ea01bc13184b511a9004679c86af01be16ac0ea85e3164e011c73f81e11df200ec4eb80051b360c6c23f876b05d62cb40d18b09002e037c73f8a971cd601ac59785e3164e15dc0238c05152e01ec36983fb01da178c593804701be07844eb80051b360c6c59682df1a9a0af400881690126185c49d82030d4503b601a820480d723442f18b271ae203b40d381ab038624ac1fd8b2f0dc601aa076c03b152e037c73f8ebb0b56078477c8f39034a1dac1758b2d0346093c13b83650d5e3d2435080f5129a25041608ed101d903d659785e3164e15dc02386d3065603d459681e101be2cbc2f18b270aee011c36983fb05be2c0c584816b02ca23ec0668a030cbe08444d0820506662db207ac0df07f600ec54a8a97180a178c5938577008e078459682df1ae635c43f187e916062c24066865f040a00041a8829b15020be450684a513422c4c1c98091140e26cc081890f0732)))) (q (q (ReplayFast.packedGroup 6 0x1e2439d409580f203241ba8b2f0dc60fec59785f9030a0362044c545165e0d2c3aa4083862a2cb203dcb2f00f2088c23c8789010601ec11380c905c22cb404485fd0d7627ec04a82f90b021cea04ac4ed01920d542fc800b141a025425c80910ebe1b8c2c98459073a02a2044c4ed06aa0c4439d82f9041a002c25c408380f601e4041837d0c3a15ac07980e48107286c4f1856480f7078403cc083014e02ac03d808302c603bc0448079000602ac03d80ef008e022425e837101a62cbc1198839165a119c5488605132e08ac2708355112224cc1ed8285019e02ea03ccb2f0c060d54001804701a60684448807902fe05d4293809d01661e340e38a82814f2c9c0d0407989c20d541b883d10c0612f41178a6f0122029c2538b0100f2043a077c0ab01a62cbc03d88910d01022617080028107020c5968b2900f6000c0558b2f0b022a4411587e10d02009a041c1d3165901ee041822b00f62ca40558045165e16041b98b2d0a62022406f830509ad020e5488b2c80f7100c5488b2c808b0114593877f0371019666f87ad0b35011602280650006020c0de8b2880cb03745964045965e2cb406e80650202058c00182f1008e02ac0b9822b0806069c0a78045130601dc1a3800301a6119c0d084cf0c0a277c0f8814301dd01162d58ebb1cd639fc08d844f1abe366c18d8403041e36c459681a7065a1b643f788d1049e3d2406e807b0006069477c811d0f0e2c6c14b80cb12f20d8c02284670342265c6a687df03d105ce5488b2c82c72ca40e98b2c820301943c4818080cb2cb403280030122011c17881a7029e164a032c0650b022cba032c00305e215bc02380ab020205d45978b2d01ba058c59480650806209a080c10106aa2cba080c3730201058e1aa860302fe284c293855f016607aa080c367092502ae0d7800302c6053c0698b2f165a03740e98b290f121be40d1843d164e040455482f101da2acc08889e509e2164c048808b01560de40d88a29018303044864101964e0bc40b98100835f03840d18b2701da18720c3c1870005038e59780e3000501de03b8b24802b00540d782be83d3046c21a4037823600da0eac3a303a907964148b248017002c59741e383ca2c920abc157000505460a88002803b006c00e418d85c206320a6c14d1649077637f80d2800f0b8400340f3862603ca05fc0bf085507660028d9b059e0aea0b0cd9b02c1075e10b89ea83ab0e9410c82f704dd052e6af88950295073e35081af05c6005600a8328800b0014001411b800a000a00ac11b002a12fa035c01500d5071e0e38b3082bf057c59840b5816a2cc2037c06f166101960328b30815b005405641cd802a0e0a014c0150051071600a82f28377005419d41b9915a2cc20dbc015063106be00a82c0835b00541b041ab8bde2cc20d3c7d71661068e4b08b3083432a9c598419f802a279a0c5c0150589060653f8b3082ef005458e416d802a10e20b5c0150bd505a600a843682cf0054152416588622cc20b1c96b1661056e5138b30829f28ac5984149802a24d209fc7fd166104f600a815a826f00541dd4121802a10ca081c015030103f600a864081c30c5c59840dd929a2cc2069ca2d1661031e00a83fc817b203c5984085802a0efa035cb1d165d00be59689fb1546115a013cb2908f2089a00ac02f145a005454c84ce802b00bc0018b2705e200540bb8a2d004e0be40018a8b15021e344624033965e0d5427689dd0129009e596894d005e2b84516803315ae0214001807d164e0bc400a817700ca2ca411182870c0a011c79c80bd0f1a2a0c4ef806b1492294c0ef8d5f1eb62da45978f490b56031c017878d002a05dc0018a2d15062cbc52989df00fa0bc40328b2904460a1c3028b2d15c2253401183df0696009c001804700fa0bc400a8177165a2b844a6850d0b62096c5b1881107f6239a013c75501ee1e942bd89fd097a1254013844b13da260423a40c7818e12f41b885c9134d031e75d8e7f1cd62ca42278d9b1a9a0af415d820f1b6208445b586d90fde23441278003034a2c9c1788b2d1df203741018b2b14e61e1c14b8b1b06ca032c350897914da0b8c15b832905a63d743bb80371bb6260c0f88a71138902f60178003145a2c9c178801502ee23142674085805e17ba019c02f0bde00ca013cb2f07f6009c19e407b90ae278a036c619045900ce00180cd03c201ec594822b00fa2c9c178801502ee2cb4570894d006627ec3eb8b370f7a01b40d385af0b8a03f45b182a907f60ed2019c07b005e000c0668b2904562c9c02382f1002a05dc5968ae1129a28b459785f9099e0f244ef859114a61cec5b481df138a0be401983f106de040c0f28857145501ee01780031cd6015c03e8d9b1a9a0af415d8b27002a05dc5968ae1129a3aec5168f3900f6376c0f080111df202146af84cf16d616445248a53127616ac10f8f5b01ba185c73f8ccb09fe3d244688203049e02dc3c3829716360d9406586a112f229b417182b706520b4c7ae877719be1b743d686690d5a22342d28440810b00bc5168003002a05dc03584ce80ef0b8404580d3020900560178b2d129a07845168ae1002a000c26789df15322aa43d28b2702861c9c06e808500ee1b941fd4085805e2cb40428a2d15c2133c0018aa91532277c032897b101a08ac00a8b5700fa031c05e80010e71) (q (ReplayFast.packedGroup 6 0x249c088404f809e2ca459781e100162cb4111874703a10186001834f0f29013e315800a80972cbc2fb8a12808b08a4064804e8063032c59640239b361b642408124803f18444ba80fb07b5005635282910029002e018807d1b36007c5968003014a187473f85ab019e04046af878906362cbc7a48f390016008c37b86fd0df602246658cdf13962c9c6a682cb10be1eb41de8e6b034a24ec1ca8ebb11a2093c033804b1cd6000c2d58e7f160601943c38b1b008a078477c404b89da026a011c031165a008c0f08110804700c40f0803109e2033c597801f0c3a002c0308815004624fc46640239df200c403e84f1019e0404597801f0c3a002c0308815127212ec00180a505c23ce47a48d9b1abe0c6c0588e7f165a2c9c6a68047059624ec0118b2f048e1b8c4664023805a253c40388fb0096018c01184ed0dd9012e07289e500c636bc73581a513fa080c0a08477020a012c04c81c50a663b42016cb2709e22cbc030881502ea000c02382e107ea277c016808d03be02cc041892a805b025c3078367102a00b41ea406189e202fa005cb2d06e2002c05883fb0062033c597850d04a201fc00186fd0df602240fd83f48017044401881010c3a033c59780b107f6143412881890f1202944458ba306aa13c41ec80610f9e17dc54381190c3a04043c4803100fa02c475d80cf001636bc5438aaf155a0dc477c8f391e92366c6af831b0b5639fc052801f165a000c2d289410596211450b807b0bfa074449d86d91996337c42f87ad097627e473581a502ba168c197810e82333b4408c893705e90466018807d020202c430e8ebb019e002c6d78789150e2abc55683711df23ce47a48d9b1abe0c6c2d58e7f014a2cb400181d103ea279473581a513f20b2c2d182a712761b643f783a111a20d9412781ad0e922c6c4bc878714da012c0e7820310c22a346a64101965e18744c840cf85f21e2439d40b18062032400140a5803e033c25d80a5006202c479c807d1b36357c18d820f0c3a39fc7a487891df216ac594844f1b62199459680030232169416586d90fde0d144f5811b0dee1bf437d8ccb10be272c0258e6b0201046e59480230005046601880e3165103fe30b80a8819f1e2459480310006033c54382f90192002a03dcb2d128201ec00140cf965e1874276801c817f0d541e840b1965206f400140a5965202943f08002814b2ca40188b2f0bf2000c111801f0c3a008c1b886fd0df6130444889a680f7125c03d4067855a292c151404586ca2cb4065897914da073c0da84ba806300c4596401f965a007c018c07910ae2a4200fc01f165d00be6a582d6803f01145938089003e000c1708b2d005e27ec1648a02805f078401784f1165a0442017c01f03c2042442885fc803f007c0228b2715321dfc00180c90ebe18741aa802f08b204f40ee850d0dc62ae41fd84b8805f038c00fcdaf005e00c430e8f49090601146a582bd164e046c6cd82bb16c23be47688f390ef6007c00c8b2d000639fc4c885ab026e21c44a88ebb01121b640e887ef1cd6069446883a1049e0d9407f81ad12f22c6c5368787039e047457689831546281a018c5f7082624a2017c00300ce13b406684831b5e01146a582bd00fa366c15d8b61017e337c0c980b1068a1b6459689411df2029400181391e722c9c3bd81310062022430e8a731e9207441708e7f13d616ac7358a031d7600bc05440678192033c0b3841309ca019a058c0451a960af421d84831b5e195c03e87670fdd0116001804705e2011425e80b0817709645c68262808b000c17884fb008a02ec08c8937165e04de27688508233000c1788091008e2cb406184fb13c902ee001804705e202ec25e80b0821f29cc05441019d7602a207fced1149a1d22056c9ef052d02a63c38b1b136a02b2047c19113de3aec054408d811a023c0ef40f99abe2cb46a5820319be18346cd800300ca02dc6658ddb108903de00183fb0556050a079c4bb0db6024414c825c81df0a2c52582ac81cb2cb437d894f03a1036618686230be213ca068c7ad1bb6052c39b833880f72cb4021813b01a2250424f807a81a303a437b810a80f701541f2878900f618741b9844d165d01ee1ec8355165d008e011807a81770bc404884fb02722cb405d40c38d7627ec2c940bb92822acc2fe86bb120d02ae01a838681532c6c056404f90d2082a01cc22f0726081447580390186013a053c7c7063a2ca204ecb291b6221b204acd9b053e11e43f8408995321bf437d83f4810b13c43764083965e0d44295406b939a073a024c07b00472cb4042802300f201240358082809301e404480af009201ac088404980f217ec2788909126e106c02480d1165e0d3423280f901fe16ec174803d0231022659785f902ee044449e8908810b1874011404b94e600445954023812a2cb403c822300960f7c0118629165e0d2c2c08085093a0f6a011c021004604442788b2f0b022052025c04b05f21e2439d404b965a025404e878900f2088c1a480a7009613c424a825515a2044424e84a107be02a42bd85a1066603dc01e82e90409012e11180a709e212545688111093a12841ef83d700c202a41db80f7011216840258047055e2c1459340a98a8a04dc59740a787b60f7a04ec02300f2253c4a8894b12820c842fd83490a6211a439d80f90e6502561b9809505f2) (ReplayFast.packedGroup 6 0x250406683e904520b841668b2f11622c9c2fb8a670a1e03f40b484fd0bbe005c03f86b51022006c3bc830d0a6a1552017cf5b147e017a016c02304522cbc2818a65037e040a011cb2d005a07840008081001601f4017803301d21bdc37e86fb164a0bc427d8023044602143c48a9709822d2459785810be617e44b880b90401008e011803383c200044a081d0805f078400089410e4500b65938aa50ee20784000863b13ee25040e8873f0dfa1bec50e8a170dd2130455687c91596072c0958a25025a2cf4248888703921d0c15c8614804707840008b29001620fc39f8999132e264c2ca880501e1007e735828280371dd45968a0b0e32076c0f740018006006c11480010c562cbc0c580d480032cb40f080010006033400f8a0711f5007e596801f03c200044a781d10006006c0178e7f034a3aec03e8d9b0046357c18d85ab1cd63ce47a480111bb63b4477c803300362cbc06c8003019a13b4596801f03c200044a781d1005e39fc0d2802d1d7610640118d5f0b5639ac12a83551e7217dc7a4822905c200446ed807d00da153c0c3892b0226197c2d685bd1b5e03ac187838704c214040b78189007e1dd41ec805508d6049c11783cf0a5d00fe0f0807d1b360c6c5968ed11df235340a282bd07422dac1b2893b0db2185c468824f0e9206b44bc8b1b14da1e1c0e7811d0dce0432019cb271a960af4438893b0c2e234412780ef06ca06b458d8787040602da017c02d03c201f46cd80231abe0c6c0018b2d003e00044a781d11cd6015c00d8f391e9208a417080111bb63be40fe8b69019a06cc4e782cb164e35343c688fb19be1b743118619021216b40a6893b051203ac04f84bb0c2e02dc0a284ff098a14dc047402d965a007c0f08001129e006c597800305c200b40fe8b69019a273c593878d11f614c402383c3021604542f0402d80020954597802d0a1e143437183fb165e0d5400184b90f7e045a016c1e1003608a40b58b2f0bee04843118619000600b42be8159165a007c000894f03a239fc0d280230b5639ac79c8f491bb6337c75d81e100fa366c6af831b165a3b4477c860d1276185c468824f01de0d940d68b1b0f0e052c66588fa805b2cbc2fb8355119a16240168b2f09da2142016c36709da199c02a83d28047000412a8b2f003617dc00182e10306163c02e87ab0dc608d40fc81ff019a0f0a000c001165e2cb400f801b0a62376c123878b16d239fc39d82f9155e2ab40118851005a143c0cd8032805b006c597801f1bb6091c3c58b691cfe1cec17c8aaf155a008c2fb82f480472cbc1aa81e11e723d2459680031da201f46cd8ef9126e106c1c381d113ca07d475d86e303061acc73581a513f20b3c1658b291b5e16ac15d893b0b461b6430b811d11a21e1c2b4829716360d940d6400183c2130453380030036007c0118b2f06aa17dc59684cf0a62277c54c8aa900020a6c54082f9007e130400d801f165a2cbc2fb835503c2299c26789df1532000c554800105362a0417c8b27028614c4088802313fa27ec03b80f7005a00bc4288419093500fe4f2893710a200ce59785f70006032407b803280032c9c001814305c207840be8001129623c424d89e5005e27f40f1895306ea00fa011cb2d03c21ce4088894b123a207200fc0231a9a2c9c0f0801f1e723d24596801b03b200446ed80031da201f46cd8ef9008a012437a86f119be038c2608737032636bc5338d5f1276085c73582891d76185c27f80b70ad203bc1b281ad08161c4c34b806a8093078403e8023164e332c75d85ab0036376c6cd81d91a9a0b5c49d8617042e011400f8f391e922cb400880031da23be466f80e300e61eb439b8daf0a26357c05382db049e03bc1b281ad00b6013437389c1021a01aa022cb2f06aa008c59385f701d2006c01783550bee000c383870d09da04dc5ac871e805f000c043822905c201f45108049083216b42a74023803e2cbc0fe8355153203a400d800309da008c022858f1412031446680528047008c37a86f1005d012603489468047000c00d8cdf03c201f466580d11abe217c6ed8d9b01d20764306893b0c2e007c0fe81d7042e008c30c80e31b5e2cbc06c8e7f0eea3ce42fb8f49165a0b847688ef90e7624fc2978ebb0a6a26d42aa80ef01220d940d680710e261a5c0dd402f803e2a641fa40239abe078403e80030192007c59781fd1cfe1dd479c8f49165a006c11480e903b20b840088ddb1da2366c77c82cd03161f944958ebb165236bc6a58135005e1b6423d81d70c2e26d40778365035a01c403e8cdf0dba0a2437a86f10046272c735401f803608a4074800305c218ac16681bf03820e1c0b68b2e8037002c597801b164e07da00dc4ed03c2006c445800b107e1dc40248b2f165a0164025800305c208a41b9858106aa17dc28185850faa1f443c980f5003e04241328091032e2a6427e8243105608f2025c06300ca1f12024c0e90dee281c3b884ed0016006c4458373107e2cbc281804900960d9c2268ab108d50126276800b06e60d542c085f70a06007a00dcb290016006c03081a9165d006e593801b0df61bf4594800b0f12130454c843d0621006e3c48b29165a006c4a8837d165d006e02780030092010c00d801903c2002c59489cf091e15c42a48b490a9a150c58b80ab02790126594804900050196492811080c7))) (q (q (ReplayFast.packedGroup 6 0x27b200ec0030be60e4c1b98b29003a133423c894701462b741c081231475006659780151652180c01a400d80062cb400580ed0032000c4188035002a2ca40578b2d001e004c00581a9008e0bc400680e911b222a404989c50726116c1cb849502e22d2a00cc019106200d40098015165206a4023856f05e2278c4f289cf09e2030c048808b06f22d2c46780c100710006000803a807b000403c40378002057a01ac001016900ce000806e805f00041ac402d800206aa015c001034500a60008504804b0004233402380020592010c0011521007e000815a803700044ed4019800204fa00bc00101c1005600084028027000406e40118002034a007c0011319003600080bc800f277c55483b08003000c0668b2f0452001c3158051019212640a485db06e600040b6818b028e1604081845910aa004c16c8268801339fc00f40079d76001c00180cd00122c9c03682e1165e16ac06c800f03c23ce477c800b1bb600040048b2700061cdc165801100fa366c6a68b2d1abe080c05b85a5001a39ac15e82bb1276185c02b85131d76001c7a4894113f602840548e7f066a03240bd400f801e3d647ad84e7004612ec29e89ff04260f1a007c1e10016376c0008009164e000c39b82cb002201f46cd8d4d165a357c10180b7001a39ac15e82bb1276185c2b480570a263ce47a485a500521b742054007801a39ac001805703c2002c6ed807d1b3600246a682bd057600045938737059624ec30b8011165a357c10180b70a260334023806d165e3ce41708f490b4a006401080911366131c75d856901b2003c24180190006078400580cd1e7208a40088ddb00fa366c06c857f1b5e2cac51c840b005203cc36d824b01d6070c003400f8176025414c840b0db600a2004c00b04522cbc0018001003600947ac8f5b11b6150400789d30612082c0f681f9078e1d6425d8009002a281a007c02503c2002c75d800f03fa006c0ec800d000639fc0d285ab0c32188c3ba82e100223d245978ddb165a39ac03e8d9b1df2357c165893b0c2e007c07780170006003c0fe801b004a188c3ba80470055005e6a58203135e02dc3c38b1b006206dc01b802b002e2d44011402b9eb22cbc7ad854109da0d540158f5b165e3d6429e84e700022cb44a0800313f60284104818c8057281c25d836705dd00960f08a9900022cb44a0835f1d7607f40ec800d000639fc0d285ab1e723d240008b2d0b4a39ac66581e10016376c001807d1b363be466f807501a224ec07f40239eb23d6c3f688db03ca054c0aa815680370334001400f80060334001800b0452376c03e8d9b03b220bc165893b0c2e003c3de8b29033e005a007c00300163aec0078043008e1ef40f0800b1bb601f46cd822903b20004001882f059624ec30b800d1cd600446af8b2d1a96080c05b856900ae13fc17082d1061e1dd479c8f490b4a2ca46d7865300361a4c58c8aed1472102c014401b83c2002c6ed800100fa000c114882f059600446cd8d5f165a352c10180b7001a39ac02b81d91276185c27f8f391e92169477c8e7f0b5602a450384ba802f003400b85ab1cfe07840008009165a39ac001805709fe3aec79c80111e92169403e8ef901f20054054401795322cb400081e110fa107c5188306802b2cb40f084df13f61dd400089410006115c27a870b10ea27d4464400f8006002c75d800f0f7a006a007c00b000608a441782cb001e00340f0800b1d76005c50380030f5a36bc5948ccb1cd6015c6ed807d1b3608a40ec8001105e0b2c49d861709fe0b84168830f1abe1dd454c8b2f1e723d2459689410b4a15a466f854b002a21f43498453005e0e9c01484910816026451c835d00822c6200dc00300162cb44fe8001045220bc16587751e922cbc2d2800d1b5e2ca40f0800b0452000c17082d119be22746658e6b00ae376c03e8d9b03b224ec30b84ff061e20bc79c87ad029a03442a584bb0ad2005401486931086102a00ace6b0006015c0f0800b1bb601f46cd81d91276185c27f8f391df239fc00a85ab0152063c08640178006002c3de401583c23ce477c8b2d1cd6000c02b800b1bb601f46cd822903b224ec30b84ff1cfe007c07783650b5620bc5948daf001e1e1c0548b1b1eb23d6c01888db12f20cfc53680150eee0fcc0c586691472194c064830a801f01f46cd8ccb045220bc6af80111bb6217c05b400d845200040f0807d001a003c3158a6700062cb4287873f128227dc597865f0bee26140bc8491096a026445a8387018d003e011800d000603340cf400d804608a45938017001a000c170803d01ae000401a8b2d165e250400d80d905a20bfc00789f707c60f9c1f083a5074607543988a0b020e09bc0948535033a1a6c2f484010921003e012800f07f605ec27684048037078403e8d9b1a960af415d80231bb62c9c00b800d0006017443882171276185c0088d5f000200d40e08b2d040602dc289878d165e3ce44fb89410b4a3d2401280d70b56003c1fd82470c46186420382b10056272c073873f03a20be40cc84f10dba124475d83d5025e07344d183e102a1005e00181e100fa366c6a582bd05762c9c01180111bb600041708b2d1d7616944a080170c56101c53381330b56332c5978f490bca25bc03980cd19be24ec0eb81611e721eb4503802f039a0fb41914017805a008c59689f70002) (ReplayFast.packedGroup 3 0x1e001800d0036004406d84cf15322c9c1e48006803b0c0c0198642800f00340018b2d043a006c00c801d0022133c59784bd00260094302873b06e22da417c800707ca0fc200ec02d00370034001800b167d001e00380028033006c5964015965a27bc0568b1b06ca00c44bc802e801b2cb400d8b288017002c37e803c801700f400586fb00522cb2005c00b045600540068019165d0036006802b164d006627683730be6037c013400d801a1bdc01e400d965e002c0768b2d001a006400e801f006d0076001800b06e62cb40098015165206a402382f101da08ac00e84f1006a000c27d809101860daa01ac3670d72)) (q (ReplayFast.packedGroup 2 0x5a000c003019a000c00580051b3600346af831b1bb60cb40eb893b0c2e006c7a48e7f000e3be459680131d760b8479c8019001e00940088a67013a133c73580090aa2079c2d58a990f0e03bc0188b27002a0d944bc8f591eb61df400087ed148e231c049888d023e3b62006c00b00060334001801d0019) (ReplayFast.packedGroup 0 0x165a006c00380010042008c5b4841f032a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000860080004000000800040000000000000100090a0000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000860080004000000800040000000000000100090a0000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000860080004000000800040000000000000100090a0000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 79, 84, 87, 100, 158, 175, 202, 219, 229, 230, 235, 250] 0x4000860080004000000800040000000000000100090a0000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
