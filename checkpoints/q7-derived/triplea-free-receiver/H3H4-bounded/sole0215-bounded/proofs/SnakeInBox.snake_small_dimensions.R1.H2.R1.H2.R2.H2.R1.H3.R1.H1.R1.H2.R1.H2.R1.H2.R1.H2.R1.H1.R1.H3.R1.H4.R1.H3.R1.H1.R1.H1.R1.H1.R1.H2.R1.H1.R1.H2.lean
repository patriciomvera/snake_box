import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469895)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1322240c809)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21bc34851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13623c4688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119802)) (.fork (leaf 0x16e2d459833) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3043085109211421842083) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x19231c24847)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x42004)) (.fork (leaf 0x1141a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbb56f238)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1822fc58841)) (.fork (leaf 0xe21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b22844c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3346588d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x20238450861)) (.fork (leaf 0x13a2344280d) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d642c6)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1ce32463847)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3746685d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x16a2944a885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e25c49887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b235c69897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x3a06c0a813)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1762cc51893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1181c5)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a26c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x43)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1da3346284d)) (.fork (leaf 0x108175) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1822844c891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1da394718c5)) (.fork (leaf 0x15e23c4380f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb85692d0)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15222442809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ae35469853)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x10a20c02803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e21c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c237c68861)) (.fork (leaf 0x15626c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2cc51893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3105209411822042804) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe21b42884d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6388f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5a034)) (.fork (leaf 0x1c62cc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xbc571238)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22844c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc21741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1d639c71863)) (.fork (leaf 0x11318d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b886)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15226444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1422744c895)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1e234464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15229442825) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1101bf)) (.fork (leaf 0xee19c31847) (leaf 0x121892))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1131ef)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846c861)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb4561234)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x15229444885)) (.fork (leaf 0x1622bc5588f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1a233464891)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x73)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x10b133) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1c230450821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10615d) (leaf 0xba56d2d8)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d234464849)) (.fork (leaf 0x10716f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1822c454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c49853)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x16e2a453887) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12c828))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c51827) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc28831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb0559232)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x113183) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbbd70238)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17626c1d81b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1e43a865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d662ca)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c234464891)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11e80c)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237450861)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11a884)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746689d)) (.fork (leaf 0x18e23c44887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c2344668c9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x64048)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11d88a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 1 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x820f41882d)) (.fork (leaf 0x1762ac5182b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1e43b867) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1822844c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422444788d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xb956b2d4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47687d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19226448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1822c454891) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1aa34c49853)) (.fork (leaf 0x10117b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x9211404805)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2644b893) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc458123c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2644b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x19e23c2780f)) (.fork (leaf 0x1622a4538a5) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c436851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x14227c4d88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c50861)) (.fork (leaf 0x13a23445885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3105209411021441004) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x18210418821) (leaf 0x5d03a)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0x1d21e438869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13225444819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c228430821)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ba3346284d)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1822844e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d638c51863)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13222442809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1201c02803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc76871)) (.fork (leaf 0x13225c4a889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x16e25c1b817)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x20238468861)) (.fork (leaf 0x15a27446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb4d622c2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae32463847)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x13a25446885)) (.fork (leaf 0x17e2c45788f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e2384688cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbfd7823a)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x12621441803) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11c888)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc36869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x9a11406805)) (.fork (leaf 0x16e2a453827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc6585308)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x16e2644b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x116a2b)) (.fork (leaf 0x19623c4688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x119882)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xe21b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x110a1f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe21a428849)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x4c018)) (.fork (leaf 0x1c629c528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1422644b819) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x19a32c4684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb65652c8)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f47d87d)) (.fork (leaf 0x1422744d895) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x13222443885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2bc5588f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2a452885) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225442815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e25c49817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237468861)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12e23c44887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a25449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11d80a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762ac5188b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x10a175) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1c230450899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1da394718a5)) (.fork (leaf 0x19e23c4380f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb8d6a2d2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1d2344648c5)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x15226448889) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1e2304588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x3205404805)) (.fork (leaf 0x15229c51827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2644b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1131a7) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b428831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023846f861)) (.fork (leaf 0x1962ac4788b) (leaf 0x108609264))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc49833) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3105209411821441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x105177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 73, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1822c450841)) (.fork (leaf 0xf21c434849) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644a819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c236464899)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c23045089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ce38c51863)) (.fork (leaf 0x11718d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb7567236)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2324638c5)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19226444885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1622b4548a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2b452885) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc257d23c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31827) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x1422644b895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13225c0c817)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da344668cb)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c236450861)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb45612c0)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b42682d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1141fb)) (.fork (leaf 0x17626c4981b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231444885)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf3)) (.fork (leaf 0x16a29451885) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1101f7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6989b)) (.fork (leaf 0x11621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x820fc1e83b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023f4788c1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10915d) (leaf 0x11c808)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4788ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b634c49853)) (.fork (leaf 0x10c17b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5a09406805)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13225c49817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc5d84306)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x12223c0880f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762d459833) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca32462885)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13a26c4988b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x115183) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc21742884d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1be33c6588f)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x54028)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422644a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x820f41081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1e43a855) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ca38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce31c43847)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1922a444887) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1c234464851)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2a452825) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744a885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11e88c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x16e25c43817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c236468861)) (.fork (leaf 0x13a24446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb3d60234)) (leaf 0x1141b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19e32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10f1fb)) (.fork (leaf 0x1b62744d81b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12e23c43883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf21d434865)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x6604c)) (.fork (leaf 0x15229451885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23a454869)) (.fork (leaf 0x16a25449885) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xbe57523a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1c230450891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1622844888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10215d) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2364688c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f46e87d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1922a448889) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1e2304588a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1b635c69853)) (.fork (leaf 0x102a03) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x107145) (leaf 0x11221404805)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13225c49887) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x3205c0a813)) (.fork (leaf 0x15229c52889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19a23445885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1da2c45682d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108177) (leaf 0x1298a2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x60040)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c648a9)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbd5732e4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xde1b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1111d9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1c628c31823)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da3346288d)) (.fork (leaf 0x105175) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19e23c4580f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b2344648c7)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444885) (leaf 0x131832))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622b454891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15422805) (leaf 0x2a04c02803)) (.fork (leaf 0x16a29442825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x13225c4a819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14226410819)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c23045089f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb55632c4)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463887)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17626c4581b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x18e29c47887) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466851)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x7f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2644a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xc057923a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xa213424845)) (.fork (leaf 0x1622b45588d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4708c1)) (.fork (leaf 0x1121a1) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xbad6e238)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc36851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1922a444809) (leaf 0x106605408))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x16e2d459893) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1ce2a453887) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc6d8630a)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe643813f98e604fe638813f97de04fe600813f982204fe610813f986e04fe628813f986204fe619813f984e04fe614813f983e04fe607813f97fe04fe5f6813f97ca04fe5f3813f827e0e0e3358ac4808301041c1c389184501060208383870a304a020c38100830104601438183a60e061c58bf283a7074c1c0c38d17b9074e07e81d3870e2f2a07ec03d01fb0e0c5d7403d974e00f61aa8ba88047008c01ecc6d18b1008e011803d871600f6020803d871200f61c2803d871a00f61c1803d98a600f662a803d987a00f661f803d83a600f65ee803d97e600f6601803d982600f6611803d986a00f661b803d984e00f6610803d982200f6600803d97de00f65ed803d807a03f65d780fd978a03f65dd80fd81fa2b0a01ecba7007b00f45d441d3870e074e1c181d39792074e5e581d3977a074e5d781d383a62ea2011c38100470e24011c38500470104011c38b00470e34011c38700470e0c011c37d004730e4011cc3b0047309c011cc230047304c011cc0300472fc4011cbf300472f94011cbdd00472f24011cbcb00472eec011cbb10047008c1c7cb9317310e2e1c6838b87162f7a1c6cbd3071b0d645ea438187120e061c08c248713305c1c4c00318310e061c28381870230521c2cc07070b0d7c604438180820e061c08c0480830e3c020c38b00832fd4020cbf700832f94020cbdf00832f4c020c04117a90e061c08385871e2fe21c0c38507030e045f1438587120e161c28bd087130e341c4c38917710e361c8838d871a2e921c8cf9107233e3c5c8438f87020e3e1c58be087030e141c0c381179d0e161c48385870a2eda1c4c38d07130e245d1438d9f1e0e367c68b8e87170e041c5c38717990e061c2838187022ed21c2c389070b0e145d043899f1a0e267c58b8c870f0e041c3c38317650e061c2838187022e7a1c2cf8b070b3e245c5438387020e0e1be8b9c87033e241c0cf8717110df67c3837d9f0a2e1a1bcc3791e990dee7a5837995b23d22005c00b1c4d0dde0058e2486e7002c7114371801638821b7c00b1c3d0db670e800b95a2386a004c00900172d54005436b80120dae5a9800a800f0024003cb51001500160028007969e001a1b4c00506d32d340034367800a0d9e5a5800686cb00241b2cb2f0015000e00280039626001a000c00100072c34001436380020d8e585800286c300041b0cb0900050d7e000835f960e000a1acc00106b32c0c001435580020d5657f800286a72b6c1a9cad315d50d1656c834595a22ba21a1cad306872b6c573433f95a20cfe56c8ae4867b279c005433b93ca002a19cc9e300150cde4ef800a863b2774005431b93b6002a18bc9c700150c264e2800a860f26ec0054301936a002a17ec9b300150be64d8800a85e726bc00542f180160bc64d6800885b7002c16dc9ab00110b4e00582d3934e0022165c941000d0b1649e8006858724ec00342c19272001a15fc935000d0af64998006857724c400342a7923a001a152c91b000d0a8e48b8006853f2454003429d9226001a14ac911000d0a3e4878006851324340034271920e001a135c8fd000d09a6003826991f6001212ec00704bb23e4002425b800e096e47b8004849b001c126c8f50009092e003824b91e60012124c007049323c400242458ec6000a121c75d00050906368800a847f1b3c005423d8d96002a11cc6c9001508de363800a84631b14005422b8d86002a114c693000508862e48006843b171400342198b7e001a10bc5bd000d08562dd80068427000c109c5b30001084600182118b5e0002107c589000508362c2800283db160c00141e58b02000a0edc55d0005074e2a98002838710f400441b9887600220dbc439001106c621b8008834b10d400441a3886600220d0c4170011067e2098008833b1044004419b881e00220ccc4090011065e2038008832b10140044193880600220bfc401001105de1ff800882e700240b9c3fd001505ae004816b87f6002a0b4c00902d30fe400541678012059e1fb800a82cb00240b2c3f50015058e1c7800482c30e34002415f871600120a7c3870009052e1c2800482930e0c0024145870200120a1c37d000904f61bd8004824b0de4002412386e6001208dc3710009045e1b7800482270db4002410786d60012082c005020b0da40034103800a040e1b3800681ff001407fc363000d03e600280f986c2001a07bc00501ef0d7c00340f5867e0002079c33b000103c619c800081ab0cdc00040bf842a000205ec211000102ee10780008173083400040b7834a002205ac1a1001102ce0cf80088163066c00440af83320022055c197001102a60ca8008814f064c00440a582d20002051c167000102860b28000813f057c000409d817e001204dc0bd0009026605d8004812f02e40024095816e0012049c0b5000902460588004810302bc002407981560002038c0a9000101be052800080db0004036c0a1000501ae000806b813e000a034c00100d3027400140678002019e04d800280cb0004032c0990005018e0008063812a000a030c00100c3024c001405f8002017e0488002809f01c4000404980de0002023c06d000101160358000808701a4000404180ce000201fc049000100f602380008077011400040398086000201bc041000100ae01f8000804f00f400040218072000200dc0370001) (ReplayFast.packedGroup 6 0xd3424c45898dce2b1a2c3c5e70f4516162ab849e897b2b2c25ec4bd0f99160e2f385838dc61eb22c0c28d0b03088c2c0c45103fd15f62ab84a080632b04018cafd006300c4560457b92be14622bccac50af325542bcc6ab0cfd0bd656b82f595aa0bd642182f48ad715ac76745698ad23c6a2bac56b1da115ce2b58ed28ae315a478e456d8ca61a0a2b5cecb0ad70da476645699e2e15a61b58f188acb154c2b2c3430acb1dfc3d64563877a158e1ca83ee851f2b2c147c7f9051f1dec147c653051f154c147c295051f0a3c3e545418a823b822b0c5411dc5157e2a08ee48abb3bc42aec3cb1de5156e79b855b88e23ce20bbc49902ef12740bbc1770aad09c656282718cfe09c6341827184e2156e10b83428ab3088c16b440d800e10320c7c18f0221155e232855788ba0d122aac7ff106d154e2ea85538bda0d0a129c2531595152e1b3854b894e0dd2188c4b706230da4188437f8a5e0dfe0d2837f88ca0d12188c3c106fd0c3e56a830f861e0c465a183108a8f1fe441b4545900e20da0d9c6fd036706cc565454386b2150e00a80728a833b742a0c0051dbd14fe36b87228a7b28b4564442988521032294c2a105b1148e567852383160b3a0d2c52f034b0694299451d92a614665008a808a2f25cc1a1450d929614364ad83428a171de4563450395ae140e4af85038b4a140e54185038672140e45c850390e622ea27ecac909f71dec3d544f982a213de0428ac089eb1dec3d544f3810213ce26884f3822e0fa20d0c1a10689139e2cf88b689c7015c271c571158113461f584d187d2134609e84d1828a0cfa260c42b0981133e1ab84cf8932133e1f484cf8a16133e54084559406115622a8ad6899b068c266c1b7093d132e1f784cb968e0faa264c49f09932d2424d44c7842a0d0a151cacb05471f34151c7c705471dfc151c2a3068513164b3834289830d5c24d44bd88e612be37d8352895b0b44256cb3b059d128e46a8ad6892f0ea424bc3a3092f2b1424bc5a515ad123e0d681fe810f1aac043cac3010f2b14043c087091f03240a8448d840e11e60e28479839a0d1223bc0cd0f4d11d60468ad688e72b2c239c6f108e71df43e643f9959e0fe61fc883088d70604235c18508c720c4567431386262b5222bcf831f250e3e1c78ea8889f0e3c7534449871e3a92223c38f1d450e0e1c18d5c887f0e0c6ad443d8706356221dc3831aad10e61c18d54886f0e0c6a94023804633b209cc13919b110d609c8cd6886704e466a44318272334a217c13919a10e061c08cb088430e04657441d870232b220dc381195510661c08ca88083010464f44178082327209fc13f1901105609f8c7e827704ec62444138276311a068c0d1185910460688c2a87130e2460e440f8712306a1c2c3851819102e1c28c0a81fb03f45fe408f811e2faa204c08f17d10e361c68bd8880f0e345eb403d807a2eb2202c03d17550df61be8b9a88070df45cc44019f0a2e121ffcadb14a90ff656c84ac85eb2b4417a43fb95820fee01683fb95da00ba1fcc17d15850fde41b8ace87eb1ee41284035806a2b021f2c77b07cb0f6c1f2c4b9159508d62728235838a08d611a827a87b71dec1edc787079f094456543cd95920f1e36e87a287731bcc1dcc70306a50ede16f830a8767290c54243a780422b821c8c463072311ac1a2438f9d3e0e3e0008ea08707353c1c1c3631aa1010609f8041990a0106020838283a703b40e9c0ef03a72b2c0e9c33f03a718640e9c367068504fe09d813f83a604fa020c1d300830104628413b81a204ee09d8c2e83a704ec0e9c1d31865034661380d19852033606680d1958a03462f580d1958603460688ac0819b0334561413f989a04fe6328c58827704ec09fc389183d04ee09d813f870a303a09dc0fd027704fc5ff40fd811e03f607e8bec811f2f94047cbe70117023c045cac501171684045c08b1581008e09c80238046336a09ccccd02730d946674023804604e6020813983a604e66648139996a04e662c8139827204ee634813b989e04ee628813b987a04ee618813b984e04ee07d8ac282730e0409cc023027303f409cc13f02730e1409cc1d302730e2409cccc90273316409ccccb027332c409cc38b0273327409ccc83027304ec09ccbed02732ffc09cc139071f303c1c7cc1f18650e2e65b838b996a0e2e645838b9656323209cc0fd027304fc09cc38502730e2409cccb7027332d409ccc830273321409ccc71027331cc09ccc650273313409cc13b02732fb409ccbff0273303c09ccc1f027330bc09ccc27027330a409cc1390717198c562413b98e604ee638813b996e04ee65a813b97ca04ee5f3813b82760e2e3328ac480470e04011c02319650e06652838186c2329a011c0230703074c1c0c041070332841c0cca30703322c1c0cc8d07030e041c5cc31071731441c5c3830717320c1c3cc71070f2c8c639438398b231a21c0cc8d0703322c1c0cc2707032c64614404183a601060208c3683a7074c1c0c3891841074e0e98381870a30420e9c13f03a70e04600402381fa008a09fc0fd027f074c5f740fd81fa04fe1c68bda81fb03f409fc03d027f0df409fcbc5027f2f1c09fcbbb027f2ef409fcbad027f2e6409fcb93027f2bdc5ca4023804604fe0e9813f870204fe020813f871204fe1c2813f991204fe62c813f98d2)) (q (ReplayFast.packedGroup 6 0x5063048141863a05060d68141958a05060c2814182a205065428141875605061f781418c0a05063178141828218861ab862195aa18861ae8621867a188231ac7cb159518be0d6862f958a18be0c2862f8c1218be0a8862f867618be18e862f950a18be1d5862f87de18be302862f8c5e18d60ac8b208c6715bc560462f835a18be562862f863a18be1ab862f95aa18be1ae862f867a181a302cac50c0b0c74302c3570c0b2b54302c35d0c0b0cf4302c6070c0b0cf4302c31d0c0b0d74302c34f0c0b0d5c302cad50c0b2b14302c33b0c0b2a14302c3ab0c0b1814317c1610c5f2a24317c53d0c5f16b4317cb110c5f18bc319c6310c672b04319c0d30c670cfc319c12509b118c656b8631908218c62d188bc8c5f0c74317c33b0c5f073c317c6250c5f2a24317c53d09a9189624386258922080a30dc7b115951826561860986ba18261a7860986ae182656a8609835a18265628609875218260c2860982a218261f786098c12186e19e861b863a186e1ae861b869e186e1ab861b95aa186e562861b8752186e148861b8c0a186e0b0861b839e186e303861b8c3618962d686258bc218962488625819a18960648625818618965638625958218965648625824a1896374862589521372304c33d0c130c74304cac50c130ea4304c2910c131814304cad70c13148c304c8bd0c132104304c8430c132b04304c50b0c1317dc304c13d0b85148e56285238116148e2d185238b5a148e0648ac0835b0cec0d6c31d035b0d3c0d6cad7035b18740d6c1ad050d142e1cf850b819e152a0d6c33d035b0c740d6c35d035b0d3c0d6c357035b2b540d6c62f035b2b040d6cac3035b0cec0d6cad7035b18740d6c523035b18c40d6c633035b022c0d6c5a5035b19c40d6c625035b073c0d6c50b035b17840d6c1ad0c132b24304c8370c13182431ac7ad0c6b0abc31ac22f0c6b09ec2724633867a18ce18e863386ba18ce1a7863395ae18ce4af83328c4b073c3124631832218c6111863185b20a62317cad70c5f167c317c8411179148e56785238446148a30dc2910c3518b60028342845f1e04117c22f159518ae7ab862b89763d62314c1a90c5306ac2ab46278dba1eb2312c4510c051816562860595ae18160aa860582ae1816045860595f21812311c7ad159118865628621850a188630381548c3f3de47bd41918322187e3568ace8c3b257c54245f58ef617d227cc7a909f31eac27cc0cd09f32d8427c461b88a2186e1ae861b86ae186e101861b8c0e2b520cdc49d0337066c24c461199de184637e8cf08c07180c1034607811a181a216c42d15b9183656b860d917618365ba88b88a930e5c2a4c3a1067d0c4e2a48ac0861b0c34189caf50625182e1c6808e860738a4181c84d1c550bee72182fb9c8a0bee17d830386062b82303cad70c0f022c303c0850c0b22f4302c841158117ae305833282a30c740a8c33b02a326840a8c99502a3054454245e18402178659b82088b8f022c2e3c08d0665089611285c78a162b3a0a8c5c702a30cf40a8c31d02a326540a8c99f02a317840a8c33302a30e8c0a8cb2d02a317ac0a8c6ab02a32b140a8c08d02a30544302c1550c0b049c30245c7851a171e14885c78b8e2b3a2f0c08b0bc3267c2f0c9950bc32cb42f0c31d0bc30cf42f0c5eb0bc31aac2f0cac30bc32b142f0c3a90bc30a442f0c6070bc316b42f0c5e10c1b2b04306c1270c1b1814305cad70c172d7c46046099592182641b86098fa61eb22f5cacf0bd70a342f546078116181e59686078752181e33c86078522181e2d6860781922b0a2f5c2230bd518165968605869e18165618605818618161f983c08bd72b3c2f5cb2d059d0cce45d8ad6855f0abc2f5432f95ae0cbe197833395fa0cca301cafb040518061de860187820cfa2c3c6e30b0d17fe04285ff835207fa0c1c837030720ec0c1c18305b117f62fc8ac28bf72b0c2fdc18b0bf3173c2fcc0eb021517de08e85f7824e0cfa2facacb0beb1fe43e645f384ee17ce04e827a8b9f2b0c2e7c5c30b9f16a42e7cb0f0b9d135e25c84d68be308bc3d642b991120ae64498ae285530aa415cc2b90be32b3c2f5c809159517a604681508bcb2b3c2f2c2a105a112c61c984b1877a0fc223dc13308f704dc19f42f785ee11ee23d84b08bc71ffc41a45e1958a17860a985e1962a0552128cacb04a308bc128432b86562b5a2efc3c7159106ee0dd83448bbb1a2456245db95ba176e07585db81b6176e19f85db894e13622ecc08b0bb302142ecc0890bb315e456b45d380ea2b822e8c0c50b9f033c19f45cd894e13522e5c9eb1511172635583ee865b0cb456b415b82b62b1204dcac10137024404dc09b0b9300d42e4c0571585171e3558ac48b8b2b2c2e2c24f045d170e56185c38216170e579810e849f093c56545c189b217065ab84d68b7f135c56e40939596024e04985bf8102093a2dec77b0b7b1e0413c45bb8eee2b1a2dbcad70b6f0ba419545b585be0caa2d9c2a10b6712e429945b1924e16c649083428b5f2b142d7c6850b5f2d7434145ad82a22b122d5c45303fd030e06580c381860cfa2d4c10915850c2e1858ad48b4f2b142d3c6850b4f2d9c34445a184fe166614c82d8895312a43d14597941e165e5098352895f1bc42574595966a0b422c8c0cd0f59163e560858f8b3e163e42085488b17) (q (ReplayFast.packedGroup 6 0xe1662d8385870a31022b5c385188900f601e860a88af3dfc22b4401970210022b4cb8308010de61bc868e86f70dec315437986f21a421bdc37b0c7115862b0869a8abf157c31e45618ac21a722afc55f0c7d15862b085708abf157c2b445619e1a1a7a2afcf0b0c8d15062a086a0887f10fc351443d887a19322a0c56b0abd10fe21f8560887b10f42a0456b8ad63b6a21fc43f1db110f621e8ed68ad719442b9443f887e15d221ec43d0ad5194675f86a4887f3af4353443d9d7619421b6ce0506d910ee359869488731ad435744378d6e1ac2217c6cb0d8d0a6e366829a88331b1420ccdcd0d9110466d286ce87070e0c34b440f887e1b02205c43d0d85102621d86d6880f10e436c44058cb2101669c8436871332e421740fd991e1062068c0fd01a10e161c2841081fb03f41c44385880a103a07ec0fd07091016205840597f610162048405977e101a200c405080310045cb475d8afe1ae606685a88d133df4344cf7f08ad13e627c8ac88307060c16b45658aca2b22291c5a50a45160636e85808bc727e434445878bc62b3a2c1c587159110a62c18ac8800f001c21444f589ea2b22043c6b9010d135626a8adc827304e4562437d86fa2b122e0c5c115b9030641b8ace806300c401a400380060302039c35900e511060048440834f0d940d3475b906a2b3a3acc839159d1d4e4198ace86630cc456b474f89aa2b72342c685158900ce0198ac0805f00bc560474d8f8e2b2a3a5c7cf15951d263e68aca8e8b1f2456547438f562b223a0c7a915911a063408ac48e7f22fc56b4739800a250a39bc8b915ad074e06e81d28e6b0dac4e4436190fe2b520b6c36102d91cce45e8ad68e63221456a435f800e26da087c10f158502b61af80ac85a30b4456742d785ae2b3a390c721158d137626e8adc89b7136c56e42cf859e2b3a16ac2d5159d1c7638e8ac68e471c8c563471b8e362b1a38fc71f158d1a0e3418ac48cff19fc56245518aa22b022a7c54f158105560aa8ac48217042c561411182222b0a086c10d15851cbe3d18ac882af055c562415982b22b121bac36706e9054e0a98ac4805b00b456045b986be16e2395c88315a91ca643e8ad48e4f220456a471990f62b52387cac50e1f255c385c6ab0d091c26101870983fe1c260e68709838a1c260c983448e072b3c381c6ab10691c061a784988def22dc56b410980aa0422379c9d30de7273c1a946ef81b61bbe075833e8ddb0d9c48446e995aa1ba61a686e980aa0eda332cadd0bbb12e426c4363958e0d8e2578720857f19fc15fc5dd057f09ac15fc2bf0cc9086e1b1821a8dcf0e8c370c34f07d11b7e39686df93e61d5a01ec03d1781196632c8d628db319646b246d78cb2359a369cdbb1b7d1b466dd8dc08d9f36ec6de46cd9bc6379a365cde31bd11b266f18de485370a6c6fb46c7853637e2362c29b1be919463288ec48c9b193477546478c8e3c4a31fc63f1e4518f631e8f2a8c7318e47a9462b8c563d6a31dc63b1ed51b0e32c8d688d8319646b546bf9b76370a35ecdbb1b891aee6dd8dc68d6f378c6f546b59bc637b2359cde31bdd1ac614d8dfa8d5f0a6c6fe46a78ca23b1a352c6511d911a8e3268eec8d431934777469f8c8e3c5234ec63f1e491a6e31e8f2c8d2f19646b64695853637fa349c63b1ed901060208cea8d2318e47aa468f8c563d72011c0231a0511d64fe84748d1b2b0c346c143021d12ee25d8adc8d17072c345c0770bc114fe02a853f80ba14fe29f8ac08d1327ec344c9f70d1311d40ff468791d21a1e471865c8cf31b8c33cc6dd0cf32b0433cc085091d19de3718ac089b3136456e45818dce1606371858189ee1602337cac30cdf15bc337c57f0cdf2b04337c0c90b5119b6563866d8e3a19b6115871a8cd7135456e46698eee1c6a333cac90ccf1eac333c2190f45197e4af865e8ccb08841a146618cfe198634186618586154a32fc9f7151919760c583e88cb71b8c32dc6dd0cb71b9c32dcac10cb70214100464994521e8a2a6c77d0f590f1e1e38ac8882f1dec3d64403812e0cfa1c6c649071b194c1a1438b8a9a2b021c0c95307032ac4542437d82960df60b181588273051409cc16102b104ae560812b805a04ae5778032820304ac19f408f98b23182011c023008304e4020cac300830df4020c13b00830344020c38900830e14020c0fd0083023c020c38d008300f4020cbc100832eec020c04102033314080ccb50203104c080c10118790df61be8381827e0e0662c8c6086fb01041beccc706fb10841beccc506fb0e2c64c403d807a0df61be838188020e065c1838197020e06201838197260e065788b9480830e04020c041082f105420bcc73082f31c420bc4170cb7322c32dcb23191919666af8659844a358214dc65905372b3c14dcdf305370a6c6f846599be619661578df08ca33b04328c3671d8519363268651958a1946774865187563b9a326cee90c9b258c77346479e1e191e0038f108c7f3c8431fc42d1e3d18f6793863d80123ca231dcf690c7713c47b346399e9e18e629e8f508c5718ac56e4637875218de1d58a848c5f155c29a46218ade1886371871a8283050456e46099c5218264218e2a8c0b390c302ce450c0b218c302c85715c50c7606f831d81ca2b820d6c6dd0e3506160628185819e18020a8c67102a319cc19941418676) (ReplayFast.packedGroup 6 0x1fb600481ba8c971bac560408388f6020e325808386d20d0a03dc07b0107020c57047eb9de21fae4ba8ef28fc703bc19f47e188860d123efc47b04f11f764af8707869e2b5a382c9f10e0b27fc1a9462d8c3218b6316833e852b1c1c382421d9482087651f821d895e08763a4821d8e9a087610e8295852a0d0a1e1cef107873bcc1e1c3bf07870f0c19f47058e0a0d4a3ecc8410ded1f264af8ad6865b2b3c196c18b0f91035637f8734809f0cb4027c32b009f013c06ac0d515c11f4618b83528f9f179c56047cd92a62b5a3e5c0c90f9719dc39747c9959e1f2611182ce88cf119c3e4c45f06891f1e32b87c78c960d0a3e2c05115c111de23b87c5819219da3e1c1c504f51efe4f587bf93ea12ba3dec63d1af11eee36987708c9f190c327c64f15c50b8671482e185c238aa3d9cd1f0f67073c68e47af85be1ebe044802c8f5b29243d6c9ef15111eae56487ab8efa1eae36a8742842b086410ac2150c691ea656287a98bee055a2c4c58915910c361868ad48947128c56a47a7855214ba3d2c5c505510b3616684628f4735bc3d1c22f1ae11e6e73b879b9cea1e6e3ca879b91162b8a2a8c1cb0aa113164b784c4837706cc0dd459786ca165a3ccc19f068916d656b85b5811216d23cbcc730f2f04a463847959cee1e5644b8e748b6b16d456b40a7814e06ea2a8c07704010e2e560838b871615465af85508f2712bc38e477f81161dfa3c8c41f0f2310941a247879de21e1e3c38ef28f1f3ce43c7c5971e6d1e36045878d811a1e36042878d86261e364208ad68f0f25f43c3451587de145628a84dc8f170b9420640a381460fba3c4c2e3067d1e1e4bc83428f0b057c19f47819cee1e064488e748edf395c3b7ce530edf1d9c3b7ce6d0edf39a43b7ce830edf39fc3b7c6c50edf1b0c3b7ceb30edf3ac43b7c76f0f031b443c0cf030d9506f60de83448eff1d440ff42bb86ae0fa2135c6f704d71ccc135c26b05770aec1a140c7818e1dfe069833e8d7f18041f746bd95ae1af64a986bd91be1bda34ac59b15c503f607e8e7c8d1f398473e46599cc239e220cce2f1c910dc67178e4e86db10641b8429b85360db2328c41906d918e66c68694882336342084407880e35d2202c4051ae913e627c8d228c57342c691460b9a1634a21c4cce319e90e166718cfa81a303441c4436f870a0e2207ec6bf01fb1af407ec0fd06df0dbc14dc29b0aeb1a3c2bac6590aeb1944203c4070aeb18e427cc41b0c5510c627c8ac48837182c20dc575083710c4068c13b083500f601e80d0882700f4209408f807a023a3bcc03d0efd1afe01e86be8d7b00f435e40fd807a03f21b7c03d06dd0a6e01e829a8d1f00f43474659807a1962328c03d0ca1101e01e84068c7300f431c462b807a18aa305c03d0c1515d601e8574886300f4218441b807a106a2b5c03d0ad504ee01e813a8e7b00f43bc43d5943628621ddca1b0e7904fe1ea83ba811f023c09f477f811e31ea3bcc08f0efd104e20987788ad715ac63b40d181a231da3bfc56b18f91de60688c7c8277034409d46938d263dd23b8c6931ee50de679f83788d9b3cfc36646d39e7a1b322b0c5611e691b2e3658f348a83150436946c98d921b4a3b7c5411df51da63648efa871f3a241c746c79d121b1a3b3ce870d8d1d9672d8e708ec7396473847619cb639ca005c00b1c811aee0058e3e8d471aec71f443b8d4610ea350c6a108751ac635186b08ebf1a8435846d99b0a3672326cd851b3d0e0e69983828ae734d41c144219a6a1932011c0231a35105620a8420827f04fc2b9456b8ad63172068c0d118b910065c984008daf2e542004569972615a2367cb950ad1157e2af8f32887f10fc36746d3887e3bf2368c43f1ded10f621e8ef48d9f10f477c40d181a2310a047c0d1011d15ae068856a8d273d8c349463b9ec218ea1bccf4706f11b367a2837886f73d0c1bd45619e121582365cf070ac1150675c85408d933adc2a0438f9d3a0e3a363ce9b071d113e74c844e8d8b3a5c22744499d2a1122361ce930891111e74884468d833a3c22346bf8d7e398a35ec6bd1c951afe35e8e4681fb03f471846bd81fa38b2005ce1900151aee70b800a86ef38541bb46b79c260dda1b9ce1106e51ad6707837286e338341b846b39c160dc21b7c6b306dd0db6703836e81fb03f41b646b381fa382221dcde108751ac66ef843a8873377421c46af9bb610e221bcdd9086d1a9e6eb8436885f375421746a59ba610ba14dc6a5053510666e7829a81fb03f420c46a581fa3742351cdb90d751a866db86ba8d3f36d435e469d9b661af234dcdb10d7d1a5e6d786be8d2b36b436846919b561b42347c68f0da510466d386d281fb03f4208468f9b5203f607e8d8a8cb3363c07ec0fd1ae5194607e8d768707352c1c1464d9a9a0e0a207cd49081d191e6a3840e88173514205463f9a86102a204cd41081118f669f8408880f18f420344059a76101a07ec0fd080918f669e80fd81fa348231ccd2501fb03f4684462b9a1a03f607e8cf28c1733dc07ec0fd19c115d607e8ce4886b330421a4433997e10ca218c57508610e2665d843081fb03f41c4457581fa32f2210cc9b084115ce64c8420883b325c20e4571992a107220dc57108350e16648841a81fb0e1407e457199260e161c28c7482770e1463c408f8276023a209c413011d)))) (q (q (ReplayFast.packedGroup 6 0x1f9e6e587e6835f06bc1a248f9885616fa478ceb311e31504478c6d111e121864308e4491ef013447bc00f006523d629583ea87db0fb447ac8db11e51ba637485a890c3218472143ed87260fb61de83ec91e70cfc176c39d07d10b8617682e185c22b02478cf030d9523be25d8634852b33c414ac29519dd23b628488ed8a7a2a1a475c28111c123a63c1874291cf2b2c473c74b11cf2dc43a242b98dea0ae637c82b9857212ba472cf4111cb156c369435f93a60d7e514835e90bb391442ec85d1c85238e56588e38ef61d2a105c1a90417071410548e185260b6246fc1f111bf07f424c48dd810a237656088dd8dc61e32462c8c502b5236e1e083ea91a714ac24d48d195ba234625b85be919f291c54148cd8c020faa465c2390e852326257871e918f17fc463c87b040523161d085f69187264c1f448c18ff2230656584b8917f257c540444b889622fe2128498917b16ac45ec203117b02a443d48bb88aa12620d0c0b1034122e656188b980aa044244dcac3113701542fe476f85521dbe150875a8e7b23a439ec8e307d1195e06686578b52195e38d865789c62b0a0d1c2090347068c0ff4575877a0fba02ec05d0cad10fe44d843f9daa1dba20dced5087d105620a841b80ba15d21c1c4150707017420d402380460e0a2b9c0230ae510860118420807b017401e441380ba104a2b5c05d0ad504ee02e813a886b017439e4385882a0e12068c05d01a1023e04784348ef301743bc40fd882a03f602e80fc8d933b5436445419daa15022b0c89b0ac10e2620a83888d97226c365455f9136157a3b4ced50ed11b4676a86d0887b3b5421e44f980ba13e620a84f88537017414dc4150535101e02e8407882a101a45bc41519cd22ce20a8ce88083010468048af892a22be244848e8347068c457c0b5068922b625788ad85262b2a1d5c3ab115b0ea454048a9959222a63bd842890f721ec24c44e389c62b1a453c42b0cd5220656a888190822202452c4e30e39228e56288a3871a1a12443c8d7110f236c24c41b7911e06de4438ae2834306dc0d048a186721cda44fc08b113f16940ff489d85ce22764218ad4837b07040de48959cee225644a8e74907b14bc41ec531107b067441ec4e106890fee01783fb87f620f60228ae08f17109c3c546ed907a1bb232cc6c10cb3111c1c3c8350cb10c86054834480470104011cd050045023e02e808f811e0c86646832199160c861c38320906b3a2c41ac8351d19226e798889b88aa3cba020c041082b337420ac58919bd01765de805d80ba105656a8415958e10562bf8bba80bb2ef402ecac300bb01745dd43218ef21052170c2e106430c8456a4347868e12822f1cac70bc7178c44dc7bf1137162438f404f81ca013e06f804f8dde013e08d804e91330e6456b48979c52225e1738e2a912706c41a2488d895e22363f683ce8ad31fe441d453b8ad214ee29d84008e7b316439e48138336204e409849c874b0e94370488b885622261ab8498910b1274442cb43093d21be215886e8d1b1a342df488393fe220e4f888838526206a440c56f0e310e6e1cd888187621bba43fc81715a91f8624d87e1893a1f8620f87e0902f2b1c40bc8170e4121f629a887d890616fa42fc85f0e69085e33f8217842e1a0a43dc19b10f7127443dc425102521e656288798b3a21e62f3867e8f3312643ccc49b0f3311343ccc4450f31076e0ed873490ef1dec25e4875896a16fa2acc559159d1f0e11687c290e71914638486f869a21be22984988b1710ac2c5486990d22b1a1c8cf3907230e4479b486b81b20cfa434c6dd10312196756886586ba3aaa374c4f30215165e56a859788561ba21c8c5970721215e51488188fe70e743f948559cca39ea429c1cd04f5077e0ef8d3690a33914428cb411c850bb671482ed85da38aa427cb4707dd2126567884985420b52423c29305a920c6564883190622b1a419cc73106704bc63846578ef2195e639865798e2195e32b88328cab31cc32ac65518e10f4e67c83d38d660f4e68783d38d4a0f4e69383d387a61a42422cd791b211ef667887bd8fda33ba1e9c7bd1b210f4677883d19de60f461e983d187a20cfa41cc7f11073255c1f440ed987a03b60768c3e90673164419c413106720cc61e483780a220de073810a906b39dc41acb451ce920ce62c8833958620ce20988338ef220ce61f883398e220ce09b81d2864338a4190c8491c550c6673b83199cea0c66190831986322b82418c3631063188c418c77d104d093e261824e904f2734413c9d106a520966788825877233ba33ec08b0cfb1fc433e481b895e2b2a40ccac710330d8c40cc4af102f2d9439148158d4a205675888158d66205636188159c66205674086139c9a39920e9c61303a519f633e85ac902706dc1a24811958e204639188118e3620464e884ae901f01dc407c12102b517a63f885e992a617a64ab85e98bd22b5a1d7cac3075f138c2d4439987320ebe1d7833e8f8b1b943e2c6d506a50c3e073830f80760c3e19f830f820e0c3a02dc05b0f891fbe46b87ee8cef2b1c33bc4e30cef015433bc6770e352026045867e863f39dc18fc31f1ce92006377810e8ff730f43fdc613187d0eee1dd8a5a8feb044c2fb40838cae020a3f9c393067d1f6656b87d991aa1f623f8c9630fe325843f8cac50fdf0e9456b47ed8772) (ReplayFast.packedGroup 6 0x1a7c1e9c43b07a71a8c1e9ce7707a72b3c1e9c86507a7115c1e9c55d07a72acc1e9cf5f07a7187c1e9c77107a723941e9c73107a7372c1e9c28507a71abc1e9cc8b07a71adc1e9ce3b07a71d941e9c83d07a72b2c1e9cda107a71a5c1e9c6a707a71ad41e9c05d07a738dc1e9c57107a710fc1e9c43307a738cc1e9c8b707a520f615689388e63194c398ca4b0e631ce4398c3cb0e6314c412c458f9592163e2c4858f8c52145e1f38ac689d707cc275c1e909d72b24275cad709d72b54275c3df09d70784275c58909d72b1c275c3e709d706a4275c34509d7110427644c5959e1316559858687cf2b041f3c5e707cf15bc2c743df88ca0f7e24f83df883e2b721afc53106bf2ce429b404786be011e36b80478d9e011e0088047808e2b821afc02306bf1b641afc08f06bf22cc1afc04106bf345c1afcd2f06bf191c1afcd8106bf36641afc6b106bf1a8c1afc77906bf15c41afc43306bf22dc1afccff06bf344c1afcd2b06bf18fc1afcd7d06bf36541afc69f06bf1abc1afc6b706bf38ec1afc76506bf15ac1afc36f06bf0e141afcd0f06bf349c1afc63d06bf35e41afcd9106bf1a6c1afc6a706bf1ad41afce3706bf10fc1afce3306bf1acc1afc6a506bf1a441afc63906bf368c1afcda106bf10141afc61106bf03b427c405780ae0d7e55e835f959e09fa160c4af05471dec1534057958e015e02b82a3853e09fa02bc05705472b5c151c2a305830d0c160cadd05830b041afc95506bf2b241afc1e906bf07cc1afc27f06bf0a141afc96706bf2b041afc70306bf06ac1afc1a906bf18a41afc2a906bf12741afc49f06bf0f7c1afc41f06bf14c4161c4ed06890b0656e82c192aa0b0652082c191da0b0613f82c1959e0b0638182c1900e0b062ee8aca85472b5c151c955054707a4151c1f30547096c151c2a305832b54160c88b15b90a8e46a82a38b62268a02bcad700af015c151cad505472b1c151c2a305832554160c1e9058307cc160c2c105872b04161c62911090b0656482c192ce0a12151cab9054709fc14fc975159d015e28b8057898a015e56b805792aa015e564805783d2015e0f9805780ae0a7e146829f85220a7e4bb829f959e0a7e4b3829f95820a7e0d5829f83520a7e314829f893e0a7e41e829f85520a7e55e875a80af2b5c02bcac900af162402bc057053f2b0414fc5e7053f163c14fc56f158d015e4ac805795ae015e564805783d2015e0f980578b12015e0d580578352015e31480579316015a121c9fd048720fc1af41479ca2051e72681479cd2051e73281479d0a24ca02bcac700af245402bc8d500af145c02bc4c500af221402bc49d00af127c02bc14700af0d0c02bc5b100af0da402bc29f00af0a7402bcac300af0f9c02bcadd00af1cc402bc72900af015c121c41f048720fc121c3450487090c151c537054713ac2e742438012090e25c82439596090e2e78243895e090e27582438546090e1548530828f2b1c0a3c955028f00140a3c2c3028f0b040a3c965028f25a40a3ca85028f2a1c0a3c9ef028f27f40a3cadd028f107c0a3c345028f25ac0a3c4bb028f12e40a3c4b7028f2b2c0a3c819028f12bc0a3c71f028f159c0a3c577028f15fc0a3c5cf028f051c121c5a704871a0c121c79f0487164c121c4bd0487090c571496b8a6e13b228bc96b0a2d2456262891593ee245655c8915922a25ce2788973858225ce1a1897392e625e62988979855225e614c870292ef0a344bbcacf12ef2afc4bbcac712eb1ddc23149678bce25862cf867e92b32b5c4acc95912b710b44adcac912b707a44adc1f312b716244adc49f12b718a44adcac712b72b044adcb6512b7179c2c7495993aa2b1a304c2e10c13182456b47cd91761f324a8c07b04091f3624c87cd8a7a1f3628287cd88a61f363e68a80929f2b3c4a7c7f90eb5250e21e8f04928313c4543493f855214ca49ec8070eb5147628e8ad69277022410244c7854e131e263874a8c972b24325c0cd0c970324325c64b0e5d24e625c8534926f1e943a0491d923a2b1249ace5d126b214420c49339d0224ce2278933924e047a115c353045708ac499c2310e950ade1e482b7856e14ca498c3c515c124be46d892f8a920fa2496c46f15c124ae1e4816c86c30d84495cb750e51047e472811f90ca047e75888f08203047c0804929889e24a647889299d62249e36189278892249e41a8e7a924b12bc3a649238972137a48fc35707d524760ac891d964216b248dcb330ead1fbe11c835289cf2b5c273c84109cd1cf63f7873c812b025419f491986ae0fa247cc8f915b9229e4538adc922f3414687422b860208ae1158352854f1d24153c2a70e9524564ab8a84921f2b14487c6ab121d0ec656283b18b5a0ec60ad83b1876217da489cac31227138c0854911869a244621584a0921f255c33f45418ece150674185418d8a150675985419cfe150636185419d6215062a0890f9cf6243e360890f9d5e243e20d890f8ac22436782890d8aba10f2366cf410d9b1b34486c771121b1a24486cf71121b156c486c63b121b3cec1bd490b98e6242e638847a92130d14484c41f121312d426d490798e6241e09b8c70920b3c04481c55f1e75240661e890181ba30fa47fc433116d21d620f887490ab38cc42aceaf10ab393442ac8550d8123f66e5826091f7052c47dc1450b65)) (q (ReplayFast.packedGroup 6 0x8e1a280238012008e01183df89720f7e26283df8e5e0f7e3a183df8eba0f7e11783df855a0f7e446871e80473804011c60900473624011cac900471e8c011cd1d00470644011ccb50047023c011c8b300470104011cd050047345c011cd2f0047191c011cd8100473664011c02307bf1b641efcad707bf2b1c1efc24307bf00241efc82507bf33f41efcd1307bf34ac1efc63f07bf35f41efcd9507bf1a7c1efc43b07bf1a8c1efc3e707bf21941efcacf07bf1aac1efceff07bf1e1c1efc95f07bf3dbc1efce8b07bf2b2c1efcda107bf201c1efc3df08670174219c69708670d0c219c43908672904219c78108671adc219ce3b08671d94219c767086713ac219c3d3086711cc219cdcb08670d4c219c28508671a9c219c8610867322c219c6b508673954219c571086738dc219ce6d086710cc2bfce510aff3a0c2bfc8b70aff39a42bfc6c50aff33e42bfce7f0aff3acc2bfcd0f0aff1b0c2bfcd270aff3ac42bfc63d0aff1b442bfc8f10aff35e42bfcf030aff1b342bfcd910aff157c2bfc6910aff3c042bfc6a50aff10f42bfc6b310a913ae00484eb959213ae51884eb953e13ae1a984eb8efa13ae31184eb8cc613ae39c84eb89da13ae448844087bf2b2c1efca3307bd131625c851687bf0da41efc00907bf2b1c1efcac307bf2b2c1efc80707bf12bc1efc71f07bf1d341efc57f07bf18641efc4ed07bf04441efc44107bf033c1efc18507bf03141efc3ef07bf052419f41b98ef206e62b881b9886606e645b81b9959606e66d181b981da06e634b81b9807a06e635381b986de06e635a81b9870a06e648b81b99c6e06e669381b99ca206e631e81b99cd206e66bc81b99d0a06e66c881b98d8a06e634881b9902a23c20c9c9f703272abc542405780ae064e0c981b9868606e613f81b99dfe06e627581b983720a1a151cacb05471fe415142898e4e0a26144871887a721dc56541b9959e06e60fa81b99a6e06e60f081b99a3a06e66c481b9959206e60f481b983e606e62c481b99d1606e656b81b99ede06e64af81b987a606e656a81b99cba06e64ad81b987be06e656381b987ce06e612181b9835606e60d481b98c5206e61a281b9893a06e656e81b9801206e656181b9837213166e584c5850a131627684c599161316262858f8972163e41e858f8a2e163e559858f950e163e54e875a898b3804262c609098b1e8c262ccb7098b023c262c8b3098b0104262cd05098b345c262cd2f098b191c262cd81098b3664262c023098b1b64262cac7098b2094262ccfd098b344c262cd2b098b18fc262cd7d098b3654262c69f098b10ec262c6a3098b1abc262c6b7098b38ec262c765098b2b3c262cacb098b3684262c697098b1a9c262c6b5098b0174262ce37098b15c4262ce57098b10cc262ce6d098b22dc262c6c7098b33e4262cd0f098b349c262c63d098b35e4262cd91098b1a44262c6a5098b1acc262ce33098b394c262ce69098b3a14262c4c50b1f2acc49e44c5958e131656584c5895e131622b84c58aba131630f84c58582131615484c5854e13163be84c59ebe13161a984c58ee2131643084c58c2624ca160c53105830ef439841b9801206e656b81b9959206e656a81b9958e06e612181b99c0206e656781b9898a06e60dc82c195960b063fc82c08373115c0dcc61f037319540dcc77903732b540dcc609037336240dccac903731e8c0dccd37037332dc0dcc08f037322cc0dcc041037334140dccd17037334bc0dcc647037336040dccd990373008c0dcc6d903732b5c0dccac70373090c0dcc009037320940dcccfd0373344c0dccd2b037318fc0dccd7d037336540dcc69f037310ec0dcc6a3037321940dcce5d037315740dcce8b037312e40dcc0ed0373145c0dcc74303731cbc0dcc78303730d4c0dccc59037321840dcc03d037310740dcc433037322dc0dcccf90373343c0dccd27037318f40dcc58f037313f40dcc763037335e40dcc75d0373368c0dccd9103730f740dcc69703731a440dcc537037310e40dcc437037306e4476c8fd11db1adc476c6b511db39d4476c6a511db38ec476ce3711db3d7c476c6b311db1dc4476ce3311db10fc472458f95aa163e56b858f958e163e121858f8e3e163e3f6858f87ca096228bc53d09b113ae56784eb957613ae14f8ac68327064c275c27f09d72b3c275cabb09d70a7c563419387a6064e0c9827e87a707a41e9c1f307a7222c56e41939592064e0f4819383e6064e2c4819395ae064e56a819383260f4e24e83d38c52145a0c9cad703272b540c9c95b032739740c9cacf0327252c0c9c00503273bfc0c9ccb7032707d40c9cd37032707840c9cd1d032736240c9cac9032707a40c9c1f3032716240c9ce8b03270a1c0c9cf6f03270f7c0c9c58f0327127c0c9cadd0327064c1e9c4eb07a72b1c1e9c89107a7090c1e9c3e707a706a41e9c34507a700241e9c1b907a70f4c476c75b11db0aa4476c73111db2904476c80711db23b448acacb122b12e426c4731958e1cc629887318a6a1cc6092873187ba1cc625c873195961cc625787318e3e1cc62bf85ce87a738041e9c60907a71e8c1e9c08f07a722cc1e9c04107a734141e9cd1707a734bc1e9c64707a736041e9cd9907a7008c1e9c6d907a72b1c1e9c82507a733f41e9cd1307a734ac1e9c63f07a735f41e9cd9507a7) (q (ReplayFast.packedGroup 6 0x2b3a48bcabd15012456562891592aa1f8247bc01906891bb628686ec91a70b2446944e182e61386270862e91db2b2c476c3cf11db06ec39048b7806a22de57a802e916705f4459c18b08c5224628f84a091070d5c441c3a907d102560b08095827a0252166c17d059b0894166487786960fa2432c83b10cb1d6c432c22505b115ce1e083ee87f305e41fc42c7858e15ce112857385520fda164c2c705930894164c759055106e60be81b985921d620dac17d036b0b243ad41af811606be04681af811206be56281af8f9e243a020c1b5035d002e6d1800b811e002e67e800b8082002e689800b9a62002e323800b9b02002e6cc800b8d3a002e357800b8ae6002e36c800b8ebe002e35b800b801606e671d81b98ef206e62b881b991fe06e667c81b99a1e06e669681b98c7e06e66be81b99b2a06e634b81b98d4e06e635a81b99c6e06e672b81b98ec206e601e81b986de06e61c481b98c1606e631e81b99af206e66c881b98d2206e635281b98d6606e671981b99ca606e673781b98d8e06e242acabd10ab254c542436186c22b52426c46d125905c608c817182e224aa40ac17b102b0fa440ac8db0a911f862d2867e8d2b164c34a45ab844616aa3c2c53d0e5d04960928784829b022c0a6c963029b053433f478388f208223bfc27d0eff070c13c47319cbe1cc64288e5c848f170c123c24709b11b3611d85c28d5b0ae456546578856195e563865787ce2b5230dc84d158105f60be8ac28bbb0cf430645db9596176e30c863488b7116c56b458f8b52157e271871a86f3157c1bc4041808234622bfc0411a2d023e04788b2861f30f4187cc3f061f03b4187c1d3159506364b6818d92e22b8a0bec17d031b2b140c6c6ad031b0634567430181b20c3a115c301045513ae22587e08147220c563409f813e028a15fc2bf1589110620b8ac88867259c562442391ee2b02121c6e504850f7e2c4877e871708bc13d431395820c4e2cf8312858327dc540402380460b0656482c18bda0b062c482c194561cba011c5890047008c160c25d058309a4160c66705831594160cacb058314f402341f59cca07d673381f5926a397a011c023050d07ce1ca81f3873e1bba0f0c4bb03c310b426e41938c5212720c8cac303232b740c8c4b90323176c2e140578ffe24fa023c5dd15b9008e0c980238046011e7b7804780ae011e0c8804783ea011e69b80479592011e0f4804783e6011e0f080478b12011e56b804795ba011e7af804788ae011e30f80478ee2011e563804787ce011e0d580478352011e1ef80479116011e4ad804791ca011e2ab804790ca011e72e8047893a011e24f80478692011e1ad8047883e011e1a280478582011e1c580479052011e02384238972108e32b84238a2e1cba160cad705831624160cac90583064c160c02305832b74160cac705830f9c160c1ab058306a4160c05705830f7c160c1e9058307cc160c5570583127c160c41f05830d14160c49d05830d6c160c3490583222c160ce5d05832194160cf5f05833dbc160c4570583187c160c77105832394160c95b05830b04211cacf04fd0b0656b82c18b120b064af82c183ea0b0669b82c183c20b060f982c1808e0b0626282c1950e0b06278883c808f1aac023ceff008f3164023cac3008f2b1c023cac9008f1a64023c6a9008f0024023cad7008f090c023c3e7008f0644023ccb5008f1e8c023cd89008f3a2c023cacb008f2064023c4af008f1dac023c82b008f1c7c023ce01008f15bc023c567008f1e6c023c04705830024160c4ed0583096416040478012011e6828047958e011e30480478aba011e68e80479b96011e142804789da011e64580478882011e16080478562011e159804784ae011e638804687bf16241efcac907bf2b1c1efc95f07bf27dc1efc8d707bf27541efc3df08472a14211ca810847108c219c7770867289c219c4c508670cdc219c8571595108e567827e87bf2aec1c5419383d2064e0f9819395aa064e56e81939116064e0c983df95760e2e567827e83272b5c0c9c1f3032707a40c9cad503272b740c9c88b032727dc0c9c95f03272b240c9c58903272a040c9ca2903272b1c0c9c19307172b041c5c1ab071706a41c5c38b07bf10b41efc42307bf0d141efc00907bf09fc1efcacf07bf1ddc1efc36307bf1314565438b95ae0e2e4af838b93ee0e2e540838b8a7a1d3a0c9cac90327179c0c9c53d03272b740c9c58903271d3c0c9c42d032709fc0c9cacf03271ddc0c9c623032703040c9c7210327131430d402384fe008e56b802392be008e02b80238322008e56780238d56008e55980238046064e4fb819383260e2e51f838b87160f7e46b83df958e0f7e4ea83df8eee0f7e51383df952e03021c5c58907170f7c1c5cac907172b041c5c5e70717188c1c5cac707172b0c1c5cac10717179c1c5cad507172b3c1c5c77707170d5c1c5c38b086710cc085438b89c60e2e33b838b871613ae1208826886713cc2d443df95aa0f7e56183df80aa0f7e1ab83df8b860f7e27985a8804707a4011c1f30047008c1efcad507bf222c56e402380ae008e56b80238322008e0fa80239a6e008e564802383d2008e0f9802383c2008e2c4802395ba008e7af80239116008e72e802392b6008e563802387ce008e12180238356008e0d480238c52008e24f8023883e) (ReplayFast.packedGroup 6 0x1b4c422ce53108b10fc422c985108927861c787a293bf181430948458f020d0a2ffc0850bff21142ff49dd8d8226a2184c63506130c2447149839306187a4edc4530e01276635a899e93172b544c5ce5d131718144c5498595aa261672e898590ba2612080cc7302030404638498b9cd2262a498c3c91261275e242853093a7254c48b47e98fd21d0a4e8c34f0895273631e89ac93671ad44d9c6b31367267c4d949cb807a0dba474c6d511d1272655989c9948624e24e3c46f0435271625a84dc938718bc4e1c4b5068917fe2ff858493831a944dfc6b3135526f630189bd8bfe26f60e1879093772cf429b49b986ba1bda4bfc97f13731134422497f936e25fe0b5897e82a7054c0ad49b788f226de4da89b7835217820a9cb2902a526d623c89b5868a26d62228202936726ac21f41198232056a4d8c60b136318f44d8c9ad136336444d8c691136310dc4d8c6b51363267c4d8c43f136326ac4d8c6b3135f10bc4d7c411135f1ecc4b1c62b080923fe25784c6916f22dc56048c788aa231e50088c7893e231e31488c7810a07fa422c1ab03fd1e0e042878388561e0e463878389361e0e22687838c521e0e23287828f13292c3c4c94915051c963eb874286f312bc392430386f20c0e2ad890285c30b84422400b92c6002e181800b8f12002e170800a83eb0b840fa47698f1223fa2a0c9630a81105618184158f1210521c1c789070503463c480d086df1e241b746bb85c21aea07ec2e101fb0c0c07ec78901f9106617084188d93258c364437185c20dc236cc9630ed113e63c484f885370c0c14dc78905351a8e17086a2880f1e24203c303080d101618184048843108436cc3030db11936181864d884219324d6c3031af126ae1708e329353258c757457f8afe34ba047c08f19fd269e2bf8d30934b0c0c6be49a1860636024cfc2e11c6d26761708e3a932f258c758499592c63aca4c9c08f19f9264629e87428033006401a496990ba184a496c11d12d1231646285ac91e311e413b41ad835a2b1a055c0a9015702ac13d443f92c610fe72b843f9ca610fe737843f9d0610fe362843f871e10fe478843f887e24b6758892d8e6224b2334c669158d263e0768ac2931b30f44c6cb1d187d14ee210853b811e14ee2bf853b85c214ee3c4853b860614ee697853b8c8e14ee6c0853b9b3214ee3bc853b8ae214ee47f853b99fe14ee689853b9a5614ee31f853b9afa14ee6ca853b8d3e14ee357853b8d6e14ee71d853b99f214ee687853b9a4e14ee31e853b9af214ee6c8853b8d3614ee353853b8d6a14ee71b853b92e214ee36c853b8d6214ee35d853b8eca14ee560853b807a14ee1b7853b871214ee315853b880a14ee31c853b8d4a14ee359853b9c6614ee729853b9cd214ee742853b871e14ee3d1853b9cca14ee726853b86e214ee302853b8ca214ee29d8414931739344c5ce650f47258c3d149898d56262655f883a91870d74461c7f11185196634786589253023c494c78912530c0c494c2e11253258c494ccfd1253344c494cd2b125318fc494cd7d12533654494c6971253104c494c571125323fc494ccf91253343c494cd27125318f4494cd7912533644494c691125310dc494c6b5125338dc494cdcb12531e5c494c6a5125300f4494c6b312530dbc494ce3312530e24494ce53125318ac494ce6912531014494ce8512531044494c38f12531944494c371125339943d1ce81125110862bf84218f6610822bfc08f0aff34142bf46098c22341a181c7a315910b8630482e195aa0b86170830386062b5a210cd2f08410d4655d83518eee11aa1a0c34106a30d44570493b8b1224ee49d898981122626598848e811f023c3c4ccb70f1305f465a409b80b2026e04d87898f1200b244bcac9112f1b7427a484592c6211656488458f4621166c488459a4e211620588459afa21166ca88458d2e211635388458d6a211671b8845887e211671988458d66211635288458c562116348884588122112181c303112f225c56047af8f5e2b024c3c35d0e31261673489859c9a261674289859cca26161c78932930723943b8470792be1c1e3838838930310ac4c0c4c113030d5c4c0c4dd1303147c1f5497f896a18ba4bdca49150925e604488bc8a9b2b242a6c6d50a9922f622988bd869e22f21f3cac107cf1b8c1f348e78efa239a00ec6d7003b0074367485192c621464b888519d06214636288518d8e214672988518ab621467a088518da6214608f8851887e214636188519cba214673f885190a225e67268e6a9193232456348cf9292233a4bbc4b709b9232637988c892eb102c4b9c7b31a4d25c672b89719cda25c673789719cba25c64288e5092db365434b496b89761372482c6d1120b10f4482cf03120902465628091810a02424b4c12712d318044b4c33f0d7f12dc29945e38bc62b1a048c5ad01230554048c0910d7f034c35f45e38f7e178e2f18969844a1c724b3c1c304092596420826a8fc32b143f0c95f0fc1258e756896386ba3aaa4adc72112b708e43114959859e256616c89598eda2566154883a929712ec2df44a38856128e22984a2927b1ddc41d431b95020c6e18d8a8692732a1c49ccb77151124d62718ac2925b3934496c6c3125b39ac73f492b885a1d3a0ebc49f03af12640ebc0f303af067c0ebcae103af075c1a24847908e))))) (q (q (q (ReplayFast.packedGroup 6 0x2460428091959e02463fc8091819a0246132809184de0246048826392fe098e33a8263844a1d6210acacf042b0a1410acac7042b033410aca23042b02e410acac3042b2b7410ac17b042b0e9410ac21504c72b5c131c24304c71fe4131c77b04c70334131c87504c716a4131c10f04c719bc131c48704c7098c281cac10a07175c281c5ef0a072104281c5030aa310b42a8c42b0aa310942a8c71b0aa31c7c2a8c4790aa31dd42a8c4af0aa327bc2a8ca490aa315442d1c4bb0b47145c2d1c7890b472a0c2d1c3430b47230c144455182f615461d2855195ae1546257855193de154631a85518bb6154606e85518c2a15461a18551925e154615c855192921542281c74f0a0716fc281c53d0a0712ec281c63107a5098e010826395ba098e43a82638a06098e46882638e9e098e51085a2842b1fe410ac77b042b2b5c10ac243042b033410aca01042b1db410ac869042b292410ac72d042b1b7c10ac21504c71fdc131c08b04c72c940a94091810a0246048826382a6098e1d0826384c61776136892c8aa30d742a8c5c70c49140e20f8503884a140e0428503946a140e4db85038aa21e4210acad7042b169410ac67b023f17743ab40b9958e02e656e80b9958602e60bd80b9850a02e606680b990ea02e62d480b9821e02e601080b9823e02e62c480b98dc602e636e80b9958202e604280b980a602e651a80b98bc202e60e680b988f202e63c880b991a202e63a780b9944202e208fcac3023f0a1408fcacf023f2acc08fcac7023f033408fcf5f023f3dbc08fcadd023f115c08fc61f023f1dc408fca23023f05ec08fc10f023f19bc08fc487023f368408fc797023f1de408fcdcb023f0e9408fcad7023f090c08fcd05023f184408fc993023f344c08fc9a7023f3a2c08fc55d023f3bfc08fce01023f1ecc08fcd2b023f103c08fc9a1023f193408fc75f023f1a8c08fc503023f34dc08fc63f023f269408fcd9b023f1a7408fc6af023f1adc08fc99d023f28b408fc42d023f10ac08fc71f023f1c6c08fce5d023f12bc08fc81f023f1d9408fc009023f27bc08fc895023f1e4408fc767023f28d408fcac1023f195c08fc5ef023f323408fc571023f1da408fccf9023f343c08fcd27023f18f408fc9ad023f365c08fc697023f1a9c08fc6b5023f267c08fc971023f3a0c08fc6c5023f047c10ac6c3042b39fc10ace69042b394410ac85d042b0854467c5d7119f0d0c467c53d119d08566d082159b96085626c82158976085610a8a39908a28e64d58a398d6628e63528a398d2228e66c48d90946b02144f84a2d9c0228b66e58a2d958628b61428a2d959e28b65598a2d958e28b60668a2d9ebe28b67b78a2d95ba28b622b8a2d8c3e28b63b88a2d944628b60bd8a2d821e28b63378a2d890e28b66d08a2d9a0a28b63088a2d932628b66898a2d934e28b61d28a2d95ae28b63d98a2d9a5628b62078a2d934228b62818a2d9a6e28b631f8a2d934a28b66cd8a2d8d3a28b63578a2d8d6e28b64ce8a2d8c9a28b63af8a2d8d4628b62d48a2d804228b643a8a2d8f2e28b63bc8a2d848628b64688a2d8e9e28b62df8a2d944228b629e8a2d897628b62d18a2d87ce28b66468a2d8ae228b63b48a2d99f228b66878a2d9a4e28b631e8a2d935a28b66cb8a2d8d2e28b63538a2d8d6a28b64cf8a2d9cae28b63b08a2d945a28d640f8a35902e28d63d88742945b3684516cac3145b05ec516c66f145b372c516c3a5145b3a2c516cad7145b1574516ceff145b11cc516c8c9145b2254516c851145b26ac516c6b3145b1a94516c691145b36246c845a3810a168e02985a393e2168e05c85a3868a168e4db85518012154611288188173021405cc195017306ac05cc9e5017317fc05cc5510173080405cc0b915c1140e56b850382f6140e33785038486140e50085038eda140e4348503835a140e216850391a2140e3a785038a7a140e2d185038a0628b604288c4890f2b74243c17b090f1314243c4b9090f036c243c5bf090f24bc243c42d090f121c516c491145b19e4516c71f145b1ee43a14a239586288e56e8a2382f6288e1d28a2395ae288e5658a23898a288e25c8a238b52288e0878a2391f2288e2df8a238b82288e2718a2381b6288e56a8a23885a288e4978a238486288e2438a238922288e33c8a238e3e288e3a18a238fda288e12882ac8c63176c318c9ef0c631e241a145a395ae168e56085a39082168e50085a38b4618c63b686318a9e18c63ab8631847e18c61bc8631867618c619e8631950618c6461863086f31bcc1bc4a2182f628861e48a2181ae28862a483ee943b28743284a1f871228764b184109437195401e4a19885a06b250ac6c3132d284e1b78388939f2b1c4e7c9cf142719bc38d4a1190022b0a2a5c2e90a95172e52485ca8d7f139435f4a0f8a3e1372506c85715a9282e5208a868aab15545674a099a3e28260e48d1c8aab2acc2aa4a07916e2b52502c69113811a267b88688940709dc501c0b504f127fe112846293f700243c849f1835227c60e285e093db1acc4f6c9ab13db394c4f149e9935a27a620489e98f6618aa4f3c9bf1089220e0bd888293cb11b44f2c3490941004656080118d9e004636b80118022279600b8ae093c70dc44f1ce6b13c707d44f0ce8513c1007600e8ac0908b2b54422c971108b3d04422c55b108b) (ReplayFast.packedGroup 6 0x1dfe3bf8ac6925325dc56e4793885a1d3a0bcc17905b11dfe413879286432b2c190c321079d09d659e82748c7f155c31fc9bb06fd111e22484478c7e111e781844788360e1e4ee8387870e111a365cad70d973a2c365c79b0d950c862618321897e0c862fb83218efe0c86190827c91bf291c1a147f588aa1fd622987f590aa2b5a0a9cac302a705ec0a9cad502a704640a9c1530feb16b43fac05b0feb2b843fac1270feb0c04088446982b611a63fa891c88cf119c234cae108d311a446f476988f2178236cc53d0db310b426d46cb942a1b2e73d86cb8da21b2e4ee86c992861b2a2b0c6c90ac11b2e36c85608c7f1b243654447888e26a2207c9a7081d15fe2bf863e8c8f269c31f408f811e34521c4c08f1a250e164c98d1286df0dbc1c240d181a20e221b6c36d1355113e2278994889311244cb437786ee26721b9c373133d103e20789a08c7f191c4d0440b88162692266c63f1349107620e876883af13340eb416382c62b12432c98115b9026e04d8ac085ab219416a492781c22882376c2490dd90c06010830091df23bc567411982322b12474c8e915910ed63f883b482df11340b7415982b22b120a9c153158905c61598170920b14f449541b5855e06d243ac87515b90ff629e83fc9003200456142c192be0b02477c7f907ed1b0e6c886c39a1e1b0a46fc4610689234e73688d392e2397a204c4091359233e360885386f618ea41ac33b095d20561b586568c2b1e3c30ac3530c2b185436946c58d8a265235bc6b713391fee72987fb9c9a1fee72a87fb9cde1fee73486b39cca278232cc9270cb31964359478b86ba0c2a3c3ca130c5515ae2b58c58849f03ac12746c785560c721c7c6c7071f0e3c3c3c8351d0513263c384c88f07022c195472d8ff61cb61a186df987a1b7e30c8c3e8a8b151456746c39a4e2732360c3710d8307d4360ce6b0d833a0435ace7b0d6b249c35ac6c10d67265c359c9a9120919ee2a28ace8c7b1d944d841f788aa07de0fb863d8c6e16b2274c4e90d49185644a843e8ae315fc2b8c6470ae326842b8cd990ae310842b8c69d0ae310ec2b8c6a30ae3264c2b8c7790ae315c430ac7690c2b33e430acd150c2b34ac30ac63f0c2b269430acd950c2b1a5c30ac6a70c2b1ad430ac99f0c2b395c30ac7610c2b343c30acd270c2b18f430ac9ad0c2b364430ac6910c2b1a9430ac6b30c2b26ac30ace530c2b10fc30ace6f0c2b278c30ac6510c2b104430ac4050c2b18ac30ac3890c2b0dbc30ac03d0c2b30f430acc3f0c2b185433dc6170f35195e4f7865793fa0d4a318cacf0c631db41fb462d8eda0fe22f7c2850bdf04842f7c1cb04f905660ab8159960a05620b7c1ab0f1504660b781188b473a2c2d1c1490b4514fe1b78a1e86fb025413b426f8daa09be3a1826f8b5209be11c853e82c709bc54041398272058e1be853282c305140b0c53302c3058c0b0c14b02ad05160a2816182c2055a2eecad70bbb3a342eec319087d176e2b887688b9b115454045a39cea10fa2bec9d315ad15464e583888a071a94281cd0f09d31a44270cd2709c327346c844c98f4613264b48342817330f405ccc3f017303bc05c448789d2214a172c17d05cb05e43ad426f8fe209be4a9826f923a09be0468ad684cb2b3c132c8070eb5085656e82158b9a17da0b3cad702cf175c4b241018992040624f810195ae040622a89d2817330f405ccc3f01731fec05cc9010c5902465678091957a024204cc16709c10246066809195860246142809181220266563809982f602661d480998ae60266272809995ba0266441809995aa02661d4809982f602661d2809995ae026622880998a22026625380998f5202662fb809987ce0266042815c81232b0c048c17b01230a14048cacf01230334048cf6f01232acc048cf5f0123115c048c61f01231dc4048c8e501232b1c048cd050123288c048c6110123098c048c09101332b5404cc2bb01330d5c04cc3a10133205404cca110133026405cc77b01731fe405ccac30173043c05cc8f9017303744774099958602660bd809995ba026656a809986ae02661f58099902a026646d8099857602661d08099885602661d2809995ae02667008099959e02662fb80998172026636e809881732b7405ccac3017305ec05ccad501730aec05cc3a101730d5c05cc8db0173040405cc7790173316405cc8150173240405cc03d0173107405cc769017333e405ccd0f01731ecc05ccd270173264c05ccd130173269c05ccd2d0173103c05cc9a10173193405cc0cd0173098c05cca110173368405ccdcb01731d7c05cc6a30173397c05cc9750173269405ccd9b01731a7405cc6af01731adc05cc99d01731d9405cc55d01733bfc05ccd37017318f405cc9ad0173365c05cc69701731a9c05cc6b50173267c05cce57017339b405cc0b9042b2b0410ac5e7042b323410acd89125102e656a80b9885602e602a80b9946a02e63c180b9861602e659b80b985ca15f204cc35701332b0c04cc17b0133033404cca0101331db404cc8df0133054c04cc5a50133179c04cc6750133246c04ccac10133234c04cc8b90133026413e4091958602460bd8091959e0246559809195ba02460668091850a024656380919446024605c8091842a02462c480918dc6024636e80919582024604280918bc20242131c3970ae9)) (q (ReplayFast.packedGroup 6 0x23be2c188ef950223be4638ac091bf0fdc46fc7b111bf1ea443f48bf850a22fe56488bf8dc622fe33c88bf958222fe22a83ab917e0eaa462c4b90b7d140e3ce85038e1a1d22255c6e5095719e4255cac109570d4c255c44d09570214255c36b136d0eae14283ab918e0eae06383ab875615ca1d0cf5f08ad034e4e180d3925a034e17780d38742034e25580d381a60dd223bc9bf08ef33e428140c7850a031e04280c684570c2411544318cda24e2131cac704c72b0c131c17b04c70e94131c5e304c72b5c131c9c904c724e4131c26308630a14218c47708630894218c431118b05e414c443182f610c61d2843195ae10c62f18431939210c649c843184c610c623b8431844a10c64628431959610c6218894e918b12e42df44778bc611de0bd847788ee231611188c58a5223161b888c588622b2a23bcac908ef178c23bc66d08ef11dc462c6e309ed22be15788af8fae22be29a88af8e8622be23788af88fe22be2c488af8dc622be1fd820488ef13c423bcac908ef178c23bc17b08ef0fdc23bc8ef08ef19b423bc2af08ef230423bc7d708ef24fc23bcacb08ef162423bc6e308ef14d423bc4df08ef11dc457c3c5115f2b04457c46f115f16a4457ca11115f170c457c053115f12ac457c11b115f0c74457c557115f00540174431959210c63bd84318e8210c627e84318cea10c633c8431886222be22a83aa8f530aec3d4c7f1099d0d46079831c810f2b1c043c351010d1b6e3be86db8db6188a10ac1ff042b11343b44087842a021e14280868ee706a43b9c1ab06891cf63ce873d8f621c82392c60508311a3636a895a88d724ec5604397938a2b02090c285024301dc090c12102b9085610a8adc849f093c56542158ee6085655d821588d60e5a0b1c46302c71aac0b1c15702c708540b14397872e1a36561868d8c961a362d4868d872e1a36564868d95861a36325868d958e1a3636e868d850a1a364fc868d8ee61a36271868d835a1a364cb868d8f522b521cbc773072f2aec1cbc46b072d05560aa868d818623121cbc53d072f0e5c346cad50d1b10ac26a439795920e5e56383978dba0e5e3378996818f031c0aac39702ab049c0aa40c7810a031e06388c48cdb1c941fb45f58bea2b2a0a0c33b02830504336c63707d10da61b488de8bc714f43a740879592021e56e80879586021e04385e38bc619b6066866d819219b648c8ac08bc7021c2f1c5e30cdb10b44e545e3958e178e56485e39586178e2f1866d819a19b6064866d958219b62d5866a8bc72b742f1c0870bc726ac2f1c9cb0bc724143d440879586021e564808795aa021e39e8087810e178e06485e3938a2b022d5c6e30f09021e56a8087810e16ae4ea8ac6810f2b54043cac3010f2b24043cac7010f1ddc043c9c5010f2b04043c085010f021c2d5c8af0b57157c2d440879592021e4e280879582021e04280879576021e3bb8087810e16ae51385ab95ba16ae2d585e39596178e56485e39586178e2d485e38cde178e3a785e38d1a178e45285e38abe178e33685e38a7a178e4d385e38df6178e37285e382ba178e1a985e3866e178e10a8a888b5716fc25c40878eee021e56480879586021e4fb808795ae021e0468087938a021e56080878b56021e56580878b52021e04385e3915e157a2d5c66f0bc5021e5648087938a021e560808793ee021e56b8087811a021e3bb80879586021e55d80878b52021e08780878d1a021e2af808781b6021e2c480878732021e2d58087874a021e043829e92332b1c48cc6e312331e1448cc42b09a91ea656187a98f522466560891980aa16a23d4cac70f532aec3d4c42d0f531a343d4c7930f5324643d4c9a70f532a043d4c4a70f53160c3d449cb958e272e3bb89cb9592272e56189cb8cee16a24d5cac913572b1c4d5c777135727ac4d5c9ab1397209c4e5c9cb13a714f413749cb885a19aa4d5cac3135726ac56449c78d56268a4e2cac7138b1b8c4e2c56f132d015e4608056937719d43a049198fe224662f489188287050c088434795c20d1e2368346935b16b44d6c95f135b2a044d6ca8d135b11444d6c4f10a2109be1378ac2935719dc2d449a98ef61d024d3c7f1134f141c54048ad958e22b616c88ad8cde22b6456871e82cf02140b3c63302cd0bd60cb82f582360bd20b3cac902cf022c0b3c08502cf23740b3c1671581269604289a59582269604589a58bd21f62092c4d9024b04941f749a1869e22ea4cfc9c5068915165598544932f265c563499d8a9e267618b899d847a195a4cbc9d50cd106763a7819d833a1362421c8430819265615c860c84d72b54135cad704d72104135c56f04d72204135c28904d5264e4f7899393fa23224c5cad5131725c44c5c38f131739744c5ce53131710fc4c5ce6913171e544c5ce85131525fe0b4897e8c7b1adc31e498391022b5a22bc98308ad187e30f84569027126c409c8130931260610f8981837e271a4bfc445091925ee42186f692ef12844bbcb370935204e226855683c727bc4bd40d188220346068896283b3078c0ecc1d9102525d6278853692d334ac207496599f2023a484c90915b925265248a829287012c570490194962a0a223c68f088d1f8e61e87e3987e1f8e48087e2828704f40a1c143127d0dc6231837190760dc6154817883eb0dc40fa492f88561d3a495c6f315a9) (q (ReplayFast.packedGroup 6 0x18940a0c8db025104865648121898a0486294812181221cba063c0d3018f107c063c425018f13dc063c479018f0a14063cac9018f10ac063cad5018f2b0c063c17b018f0e94063cad7018f090c063c0c7024304840a0cacb028305040abc93902af1cbc0abc74302af1eac0abc4f102af03340abc22f02af09ec0abc3ab02af0b1c0abcac102af02144db4141883e0506212814189ee050656481418856050656a814182f605061d2814195ae05061218141885a0506515814182aa0506560814187ce05062b781419082050638d81418e3e05061128141895e05064f781418282055e06681578bae055e0ab8179811605e61358179918605e64508a8482af11e40abc28502af05ec0abc5e102af080c0abc12902af0da40fb4155850a0556215815595aa05562128155883e05565648155810a055651a8155936e05563c88155844a055600488568283107c0a0c425028313dc0a0c47902830a140a0cac9028310ac0a0cad5028305ec0a0c3a502832b5c0a0c42d02831c6c0a0c8dd028308940a0c625028304a446d412189ee04860bd8121874a048656b8121898a048649c81218e5e04863a1812189e20486066812082530a14094c17b02532b24094c155025326dc1f340c781a6031e20f80c7884a031e27b80c7850a031e56480c78856031e56a80c79586031e0bd80c7874a031e56b80c78486031e21680c78b32031e26280c79596031e3fc80c7882e031e06680c7818e04a64a78129844604a6456812982f204a64f78129949204a613381298c3a04a631b8156818f2b24063c0cd018f2b2c063c77b018f090c063c17b018f19d4063c129018f12bc063c71f018f238c063c4e3018f15bc0634129850a04a64f78129949204a60a081298c6e04a63fb812982520a522ccc7e9127113de14284f7959213de2c484f78dc613de27b87688a530604294c28b0a53088c294453f884a14fe3c8853f8c5e14fe222896689571a44255c6390957368c255c405095718443c3441d9dfe107622b841d8aba262a155cacb05571fe4155ca4907a50a56564829582ba0a560ab8295810a0f9a077c89107d5034e56e80d381a603be077829595860a562f18295958e0a565648295810e0a562ef829581220a5614c829585020a56111817881df021c077c0d301df2b0c077c5e301df03bc14acac7052b0a1414ac17b052b2b2414ac2950557088c155c2270557087c155cb3705570244155c9e505571cbc155c58905571b8c155c65b05571a2c155cac105570774155cae105570324155c04b05570444155c02b00690a56142829582f60a565648295852a0aae37182ab8e5e0aae2cc8090852b0a1414acac1052b28d414ac5ff052b111414ac44d052b21d41a240d1870a034632380d19b32034634e80d18d5e034635b80d18842034621d80d18d46034669580d1899a03466ca80d18d2e034635380d193b2034672b80d18ec203463bc80d18ad6034620e80d199f2034668780d19a4e03464e680d19b22034634880d18d4a03464df80d19ca6034621f80d19cde03464f180d18f02034632880d18e5a0342131c57f04c73664131c69d04c71abc131c38904c734ac131c4cd04c73654131c69704c71a9c131c37704c71084131c75f04c71aec131c9d904c7395c131c76104c70dbc131cd0f04c7349c131c9cd04c73644131c69104c71a94131c9bf04c7394c131c43f04c739bc131c9e304c72254131c65104c70a5429f4171850a0852069cac301a705ec069c0d302e30a040b8c22302e30b6414c40d39586034e0bd80d3874a034e56b80d384c6034e2f180d39272034e27880d381a605c650081718a3205c65638171959205c636e81718c6205c63b681718c9605c63a18171850a05c615781718cfa05c648d838a81a7034c56340ef924e05c2063cac1018f0444063c0ef018d0486142812182f6048656481218b52048608781218042048606f812181d6048606d81218a9204861f4812182420aae1ad82ab86920aae57082ab837e0aae155838a82a70a140a9cac902a71b540a9c6e30955034e14280d39592034e04380d39586034e0bd80d3874a034e56b80d38bc6034e46280d39596034e3d580d381a6054e33d8153844a054e45f815382a61cce3d487338e5e1cce560873395aa1cce066873384860eae56b83ab92720eae42083ab8ade0eae46483ab93260eae18d83ab86720eae46183ab8cfa1cca0a9c28502a7231c1d540d39ede034e04380d39ebe034e22b80d384c6034e56180d38bc6034e56480d3810e034e0bd80d3874a034e56b80d39272034e46280d39596034e14280d389e2034e46f80d3844a034e16380d3844e034e10f80d3966e034e1fb80d388c6034e4f280d381a6054e39781538e86054e06681538cea054e1c581538f62054e407815383ba054e40b815281a72cdc069c28501a705ec069cac901a71b8c069c65b01a72b04069c1dd01a70734069c1c501a70324069c0d311df056c477c5bd1375237e68288df9c02237e13188df9b96237e6c488df8f66237e69b88df8afe237e6cc88df9586237e2f188df810e237e0bd88df874a237e56b88df918a237e6d088df8d3a237e35788df8d6e237e56588df8c22237e62c88df8aba237e14288df9d16237e3cb88df9dfe237e45f88df8e86237e46f88ef8ed623be3ba88ef8ae223be64688ef92be) (ReplayFast.packedGroup 6 0x32e23180cb858e032e51480cb9586032e56580cb82ba032e14280cb8ed2032e27b80cb82e2032e39080cb8be2032e06581678fda0c820aec8c10a2d051629e84d482532b24094c129028b2b0c0a2c091028b2af40a2c62d028b1db40a2c53d028b24bc0a2cad5028b05140aec42d02bb19bc0d641458a7a1352094cac9025328a4094cac302530244094cabd02530514094c42d025310ac094c12902bb0b940aec15d02cf1e840b3c17902af03340abc42b02af2b540abc42502af107c0abc09102af2b240abc28502af1c240abc15702cf26dc0b3c5e902cf11540b3c45102cf114c0b3c4a302cf2b040b3c7f502cf175c0b341f788a21fd20e1ca490387292c47f415d8122057655e815d95860576094815d85ca05760ae81c38eb616820b3c5eb02cf0b142d8415d828a0576048815d8856057656a815d824205764cd815682530514094c4250253107c094c42b025310b4094cac9025328a4094cac302530244094c2af02530574094c7a1025305e4094c16702530abc094417995aa05e60458179811a05e6042817995ae05e6560817992a605e646a81798ade05e642081798fb205e638f81798a9e05e6393817993de05e611e87d082530a14094cacb025310ac094cad502531094094c41f02531c24094c9b50253114c094c22d02532b5c094c24f025105c62168171958605c60be8171903a05c638d817189c616a20aec2af02bb05140aec42b02bb2b540aec42502bb107c0aec09102bb04840aec15d02e32b2c0b3c7f902cf0a140b3c70902cf05c40b3c9b502cf11540b3c45102cf114c0b3c0ab02cf2b5c0b3c4f110a905760a2815d8856057656a815d82420576212815d883e0576561815d8a2e0576261815d850a0576384815d88a605760948ad682af10940abc41f02af10ac0abc42d02af0a140abc70902af26dc0abc45302af128c0abc9831581055639e815589ee188a0a9c1ab136d051629e874e82830ae439141219592048604281218c662372061c0d301870c6c0a9409f8f3a027e3868744812b0b9c56a409195ba024604a80918122027e53b809f94ea027e1d4809f813e030e061812195860486441812182f604861d2812195aa04861f4812195ae04861ae81218a46048630681218dee048641f81219592048656381218dba055a061c09f01870254061c091018729d4061c3a901872b0c061c883018705ec061c3a5018715cc061cad50187158c061cad70187030c090c1210283129c0a0cac702830a542fb412182f604861d4812187d204861ae8121874a0486441812188a2048628881218a2a0486563812189220482064c8c10a69027e1488090812b032404acac3012b05ec04ac091012b0ea404ac3e9012b025404fc491013f089404fc3ef013f220c04fcad5013f027c0a0cac90283088c0a0c8170283118c0a0c3f7028313540a0c4a90283129c0a0c991028303340a0c67502831ec40a0c1450283284456540c98522024204acac3012b050404ac155012b14f404ac64b012b024404ac4a7012b05ec04ac3a5012b2b5c04ac3a9012b032404ac3ef012b220c04acad5012b2b1c04ac295012b02540874155958605560a081559592055604f8155812205561d4815582f605561d2815595ae055606481558a4605560ae81558c960556500815587d205561ae81559106055656a8155958e05563b681558486055640b8155939e05563ab8155935a055611b815582aa181a0aec09102bb05ec0aec3a502bb2b5c0aeca0102bb220c0aecad502bb2b240aeca2902bb29f40aec60d02bb2b1c0abc76d02af205c0abc9cf02af1d5c0abc23702ab0cf41a94141958e05065648141813e05060488141828205562548155819a0556253815581920556561815582f605561d2815595ae05561d4815587de0556441815595aa055614a8155812a043a0a0c14102ab02440aac45102ab03240aacac302ab05ec0aac3a902ab0fa40aac35d02ab0e940aacad702ab220c0aacad502ab027c0aacac902ab14440aac4d502ab10b40aac9bd02ab2b1c0aacac102ab04840aac72f02ab0f9c0aac56f02ab21040aac0cd02ab16b40aac71f02ab1c9c0aac08b13390506048814188a205060648141958605060bd8141875205061f4814186ba05061d281419106050629e814194f605062888141958e050626a812195ae048656a8121885a04864de8121958204864208121910204862b78121851204860b38121840604860ff812183860486054879081930a44048409f9586027e563809f82f6027e048809f8752027e1f4809f8692027e1ad809f88a2027e148809f9592027e371809f8cf2027e32d809f9582027e10f809f83ba027e064809f82ba027e04f8121809204864a185a881a71144069c29101a72b24069c58101a727fc33c40c7812a043a048cac701232b74048c091018f1db4063cac9018f034c063c42d018f10ac063cad5018f06b4063cac3018f05ec337409195ba0246564809181a602465618091810e02462128091883e0246142809189ee02460638091824202465658091828202465608091810a02460aa8091936e02463978091844602420a0c0870283107c0a0c425028313dc0a0c47902830a140a0c17b02830e940a0cad7028310ac0a0cad502832b240a0c42d028315bc0a0c71b028308940a0c82d028302440a0c78d0283)))) (q (q (ReplayFast.packedGroup 6 0x4860f88121958604860488121957a048602781218c5a04863b68121959204860658121820204862d4812189c604860908129809e04a606181298eda0512090c42d0359030e56180c38122030e55e80c3809e030e31680c38eda030e56580c38196030e08080c3818604860878121824204a648e81298d5604a61118462824303ac090c0db02430e6c090c3990a39034e56580d38dde034e2e2874281872b0c061c09101872af4061c04f018718b4061c76d01872b2c061c0cb01870404061c12101870a14061c91d018717a4061c15b0187043c061c39b01871464061c11d018703ac44c404f9586013e565804f855e013e564804f8196013e080804f8122013e55e804f814e013e02780c3844a030e16680c38446030e06180d383ba034e58280d3811a034e2f480d38cb6034e56b80d3875e034e39180d38e36034e21680d3860e034e0698129821e04a60948139847604e613d813989e204e654681399196195a094c42d0b7d034e23180d38d56034e56580d3855e034e46080d38ffe034e0b080d389be034e50880d3894e10c2061c0910187013c061c22501872af4061c2cd0187032c061cac301870404061c0c301a710b4069c41f01a71094069c5a901a7138c069c71b09ed030e04880c3809e030e11280c3957a030e11180c388c6030e35580c3859a030e06580c39586030e56580c38202030e14280c3821e030e07580c388d21352053c455014f114c053c4510af9013e561804f82f6013e02780a7903a029e56180a78196029e08080a78122029e55e80a7850a029e2f480a78186029e05380d3885a034e21580d395aa034e05880d3811a034e0bc80d388ea2692058c1570e5d029e04380a78122029e55e80a78196029e56180a78202029e56580a7821e029e07280a781be029e05380b180ee02c609c80b195aa02c626a80b186ae1f32053c087014f0244053c0cb014f029c058cac301630404058c285016317a4058cacb0163043c058c5a901630abc058c5bf016312fc058c23b01630854058c5ef0163054c058c1290163160c56040a79592029e04880a7814e02c604280b1811a02c656080b195ae02c637180b1816202d621680b5885602d656a80b5848605e2058c8c10b7d029e3ff80a79182029e56180a79592029e06580a78202029e56580a7809e029e40e80a78b52029e27180a7855e029e04880a7957a029e04380a782aa029e21680a7884a029e05380b1816202d638f80b5816a034e0d980d38376034e31780d38132250205ac3e50e8502c62c480b181a602c62e680b0814f10ac053cad5014f1094053c42d014f2b2c053c101014f2b24053c945014f254c053c5e9014f2b5c053c291014f114c053c0b1014f1624053c743014f199c053c71f014f1f5c053c3db014f16c4053ca89014f029c05ac7ed016b117405ac2f9016b261c24e40b1840a02c629f80b1816a02c605883ce82ab23042df404f9586013e565804f855e013e564804f8196013e080804f8122013e55e804f810e013e1fc804f8242013e0278155850a05562f48155901e05562d48155821e05562718155825205560428155958205563718155828a0556216871a828b2b240a2c085028b2b040a2c6e3028b02340a2cad7028b2b0c0a2cacb028b02440a2cabd028b0fe40a2c0cb028b04040a2c121028b0a140a2c10f028b03940a2c0df028b03ac0a2c5a9028b138c0a2c80f028b23ac0a2c139028b2b540a2c677028b1c8c0a2c307028b1d3c0a2c26f028b195c0a2c9a702c504e603f8139811a04e61428139958604e60808139812204e60438139934a04e622a8139917604e624f813981e604e6570846e825303ac094cabd02530ec4094ca870253245c094c4f102531154094c7c30253080c094c1cd025306fc094c87b02531e44094c07102530d4424f404f8122013e55e804f9592013e561804f87f2013e565804f855e013e065804f8202013e460804f8ffe013e0278129885a04a620f8129884a04a62d4812989c604a638e81298e3604a62c481298dca04a637181298fda04a65608129879e04a60428129834604a629f8129852204a605a8129840a04a622a812988a615f2080cac9020303343e5404f8ffe013e460804f9586013e565804f8242013e048804f957a013e564804f87f2013e157804f8196013e043804f89be013e2d4804f821e013e3e6804f80e2013e0278101810a040658281019582040616c81018bd204060b081018dc604063778101894e04063368a86809f037c027cabd009f1f34027c7ff009f2304027c2af009f04e4027c6ef009f044c027c4a7009f046c027c159009f0404027c46d009f11bc027c47f009f013c094c939025313c44574121958604860488121957a0486355812188c60486145837081970244065cabd01972b24065c53d019704a4065c22501970b34065c0cb02431b74090c8a702432b54090c121028b10b40a2c66f0e35048629e866a819704a4065c22501970244065cabd01972b24065c2230197118c065c3f701970514065c0cb02430334090c7a102e1032e0a280cb884a032e20f80cb885a032e56480cb8252032e11280cb8122032e55e80cb8446032e1fb80cb82aa032e0a280cb8856032e56a80cb8242032e09480cb884a032e20f80cb885a032e11280cb9592032e04880cb957a032e11180cb87ee) (ReplayFast.packedGroup 6 0x68e27c81a3880a068e31c81a38d4a068e4df81a39ca6068e4f181a38ca2068e6828414833331c40ccc90b03330f040ccc4b70333095c0ccc25f0a65060e0278183958a060e0be8838818f031c1f740c9855e03220bdc16302f72b840bdc35b02f723d424e41798eea05e62bb817991b205e62cd85b8814b029461e4171809e05c6562817195760b020b3c3eb02cf120429741638692058e236849c82c32d1c0b0c34102bb0f241f7414587d605161e4814482b7395c46941599576118a0aac90f02ab07943874081958e02060278081958a020604081558eee055656181559166055611185a081030554040cac701031ddc040c46301032b0c040c17d01031aac040c4e3010316a4040c10b010302040acc4f302b303340accac702b3055c0acc83102b32d640accac102b3033c0acc14302b32b5c0acc2c102b3124c2f141579592055e372864882ab2b1c0aac77702ab05540abcac902af2b1c0abc6d502af1b943bf4155958e05563bb8810828b0d040a2cae1028b0f141f541438c02050e42783ec82732b3c09cc699027320343a9412984f204a65988272824f066c093c89309390476351863c82331dec08ccacb02330a841f2410183760942079c3490639032e27185a8818714f439740b58aa218aa058c34b07d102363c7808d8da602364b8808d9ca60236734808d9d0a02361c7808d8c2a023604687a2814f349c053ca131a21028e25f8478812b0abc04ac2990eb102464df8850811b2184309404f809e2b72043c60d010f025439b407f947e01fe4f78380809f013c56340778f6a3682038c60f0685013e048804f957a013e027807180e201de112807784460fda038c0cb00e3013c038c0c300e301c403bcb0500ef024403bcabd00ef2b0c03bc2e500ef040403bc08700ef029c03bc0b500ef17a403bc5a900ef043c03bc02100ef023403bc49900ef021403bcac100ef02c403bc49f00ef03cc03bc35d00ef01fc03bc07701471eac051c0a302331bec08cc46f0233047408cc31d0233038c08cc74d023312ec2df40b195ae02c604580b188ea02c642586bc81470234051cad70147195c051c3530147171c051c339151901c60488071957a01c65648071958601c6027807185ca01c60658071820201c603880a38dba028e3b680a38c62028e41d80a38d56028e14080a38306028e2d680a38b52028e27180a3835a028e39180a3885a028e05180b1934e1d3a038c09100e32af4038cac300e3013c038c2e500e3032c038c10100e3021c038c0a700e3049c038c28500e307fc038c20300e302a4038c87b00e302c4038c1bf00e3072c038c49f00e303cc038c11900e31aac038c70300e30b54038c29700e316a4038c10f00e319ac038c5bf00e301c4094c021025306640eb4119823204a62d48129821e04a603883a6824f2b24093c091024f032c093c0a7024f19e414240c38122030e55e80c3809e030e0618127844a049e11183f68187030c093cac3024f2b2c093c091024f2af4093c04f024f0b94093c0cb024f0404093c087024f029c093c077024f01fc093c0b5024f1264093c49f024f03cc093c10f024f0c74237412187161d0a061c09101872af4061c04f0187030c090c2250243088c1fb40c39596030e04880c3957a030e02780c3818604863b681218c620486090812783060a4a090c09102432af4090c04f0243030c090c28b0c61030e56180c38122030e55e80c3809e030e17280c38196030e0618121824202c2056c053015904865658121850a04860438121812204860658121814e04860ff8121840604860548121893e048625c81218aae04860cc84da81872b24061c0910187032c061c0a7018719e414240a183a202860e38790809f2b0c027c17b009f030c027c04f01431fe4050c2af01432b24050cac30143032c050c10101430244050cabd01430a14050c085014317a4050cac101431b8c050c0a102430774090c0e102430e2c3a140e189e20482050c0c301430214050cac10143032c050c5830143021c050c0910143030c050c0b501432b0c050c0cb01430404050c0a7014316a4050c0a1021d02d656480b5810a02d656080b58dc602d604680b5816a2b5a050c10101430084050c07701430474050c0a101c30384093c0d7024f15240ac40c39586030e0bd80c28243139454340c3809e030e56480c39586030e06580c38202030e06181218dba04863b681218b52048627181218e4604863d88742823b126408ec49f023b01c442640c3809e030e40380c3855e030e56180c38196030e08080c38122030e55e80c3810e030e05380c3850a030e061811d844a0476111811d843e0476113811d88c60476355811d923a04760ad811d901e047608c811d824e047608e8121824204a62168129885604a638d81298cde2b52090c10102430484094c7b10e85048640b81218e46048656a812189c60486088812186020d1a08ec11d0243049c090c28502432b24090c58902431b8c090c65b02430734090c1c5024309b4090c7910243270c090c121025311b4094c4a1025303c4298412195820486570812187f60486025812185de04860a1833e81870244061cac901872b0c061c0cb01870404061c2850187021c061c0a7018719e4061c0b101871264061c5ff01871cbc061cac10187179c061c3e31239013e02780c38186)) (q (ReplayFast.packedGroup 6 0x14541b4c369082b0e0c20ac62b082b101420ac411082b10542f7c6111b4517ae0c585eb91f615d2261c13b0987284c261c62b09871014261c41109850b6611182d88bd30d3c0c945d79592175e56385d7809e175e56285d78bce175e21485d7852a175e3d885d795ae173656385cd9116173656a85cd8e0217362b785c9885a1c7a2e3c7910b8f13b431745c588aa171622985c58f922a022c3cacf0b0f2adc2c345b9844609b22dac4930dd116c61a786e88203040456543b78e360ede39183b7860e1fba02cc81700b31c8402ccad500b310b402cc059076d15063978541819a0422087c0cd021d01c674580719d0a01c63628071871e01c656b80719d0201c62a080718d9601c63c08070836733bc0d9c1b319e10f9672983e48b5b26a45644417882e2b2229fc24b0a7d168e2788a868b33013c2cccac50b33255c385443188e2285a1ffc4f107fd070e234843082c3070c565414582c20512291c3930a4508562fc8ac282a7054c10a4581925e2b72064c7ff019111d623a8ac089af135c56e45458a8a2b3a0ecc6db159102a605481d88ad3136c2b4424d849a1bb20c7c18f158505e6354817883730abc0dc457d85622602065c17d019513ee27d8ac882ab013c0aa456d809e243a29fc25b0a7d151e2a38ace8aa30e242a8c60912c9153e2c4872e8a932b0c2a4c0510a93039408542318e5e08c611887408a7f1e5c29fc4a9158914a621c811c8a472b04291c2df0a470224291c39d0a4704ac19f445b88b61442042c0850a470224291cac50a470b0456b451d906e2b0a053c697014f1a6c053cda3014f3644053c611014f029c4e6410982122b0a28cc8f915a914561b785158d8612aa27ccda309f3368427cc98d02750c0e6e583038f660c0e2bf83039b320c0e34e83038d5e0c0e35b8303870a0c0e6958303899a0c0e2348303939a0c0e6cb83038d2e0c0e353830393b20c0e0ad83039b220c0e34883038d4a0c0e4df83039ca60c0e1f283039d0a0c0e72683039cca0c0e7408303889e0c0e32683038d620c0e35183039cae0c0e3b0830388860c0e56b83039d160c0e50a83038da20c0e7818303860613e678084f9887a13e64ee84f99cf613e634784f98f3613e620c84f9873213e650984f9807a13e64398c72858714bc161c531058712d4161415982b22b3a0aec17502b913de56584f79b4613de07684f7882213de1c1896289e71b74563407780ee368a270c53d09c3177c56344db8eda2b1a23fc47f0a61031e25380c689871944261c29b098719546e544bf956e099223bce5d08ef108423bc75f08ef1a8c23bc38908ef25a423bcd9908ef1a7423bc6af08ef1adc23bc76508ef34ac23bc4cd08ef365423bc69708ef1a9c23bc9d908ef056c23bc38f08ef0d4c23bc1d708ef11dc1d2432f865e31ca08fcad7023f27cc08f415f8dd2057e27181ac8297057c0a5c14b07dd12a663984a98f8e31c2251c95f094727f45404487929a282a1fdc1f507f710641fd447585d211d6067802c88d3104c234c5db08d333e4234cd0f08d3349c3d94447886e111e34884478f661382221ce5508873934221ce6d0d6510c61c28431882610c62ed843199f210c668784319a5a10c620784319b3210c634e8431881610c66ca84318d2e10c621c84318d6e10c64e684319b2210c63488431886e10c614b89b285ef0bdc1fe43fb9d020b12049c09314210fe6067837487db2cc410243e59cd60f9673483e58e6239321edc17d0b910f3e143848c87630a1c24343af9c8a10621d5c511050d0ea655f83a9956e115a1d3c17d074f062c3ac43a595aa0e9672e83a590c2051a05ac779016b176c05ac389016b34ac05ac4cd016b33e405acd0f016b349c05ac9cd016b365c05ac697016b1a6c05acda1016b364c05ac405016b03b405a439b8a82115a10ec21d1595086610c839b84421a021cccdcb07331ecc50e43818a7a0e0627f894086e30d3c1f643698ca20da621789ec86a32b5c1a8c34b06a1093e562824f8c9e093a1a8cad706a30e8c2da43478ffe0d1e559883a86832b141a0c7e10683257c1a0c8090bc10cbe0418c7086430e7c190c39506431804190c6bf067d0c06228888a85f3109417cc97f0f210bbe22a82ef88a218720acc77702b10b9e3c9866885cb05f4172c18b0eb50b56093832e858b2854162c68f058b111c162c9dd058b3bfc162c41b058b1fac36442978d4a0a5e4d782979b960a5e50d8a12852b2b1414ac95f12c109f607c827d820a09f61e1827d8726168a13ac27504f90536045814d958a05360a682958cfe0a563ee83f085232b5c148c95f0cfd0a1622a828588fa0a164ba8a82837706ec142c1b3050b110c0bb428184860f4a139cac504e725342b6426f8fe209be4ab826f92be09be3708ad684db062c16c426b844a09ae49c826b951209ae56b826b944a2682133ca050bb9060e0278183958a060e4af818395ae060e1a7818284af062412bc17515c1093e34a8682847b27bc4a4423b84c208ee12c853483bb0ef40eec3dd1421075e4128ac6836706cc56341a38ef2068e2ed81a392ca068e4b481a39b32068e69581a399f2068e01e81a39426068e68881a39a4e068e20581a39b2a068e34f81a38d5e068e35b81a38842068e21d81a38d46068e4e681a39b22068e34d81a38d4e068e4ec81a39cae068e3b081a382b6) (q (ReplayFast.packedGroup 6 0x1d0c06cc22f01b31b0c06ccac101b32acc06ccabb01b30e7c06cc39501b3114406cc4d701b3137406ccacb01b312dc06cc4fd01b30cfc06cc32101b304c413a40c981c603261cf80c9872a032628780c98a02032610f80c9844e032622880c98446032611280c9958603263c680c99576032655980c994e6032636180c99582032603a80c98642032606480d9874e03663ac80d98322036656580d98bee036606c818f8922063e242818f87ae063e0c78793856614c206ccac301b30fac06cc0d911990c865618321873e0c861ca8321844a0c86190879383721e4e164879385661e4e0c7879389221e4e1f58793919a1e4e0c280d99262036606c8793809604420c7c9e5031f13740c7cae1031f12dc0c7c04b031f17440c7c33f031f03640c7478d873e1e36111878d844a1e361fb878d858e1e36166878d81921e36190878d8be61e36403878d919a1e36565878d8922248a064c7f9019303243c6cacb0f1b120c49140e38d16038e55e875081a3098c068c0d101c700f4071c01101c730f4071c0e3187d1b666d086d980ee1b6625c86d98f821b663a186d98db21c823c5c62f0f17134c2c245198f72146625c8519902e14623c3ca4b150d1dfe54d877f950a1dfe22a85f08edb26fc0a3475386ae03ba0a1c17d02871a2c0a14751844a1d4611184628e8b02843a2cac70e8b196c3a2c9510e0f0f9c56b44eb869e13aa0c6cad5031b05e40c6c8d5031b24840c6c707031b063438d44f99a0a13e656384f98d2213e627c84aa8e67115c54e470795aa1c1e2b3870790b60d8230acacf0c2b136c23146138116184e33c86138a2a2b0a261c6150987130c30945838b06184a2fcc7070c2514562fc861284df09bc30943698c2a0da220ac615082905fe30a817e89ef185428a432f865e184a053c615014d0c0e30a83038606184a10cc61509ed013e02782188947128c3094341809e0d020bcc1790c2504e609c8612852b013c14a414d809e05320d1c6150345093e027824e85df0bbc309472784de184a139c04f04e5070e30981c38c2a070a14bc613052f185414b40b58c2a02d2234c61508d112a6254861287b70f6c3094487890e184a255c6150955098e30a82628e37271c30942c18582184a387c61514250dbe30a836e8bb718542ed45718c2a15c22bdc57b0c250f9e1f386128e17013c3f0453b8c2a14ea384c9890c251c0e0278914849b0934309400b8c2a002a34ac6950c25008e011861286270c4c30944e789ce184a219c04f08651bee44f86128ddb22a430946db809e228a02ec05d0c25195632a8612842f013c10b40838106184a1c1c615070503f630a80fc8537185414d44078c2a101a364c7030c25187630e86128cbf197c309415182a2184a1c6c38d0c2516be02785ae8d87160c30944298852184a2d3c04f0b4d15e60278578851f0a3c30945658aca184a138c04f04e1154e2a986128b1b1634309459b8b36184a2c9c5930c251a1602786848c87190c309450d8a1a184a340c04f0d0116962d286128d7f257430946bd928e184a359c9550c251aae4a686128d53257c309469992ae184a2cfc59f0c2516762ce86128bdb17b4309468b8d56184a338c6710c2519ce33986128d071aa4309467f8d32184a2eac5d50c25179e2f386128c8b191430943b5809e0ed2320c6410c25198e33186128ca7194c309467d809e1a0a33cc04f0cfd19de15286778c3219de48987288ceb184c33ac9570ceb2af433ac7410ceb1f94543466f8a7a2a0a334c04f10f108263098209811608262d282088ccf062c333c2990ccf0b6413f4661809e198633086128cb701d432dc0a10409193e2b7864f926a00b22e2c6130b8b11442e242bf809e0afe3a082bf8e5e0afe15f864f8ea20f7a148c04f0523184c148c08b0523022414843df81160f7a1f6c69107db27040a343df8b120f7e1f683de8c97175c56041d5809e075630981d58e12075624681d58116075657d81d58f9e19fa0e4c1d5039307243c84649809e192633f864987be1cba31ec33f0c7b174431ec0dd022118de06186378abe1ae2319c38b0e8518c60c58ac28c5b062c16c4627851a189e56186278b720a62312c451093d0c86272832080332b0400cc4d9003312dc00cc5d10033006419f425d8c26097612e862584d21592310c649159118560278c8a8c27013c562458f885a163a306c621158d0bde30682f68c1f2b3c307c4db07ed02ae0b580ab815612321dbc4e3076d182614982d881630e8c05842f786660bde043878a85eb2b2c17ac6f111cd0b3e23c85f28517189c564418185ea06060cb82f6809f013c0c0cacf0303088c0c0c04f03032b3c0c0c28b03030604167460794621f12167c04f059d11664b9840a85bb2b7416ec42b0bc5001e22c800785ba001e31180078b12001a2ffcacf0bff136c23145f9831609ba2fbc0cd0b5917c61f681fe82ff343c0bfcd1102ff341c0bfc611142504ae560812b811204ae3b9812b825605fe01a817f82fe23da2f7c3730bdf0db43fd43218be60c821b4c57f06d31de41b4c5db06d300f41b4c36f06d3023c1b4cd2b06d313341b4cd9b06d30e0c1b4cd1106d3349c1b4c9cd06d3365c1b4c69f06d31abc1b4c6b706d319341b4c6b106d31a8c1b4c62b06d310141b4cd9306d31a6c1b4c6a706d327641b4ce5706d31d841b4c15b06d3) (ReplayFast.packedGroup 6 0x8dc092c4af024b1bcc092cacb024b157c092c5fd024b18dc092c14b024b0e541d5412181920486313812189b604860498462819302ec064cad50193136c064c627019301e4064cac901932af4064cabb019329cc064c74301931cbc064c45101930334064c5e701932b0c064cac101930484064c75901930abc064c0c9024b022c092c5a5024b125c092cad7024b276c092c9d1024b0d3c092c42d024b107c092c2d5024b0fc4092c5b7024b157c092c173024b04ac30040c98eae032648d80c98fa6032627280c882432af4090cac9024329cc090c72f0243179c090cac1024329dc090c4db024305f4090c093024319c4090c56302432b5c090c11f02432b1c090c81702430644090c243103502ee03c80bb8176048655d83008177136c05dc6270177118c05dc17d01771a2c05d40c9850e0e2a05dc42b01770aec05dc5070e9d024e0be80938d161b9a03cc28700f3032403ccac900f3038c03cc0bb00f30b3403ccac300f30fa403cc0790127088c049c2250127118c049c3db012703c4049c2c70127060c049c2bb01271b9c049c4910127122c049c21f01272b54049cad701272b1c049c3e70127024c090c67b02431554090cacb0243170c090c13d02430c74090c1cb02430494090c511024313c4090c14b02431744090c5e302431b9c090cad702432a34090ca010241049627f8125894e0df2049c2cd01270fa4049c48b01271214049c2870127088c049c2250127118c049c3db01270b1c049c4e50127024c092c511024b14d4092c4a5024b129c092c4b5024b0b3c3004121850e048656181218cf604862aa8121959604862d481218b86048606d8121863a04860e5812180ea04862f081218b12048601481218242049628581258702049207fc3cd158d02ee07f80bb9b9602ee56480bb81c602ee55980bb8aba02ee55d80bb8ab602ee7af80bb8c3e02ee7a080bb94ee02ee53980bb94ea02ee06480bb9dfe02ee11180bb9c0202ee11280bb9b1202ee21080bb958602ee62c80bb82ba02ee0a880bb837202ee05d8501855a14062b985018ac614061f7850187d2140615d85018dce140656585019b4214062928501878a14061ae850186b61406248850195aa140672e850195ae1406745850180ba14063af850189ba140627385018bb614063518501958e14066828501894e140600885018aa2140630885018f5614061218501921614063f185018f6614061c18501880e1406234850192d21406695850193d214066c985018c7214062088501881614066cc85019b2e140634d8501886e140635285018ca214061b685018d3a140621c850186ee14064ec850183ea14061f285019ca614063b2850182b6140674085019d0a14061c78501889e140649985018d26140631d850186f6140636085018cb2140644a850188321406379850186c6140643087c482a3038c0a8cac302a303fc0a8cab302a313940a8ca7702a329d40a8c0c902a30544280c17d0a030f6c280c3e90a030aec280c6e70a030d74280c4850a03122c280cad50a0314d4280c4e70a0312d4280cac10a030614280c2870a031444280c4a50a03031c478415195920546064815195660546272815194ee054607f815182a2140625b8501896a1406563850188a21406280850f894a143e284850f894e143e28785479322151e2c485478dba151e3b4854788f2151e04585478be6151e13b85478cfa151e09b833e8a1f11e41c54501850e14421ebc7b1102d0546272887c81ff2acc07fc4e501ff088c07fc22501ff03fc0a8c15107af1d641ebc8c110f9054607f815195920546071815195660546272815194e60546531815194ea0546064815182fa0546411815187d20546373815186ba05462488151890a054626b81518a6a05465658151897605462d6815189fa05463bd81518e920546331815182a20f5e56383d78fee0f5e19e83218dca12ba07fcac901ff038c07fcac301ff29dc07fca7301ff298c07fca7501ff032407fc22501ff0abc07fc1b901ff0b2407fc2ad01ff15cc07fc56301ff0fbc07fc3e901ff0aec07fc6e701ff2b2c07fc52501ff0d7407fc49101ff2b5407fc5ad01ff13f407fc77b01ff137407fc4e701ff198c07fc15101ff2b1c07fc4a701ff2b0407fc7f701ff0cf407fc6e501ff1b5407fc4af01ff1bcc07fc74b01ff229431e40938446024e112809388c6024e1fb8093859a024e2a3809387b6024e46080938ac6024e1f480939596024e04980ff892203fe30080ff894e248a049cacb012703fc04940c981922b0a0c7c483141d057e4eb83ea8193063c064c50701931404064c225019303240afc1b902bf0f640afc53102bf120c3a740c9958e032656480c981c6032628380c9844a032643a80c98e9e032621680c9884a032624880c982be03260648478831f0e8c0c7cad7031f141c0c7c223031f08940c7cab3031f19ec0c7c2cd031f2b0c0c7cacb031f07cc0c7c5c3031f2b1c06ccac901b30f9c06cc58115a9032628780c9819203662f080d98b12036656480d981c603661d180d995ae036628780d98a02036610f80d9844e036611280d98f1a036653980d98d86036656080d98352036606c818f885a063e215818f8f22063e56a818f8012063e121818f86c6063e0238aca81b32b2406cc0e301b3140406cc50f01b31e3406cca7301b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c012ca11004b142c012c029004b00940ff40c38f56030e40a8478817702c405dcac9017729ec05dc743017708bc05dc0c30175031e22a80c79116031e4fb8350818713fc061c079018702c4061c4550187180c061ca7501872b0c061ca7f0187189c061cac9018705f4061c189018706d4061c17501870a7c061c1c50187072c061c13d01871e2c061c62501870994061c1a10187119c061cacb0187039412940bb8a0e02ee05880bb94ea02ee56180bb94f602ee39780bb80f202ee22a80bb8c0602ee31380bb8176030e1ed80c387e6030e23180c38322030e56b80c386b6030e1a480c393de030e4fe810e817702c405dca7501772b0c05dca7b01771cbc05dc0790177115405dc6030177189c05dc0bb0187118c061c29f01870644061cad7018727bc061c9fd01870714061c87b018703c4061c35b021d02ee05880bb8a0e02ee03c80bb88aa02ee30180bb8d1602ee1f480bb81e202ee05d80c381262b5a05dc507017702c405dcac301771a2c05dc3e9017729ec05dc72f017727bc05dc9fd01770d6c08740b180f202c656480b1817602c606480b18162030e29e80c3894a030e28480c38a0e030e28280c3894e030e06180c7819a031e2f380c79582031e30180c78242031e0be80c78d16031e33f80c78d06031e33980c78ce2031e56380c787b6031e1f480c786ba031e06381bf911606fe4bc81bf86b606fe56a81bf95ae06fe19981bf848606fe0df81cd951a073641481cd902e07360ee86ac837f03c40dfcac3037f0ce4087c1bf021f072c087c479021f0dac087c353021f1eac087cacb021f0c7408740c78242031e05880c78a0e031e56480c78192031e29e80c78d16031e06180c7958e031e33980c782fa031e4c880c7845e031e06680c789fe031e31380c79576031e3bb80c7951a031e1fb80c78cda031e15780c7818e04a2090c627024304840e6c159158d067e4308352824302ec090c079024302c4090c50502431424090cac902430324090c0c30243179c090cac10243180c090c4a502430714090c1cd02431e442c240b1817602c603c80b18162048653e81218242067e564819f850e067e228819f89aa04f620f813d884a0752090c0b102432b24090ca7d02430a1c090c0bb024301e4090c13d02431144090c0930243222c090cad702432b1c090cad502430f9c090c60302430714090c1cd024321ec090c79102430d74090c62502431374090c19f02431dcc090c47902431bec090413d819204f6561813d8d1604f60be813d8e9e04f6173813d89c616d2058c28701630324058c0bb0163189c058c07901632b24058c74301631cbc058c5e701632b0c058cac1016304f4058c17d01631a2c058c671016319cc058cac701631394058c15101632b2c058c77d0163073c058cabb01631ddc058ca8d01630fdc058c7b10163205c058c72101631c8c058cad5016310b4058c8270163138c058c0b103e70ce417b41cf850e073e4bc81cf88a2073e56b81cf8c06073e44581cf838a073e0e681cf95aa073e3c881cf8c4a073e44381cf8b0a073e31481cf8dee073e44e840c82a305f40a8c10f02a307cc0a8c4510a2104f6313813d959204f605d813d827a054606481518e86054611781518e5e05462f38151958205460a881cf8eb6073e14381cf89ca073e0e78207953a081e54682078fe2081e354845a839f2b240e7c0c9039f1d0c0e7c22f039f189c0e7c0bb039f04f40e7c72f039f179c0e7cac1039f05440e7c75b039f0abc0e7c4e5039f04a40e7c287039f08d40e7c3b1039f11440e7c511039f073c103c3a315ad073e31381cf8eb6073e15781cf8d52073e56481cf8bce073e56081cf8bda073e14381cf80f2073e28881cf873e073e04181cf8cfa073e37d81cf8356270a0c8c079032316ec4bc4151850e054603c81519576054653b815192f20546228815195ae054627281518c0605462888151838a05460e68151873e05463c8815189ba05463128151896e054629081518c5205463ef81518df619f209ec0c9027b04f40a8c4fb02a32b2c023413d827a054656584c4827b29a409eca73027b032409ec0bb027b189c09ec079027b2b2409ec7f9027b1dec09ec441027b253c09ec5e7027b198c09ecac1027b1fdc09ec287027b073c09ec4510c05032605d80c980f2032656480c9827a032628280c98192054649d8151958205463718ac681932b24064c079019302ec064c0c902a30a1c0a8c13d02a314f40a8c4a502a314140a8c58902a312340a8c16b02a305440c8c16903230dac0c8c4ff0323189c0c8cad70323197c0c8cac703231ddc0c8c7c503230fdc0c8ca3f03230abc4e1415182d6054620f8584827b0a1c09ec589027b02ec09ec079027b114409ec207027b071409ec2f90e9d03262c480c98176032603c80c99592032655d80c994ee032622880c99116032656a80c9958e032637180c995820326064813d850e04f649d813d840e04f656b813d838a04f617c813d910e04f62c2813d8dee04f62528842824b0334324412192f61032064c07907bd02ee56480bb8176032636e8ac68177136c05dc0bb01932b54064c0c902430484092cad7024b1aa4092c5a5024b1d5c092c11f024b1144092cac9024b189c092c4db024b2b0c092c463024b1a2c092c17d024b2b1c092c817024b0f9c092c243024b) (ReplayFast.packedGroup 6 0x6c602f81b180ce06c603481b185f606c644581b1917606c63cc81b1832a06c654181b1941206c61fe81b19a4e06c625981b1881606c609f81b19b2a06c61da81b18d2e06c60a481b1829e06c621c81b19cea06c635b81b19caa06c63b081b1836209160fd82459a6e091668289b083632b2c0d8c5bd0363280c0d8c74303631b94155411782fa045e16681178316045e56e8117958e045e0ac81178856045e2f181178b8a222a026c17d0b51001e5648007800e01360288ac2800f0a1c003c453000f2b1c003cadd000f2444003c2cf000f14f4003c245000f0134003c429000f188c003c007022f2b0408bc589022f155c08bc2df022f0224211404d850e0136229804d85a60136563804d95ba0136488804d84460136112804d809a045e1228117859e045e29e81178eb2045e1178117822e06c646084d8822f0a1c08bc2d3022f2b1c08bc117036301340d8c53d03632b740d8c42b036324a40d8c453036324440d8c2c9036329c40d8c1b105e31a14178c4dd05e30e74178c47b05e3144c09442d3850e0b4e22982d38b162b72167c287059f0d34167c453059f2b1c167c583059f2b04167c2df059f0224167cadd059f2444167c42b059f18a4167c033059f00dc18a404d822e01360be804c850f2aec08bc11715b90496092810c848b0334122c5e7048b2b04122c6290f5d045e5638117822e0912132cacb04cb12e4132c4c5126d045e3bb81179586045e4598116848b114c122c88b048b0b34122c0e30489094e082825381f2094e0ac8142822f2b1c08bc11704a70e4c0d841179586045e0288117958e045e2d4811784a6045e08b81b084a72b0c129c05104a71474129c86b02150916561824580a216c2026c1b1009b114c026c357009b2af4026cabb009b2b74026c91f009b236c026c911009b162c026c18f009b14f4026c6c3009b2b04026c04d048b18a429141b1836209161228253957a0aea122c1b1048b2b0c122c877048b1a2c122c751048b114c122cadd048b162c122c777048b0564122c709048b0abc122c5b904fd06c60be81b188a606c61ab81b184a606c656081b185be06c604481b1866a06c613281b1859a06c631881b1853e06c60cd81b1910a06c644481b1836209162138245848a0d12132cac104cb114c132c35704cb0224132c2df04cb0cd4132cadd04cb2b04132c08904cb0134132c2df04cb114c132c35704cb10ac132c31504cb0bfc132c03704cb00cc132c77304cb06c4132cabb1221094e36182538a7a094e56e825388561d3a122c77308450476387811c846f1bfc11bc5670e3908d64fb861c843719fc10dc7fd0eb1081e2738ad483ff1ef456541f79b4607de3dc8da083e700f43874151883605420eec80103bb03dc47941cf9592073e37581cf8bce1cba0e6c02515b906fe56a81bf85be06fe02a81bf86960c2a0c8c41103231c3c4b141559586055645985a882a324342b0414b89b6052e345883a82431f6c090c2450e75016e561805b87d6016e374805b8792016a087c225021f0b34087c2f1021f0b6c087c2d3021f2b0c087cac9021f08c4087c7c5021f0334087c743021f0edc2d440f3821603ce07986e881e31aac3c340df84fe054a064c9bf019313dc35240c788a6031e56b80c783ee031e16580c78d52031e3b580c7957a031e2cc80c782aa031e11080c7831a0d0a061c8950385025e30f80978ee2025e2bf80979b32025e21080978d3a025e21d80978d46025e72b80978ec2025e729809782b6025e56180978fc6025e2ae809798b2025e77f80979582025e22b8097908a025e4f1809786ae025e45c80978986025e4668097812e1b5a05ece7b017b277405ec41b017b3c0c05ec561017b1b4c05ec771017b1a2405ec55d119d02ee07580bb8dde02ee2e880bb875a152a020c46f008102c621580b195aa02c606f80b181ca02c605580b180f602c603e87068083010410d40ab81be02ae07280ab885602ae56a80ab8e8a0c72051c7910b09024e24080939ebe024e79b87ba804b189c012c0b1004b29d4012c02501272804049c6150127024c56b4025850e0096058802594f6009601280a39582028e3618ac6804b2b1c012c02501471294051c4250e9d01e65618079863a0432012c079004b02c4012c455004b180c012cac9004b0094051c48f01471b54051c08901472b5c051c65701470dac23c40258162009622a80258176009601280a395ae028e1d180a38a221392012c0bb004b02c4012ca75004b2b0c012ca7b004b1d0c012c079004b1154012c603004b189c012c9f7004b0094051c17d014706d4051c75b014702ac051cacb0147028c05ec7a5017b137c05ec1c5017b094405ec0e5017b028405ec87b017b02f4061c34904ad02ae31380ab816202ae53a80ab959202ae53d80ab8e8602ae11780ab94fe02ae22a80ab80f202aa012c0b1004b27f4012c9ef004b02ec012c079004b031c012cad5004b29d4012ca7b004b2b24012c72f004b1d0c012c22f004b1154012c603004b29fc012c627004b0094061c75b01870abc061c0c301932b2c055c4fd01570994055c0e1015702ac064c3b11385030e15780c38146030e3ae80c389be030e44685c8804b02ec012c0b1004b2b0c012ca7b004b1cbc012c0cd004b01e4012c455004b180c012c68b004b030c012cacb004b0544012c5a9004b)) (q (ReplayFast.packedGroup 6 0x16e210805b8c16016e205805b9b2a016e34f805b8876016e4e6805b9b22016e34d852880432b74010cabb0043008402dcac300b72b1c02dc29f00b724f402dc2af00b709fc2dc4021804a00865618021959200860be80218d16008602d802181ca008601080fd959603f637480fd810203f624980fd8bf203f62f1831a80b7001c02dcad500b7170c1cb405189b621a2015c0e710d5001e56180079b12001e68280078f66001e003802b9c0200ae01580519b960146028805b9592016e08b805b8a92016e2d4805b8216016e565805b819a016e074805b8ff2016e3bd805b8b5a016e31a805b8a7a016e25d84d8800f2b1c003c051000f001c02dcad700b701ac02dc06100b701a402dc11700b716a402dc0cd00b703f402dcabd00b70d5c02d40fd95ba03f607e829b8a7a229a07ec62701fb1aa407ec22301fb0f3407ec2c101fb2a0407ec72f01fb115407ec3df01fb10ac07ec579099d00ae62c802b836200ae209802b8bb600ae1c4802b92d200ae6cc802b9a5600ae035802b80ce00ae034802b80be00ae564802b800e00ae56b802b805603f677f80fd8d6603f634580fd886603f600880fd827603f61b780fd9a1e03f669380fd881603f66ca80fd8d3e03f635780fd8d6e03f621080fd8d6203f635180fd80c203f617d80fd9caa03f63b080fd958203f62ae80fd958e03f602880fd9d1603f656e80fd9ebe03f608b80fd8a9203f608480fd832203f608580fd8a3a03f656580fd9b4203f606680fd819e03f607480fd8c2203f634b80fd8e0603f648580fd8d4e03f669b80fd882a03f614d80fd93b203f627b80fd885e03f61b680fd82b603f61f280fd83ea03f61c780fd9d0a03f607e82ab9d020aae36282ab93ba0aae50a82ab887a0aae20d82ab9e0a0aae2b082ab87520aae15582c9804a0b2640382c982ae0b22015cac700570144015c00700572b5c015c117005716a4015c5490057042c015c0cd00572b2c015c0e9005700ac167c807059f2b74167c025059f2acc167c6a9059f055c164cacb059310ac164c5e30593252c164c31b124900ae2ae802b80560b2600382c995ae0aae56e82ab9ebe0aae01282ab83220aae22b82ab82e20aae29e82ab88561d3a0c8c0251edd00e67798039877e3bc2015c1910057241c015c42100573164015c1b10057104c015c5db00570e24015c96900573664015c6b100571a8c015cd2b00572b1c015c05100572b24015c00700572b5c015c0610057017c015c067005701a4015c2fb00570aac015c0e5005700ac01cc0390593039c164cda1059333bc164c69d059311a4164c6af0593102c164c6b705933654164ce5505931a5c164c76105931a9c164c9d905930b24167c13b059f1c3c167c9e9059f3644167c691059f1a94167c9bf059f0f94167c443059f397c167c3e7059f045c2e742c980a20b2620082c9822e173a0c8c421032331640c8c1b10323104c0c8c5db03230e240c8c969032336640c8c6b103231a8c0c8cd2b03232b1c0c8cac90323001c0c8ce8b03232b5c0c8c0610323017c0c8c067032301a40c8c2fb032301ac0c8c03d03230dbc0c8cd0f0323349c0c8c40b032336540c8c69f03231abc0c8c6b7032339540c8c76103230644164cd370593136c164c6dd05930aac164c0e5059300e4164cacb05933684164ccef05931a5c164c70f05931a9c164c62b05932764164c4090593056c164ce5105933644164c69105931a94164c9bf059310fc164c9e305930f94164c89505931944164c44305931044164ce5f0593101c164c0110593179c164c56f0593073c164c1d9059328a41bc42ab80a20aae08b810a832331640c8c1b10323104c0c8c5db03230e240c8c969032336640c8cd2b032300f40c8c36f0323343c0c8cd270323102c0c8cd9503231a7c0c8c6af03231adc0c8c42103231ac40c8c6a3032301840c8c05f0323019c0c8c06903230bec0c8ce5503231d840c8cac703232b240c8c00703232b5c0c8c4f70323029c0c8c43703231a940c8c9d9032326fc0c8c15b032339440c8c9e303230f940c8c6510323110c0c8ce5f03230f9c0c8c1910557045c2e1419181ca064601c81919b4206466778190836330f40d8c0e9187d045e08b81b198b206c656381b182fa06c60c581b1848a06c2143cd0501a109160128adc836338040d8cd89036310840d8cac90363001c0d8ce8b03632b5c0d8c0610363017c0d8c067036301a40d8c2fb036301ac0d8cf6f03632acc0d8cabd03632aec0d8c6a903632b740d8cf5f0363115c0d8ceff036310cc0d8c55d03630d5c0d8c42b036323e40d8c011036325dc0d8c74f0363135c0d8c8d1036314840d8c4350363144c0d8c51f03632b2c0d8cda10363176c0d8c3f1036318440d8c5510363044c0d8ccf90363242c0d8c56b036305fc0d8c70f036334b40d8c40f036336640d8c69d036310ec0d8c6a3036306c4122c225048b1d64122cd05048b2304122c60b048b372c122c40b048b1ecc122c9e9048b1abc122cd95048b3644122c6b7048b1a5c122c691048b3954122c6a7048b1a94122c761048b2764122c9bf048b056c122ce51048b10fc122c9e3048b09f4122c781048b1944122c30f048b101c20841b1822606c66d081b1897606c621581b1959206c616e81b186ae06c600381b195ae06c635481b19b1206c674581b180c2) (q (ReplayFast.packedGroup 6 0x31e21080c788d2031e20580c79b2a031e34f80c78876031e6e580c78d5e031e35d80c780d6031e03380c780d2031e02f80c795aa031e01080c78322031e7af80c788ae031e04f80c79dfe031e00d80c78186031e00880c78276031e38780c793d2031e6c880c78d36031e35380c786ee031e3b280c79582031e3d980c78c3e031e3b880c795ae031e74580c782f2031e06380c9916603260c580c985ca032626d80c98ed6032670080c9900a032669b80c993b20326064841c818f1574063ceff018f2b0c063c1b1018f3164063c021018f001c063cad5018f0184063c05f018f01a4063c0f3018f173c063cda1018f241c063c575018f1a44063c407018f0524063c6a5018f1044063ce75018f0dcc063c36d10a1030e6c480c398b2030e20980c38bb6030e2a880c38c22030e67c80c39a0a030e68780c39a5a030e20780c39b32030e21080c388d2030e20580c39b2a030e34f80c38876030e6e580c38d5e030e35d80c38aba030e56180c39dfe030e56480c38d86030e2b780c38bce030e37180c38852030e0ec80c39452030e26280c3920a030e46480c39b42030e30680c38e3e030e34b80c3844a030e26d80c38f62030e35380c39a6e030e1bb80c38eca030e17280c38b42030e2d880c39c02030e56b80c39d16030a00dc55d00372b0c00dcd890037316400dc1b10037104c00dc5db0037154400dc611003733e400dcd050037343c00dcd2d0037103c00dcd990037108400dc4690037102c00dcd9500371a7c00dc43b00372b2400dc0070037397400dcad50037009c00dc01b018f012c063ce43018f2b04063c401018f1b0c063c6ed018f04ec063c4c5018f2414063cdcb018f1c3c063cda1018f1834063c7b3018f1abc063c9e9018f1a5c063c4db018f18ac063c6bb018f3644063c6a7018f34dc063c405018f1d8c063c4ab018f0ddc063c411018f1a942f7409f8042027e56e809f958e027e564809f9586027e003809f95aa027e345809f81c6027e04f80c78096031e56080c787ce031e37180c795ae031e22980c78bae031e3ad80c784fe031e14c85b8813f2b7404fc191013f3d7c04fc021013f115c04fcac7013f2b2404fc0c7013f1b7404fc6e3013f34dc04fcac1013f045c04fc09f02d71a2c0b5c94f02d734dc0b5c11702d7038c0b5c87501bd045e34581178556176204fcadd013f362404fcc59013f2b0c04fc1b1013f104c04fc5db013f154404fcac7013f184404fccf9013f341404fcd0f013f34b404fc40f013f366404fc469013f102c04fcd95013f1a7c04fcac9013f1b7404fcd37013f273404fcd91013f1a6c04fc439013f372c04fc6a7013f0ddc04fc06b013f019c04fc069013f017c04fc6e3013f004404fc13b013f1ecc04fc4ab013f1a9404fc373013f056c04fc007013f397404fc421013f10ec04fc6bb013f1d9404fc70f013f2b0404fc589013f038c04fc68b013f2b5404fc355013f17c404fc5c5013f114c04fc445013f113404fc53d013f28ac04fcad7013f242404fc179013f235404fc16b013f003c04fc4d9013f131404fc905013f037c04fc035013f00cc04fc4bb013f368404fce01013f1b2404fc463013f031404fc0cf013f227404fc399013f26fc04fc803013f1c5c04fc09f022f0f4408bc289022f07d408bc3e500e1031e56e80c78322031e7af80c78042031e22b80c78536031a07ec6290be1031e00380c795aa031e40b80c795ba031e56380c7822e031e69b80c78d32031e07180c78d16031e01080c79592031e43a80c78556031e2cc80c78ada031e31180c78e5e031e04580c781fa031e51580c7920a031e21280c7818e0b2638f82c988f20b260ea82c9840a0b262b782c980460b262f48ac085572b0c155cd8905573164155c1b10557104c155c5db05571544155cac705571844155ccf905573414155cd0f055734b4155c40f05573664155c421055711a4155c40b05573654155c69f055710ec155c9cd05573644155c69b055710e4155c6bb05572b24155c00705573974155c06b0557019c155c0610557017c155c06905910a6e56e829b9b120a6e62c829b95860a6e0d8829b88260a6e2ed829b8aa20a6e563829b8c220a6e67c829b9a0a0a6e687829b9a5a0a6e207829b9b320a6e210829b88d20a6e205829b9b2a0a6e34f829b88760a6e003829b822e0a6e69b829b939a0a6e6c8829b8d360a6e21c829b8d760a6e345829b83220a6e7af829b80420a6e22b829b95920a6e72e829b80d60a6e033829b80c20a6e02f829b80d20a6e14d82ab90ea0aae15582c9819a0b262f382c9821a0b262d482c980f20b2600882c980760b260c582c99b420b2609d82c99c860b2670082c9929e0b2634882c9888e0b2638782c98ec60b2635b82c993b20b261cc82c99b960b2635282c982b60b2672882c988320b264df82c9871e0b2673482c983ea0b2674282c99d020b2634782c9889e05462248151870e0542155c71505571a64155c0e305571a2c155cac905571664155c56d0557188c155c72f055703f4155c7b1055728ac155c42505571d6c155c27f0557031c0ea429b95860a6e345829b88c60a6e41d829b855e0a6e13f85b8822f1a2c08bcac3022f052c08bc615022f0abc08bc27f0b7103f63a780fd8bc603f63c280fd89c203f62e283de81cb2b24072c02501cb16b4072c0f10aa5) (ReplayFast.packedGroup 6 0x1462038051882201462178051937e0146729805193c6014621f805180a2130a08bcd05022f0e2408bcd2d022f362408bcac9022f098c08bc2e100a334dc028c89500a1042e0c585a081fb1c3c17040f7957a006e563801b95ba006e561801b803603de56580f780c203de03480f780be03de03580f7863a03de26280f78d8603de56080f7809603de2e180f7821a03de17280f7819a0992074cac101d3022401940e78ee2027a070c68d158d006e00d8adc8193104c064c5db019333e4064cd0f019334b4064c40f019311a4064c40b0193366c064cd9501931a7c064c9cd01933644064c69b019310e4064c6b701933954064ce6d01930e3c064c0c301931a44064c9d901930a5c3b640c78c222b1a061c4130187176c061ccf9018711a4061cd0f018734b4061c4470187102c4b640278e1e0e6200dc0c30037031c00dc75b003705f400dcac30037006c013c0e7004f042c013c0270621031e56180c78036031e07380c7818e03260be80c9821603260138310818f006c063c0c70193145c25b40c7958e031e56180c78a2a031e11180c78036031e07380c78b8a031e2c180c79582031e13f80c780960492061cac30187030c063c223018f2084063c8b30b41030e3fc80c39b96030e6c480c38842030e62c80c39586030e0d880c38826030e2ed80c38aa2030e3d980c392d2030e6cc80c38d62030e70080c38d46030e69580c38036030e40380c3896e030e40180c3900a030e15780c381ce030e08180c381ee030e00380c39cba030e56380c39a0a030e30880c388d2030e20580c39b2a030e34f80c38d5e030e35b80c38eca030e06380c38622030e30080c3860a030e3d380c3927e030e72280c389e2030e72a80c39cda030e06180c982fa03260c180c982ce03261c084dc81873bfc061cc5901872b0c061c1b1018711a4061ce010187372c061cd8901870094061c46301871854061cd3701872734061cd9101871a6c061c6a701872764061c0c301932a1c064c26b01931fc4064c48107e1030e6c480c39592030e0c880c3898a030e7af80c39b42030a063c01b018f2b0c063c0e7018f0c44063c0c70193009c08540c78d32031e00d80c7900e031e25b80c787c2031e49f80c78a2e0382061ce0101873164061c615018734dc061cac3018706c4061c46901872734061cd9101871a44061c297018726fc061ce5301871ecc061c61f01871dc4061c55d01870084061c4570187001c061c0c3018f2614063c9e3018f1afc063c4a9018f07cc1cc40c3871e030e30f80c38ee2030e01080c388ae030e70080c398b2030e56180c38362030e23480c3800e030e72e80c395aa030e03580c380ce030e02f80c380d2030e23180c38c2a030e3ba80c39a6e030e4e680c39b22030e34880c3852e030e4df80c387ca030e72980c3828e030e4f180c38c0a030e26180c38186031e00880c78bce19e2061cac3018706c4061cc59018701ac061c0670187017c061c06901871634061c593018707b4061c01101873a34061ce770187130c061c1f50735027e77f809f9e82027e344809f8ab6027e1b8809f8c76027e56b809f9d16027e1bd809f8f361ad201dcac900770f9c01dcad70077114c01dc34f0077132c01dc49d0a59006e561801b803600ee403803b8076027e071809f8d92027e17285a08077006c01dc80700772b1c01dcac900772b0c01dc00700772b5401dc2e5007700ec04fc04b013f2b0404fc3e7013f1b0c04fcad7013f145c04fc527099500ee56e803b804200ee561803b804a00ee563803b803600ee403803b85ca00ee137803b8aba00ee77f803b8ab600ee6c4803b98b200ee0d8803b882600ee2ed803b8aa200ee308803b99f200ee682803b9a1e00ee696803b881e00ee6cc803b884200ee234803b881600ee6ca803b8d3e00ee21d803b9ebe00ee564803b832200ee7a0803b800e00ee72e803b95aa00ee030803b80be00ee034803b8b6200ee085803b81e600ee56b803b9d1600ee01d809f81d2027e6d0809f87ce027e721809f85ea027e34b809f8b9e027e21c809f920e027e2ba809f8d76027e01e809f8292027e3b1809f8e1e027e73a809f8ece027e04f80c39b96030e4f480c38d4e030e6c880c386ee030e34880c39caa030e35280c39cda030e1b980c39d06030e72880c38d8a030e73480c39cfe030e50a80c38da2030e78180c38ac2030e47280c38ee2030e34480c38c76030e1bd80c39206030e78080c3887a030e4ee80c39cf6030e73280c39c9a030e4df80c39c02030e11185a0813f0ecc04fc77b013f0c2432b401b8042006e56e801b958e006e7af801b804a006e564801b8322006e561801b80c2006e02f801b80d2006e22b801b813e006e77f801b8036030e06180c78ff2031e3bd80c785ca031e13780c78b62031e08580c781e6031e2d480c795ae031e07480c78bee031e2c880c783c608aa061cadd01872b1c061c19101873d7c061c0210187115c061c09f01873bfc061c01b01872b0c061c1b10187001c061ce5d01872b54061c0c3018f2b04063c0c70193114c064c5b101930224064c34f01930b34064c8b301931274064c4db01f9031e00380c79cba031e56e80c79b12031e62c80c79586031e0d880c78826031e2ed80c78aa2031e56380c78c22031e67c80c79a0a031e68780c79a5a031e20780c79b32)))) (q (q (ReplayFast.packedGroup 6 0xae07b802b9dfe00ae6c4802b879a00ae3a0802b9a6e00ae015803187d600c6248803189ae00c656580319b4200c63bd80319b9600c63d9803184c600c609d8c5880572b1c015c0cd0057006c015c3cd005734dc015c7410057001c015cad500572b5c015c17900571aa4015c00f00573414015c22300573804015c22500572b74015c1b100573dbc015cf5f00572acc015c61f00571dc4015c55d005703dc015ceff00573624015ce5d00570d54015c17d00570e9c015c0fb0057169c015c67900571f54015c07700570994015cc59005708a4015c5930057031c015c80300571814181400d95820036025800d801e0036112800d95ba0036563800d81ee0036564800d800e003656a800d869e0036258800d8112003601f800d806e0036746800d84860036028800d88ea0036018800d805600360c2800d801a02a61f880a9864e03a2028cadd00a30084028c00700a32b54028c06b00a30184028c05f00a301a4028c58900a306a4028c62900a31cbc028c81700a325dc028c0cd00a31e44028c07900a3002440d403f958200fe044803f95ba00fe010803f869e00fe07b803f896200fe564803f800e00fe56a803f945200fe262803f959600fe01f8051806201462c48051835201463148051903201464fd897680632b04018c04b006311d4018c03100a300ac006403f8ba200fe25b8516806f2b0401bc089006f006c01bcab3006f2b7401bc34f006f03dc01bc4b1006f012c01bc00f006f089401bcac9006f014401bc475006f00ac01bc00d006f03a401bc035006f0bac01bc0cd006f061401bc5d1006f1d0401bc4cb006f0c4401bc4b7006f08bc01bc1b9006f00fc01bc37f006f07140d3400d801a00de01b80a986220cfa028c02100a30d3c028c00f00a33414028c06b00a3019c028c06900a3017c028c01100a310d4028c5db00a30e24028cac100a3012c028c22300a33804028c22500a3006c028cadd00a306c4028cab300a31574028cf5f00a33dbc028c45700a32b1c028c0f700a33bfc028cd8900a31084028c00700a33974028cad500a30184028c58900a306ac028c1a900a318a4028c0a900a307ac028c72f00a31d0c028c81700a325dc028cd1d00a334dc028cc5900a30334028c1f700a31e44028cd2b00a325a4028c4cd00a304ec028c07900a30c7c028cd9900a33654028c36f00a3029c028cacb00a31a74028cd0f00a310e4028c0c700a310ec08e400f8036003e56e800f958e003e07b800f8042003e028800f8fe2003e354800f94e2003e56b800f8d86003e229800f869e003e4e8800f9582003e24e800f87e2003e025800f8c52003e16a800f830a003e007803080a306c4028c01b00a30084028cadd00a32b1c028c0f700a33bfc028c00700a33974028cad500a30144079c58301e71314079cacb01e73684079c0c701e7042c079ce0101e7045c079c0f318b1045e2c1811794de045e56481178bce045e0ab81178dc6045e2b7811795ae045e0bc8117852a045e2cf81179082045e33f81179052045e0a0873681e73624079c42101e71bb4079cdcb01e71d7c079c6a301e73414079c38501e71ecc079c96901e73664079c69d01e71abc079c6b701e71d94079cac901e7160c079ca2b01e71b8c079c5e701e73dbc079cf5f01e72acc079c61f01e71dc4079c55d01e72b74079c45301e7276c079c5cd01e710b4079c6f501e71834079c4db01e720a4079c77501e734dc079c67901e71a14079c0c901e70794079c85d01e71814079c6430ac9014600d805195ba01460d88051956601462ae80519ebe01467b780518042014622b8051958e014607b80519dfe01466c4805180d60146033805180be014603480519582014600880518096014602880f388a603ce1a780f393a203ce04480f3896203ce24e80f38aae03ce31480f3836603ce50480f3801e03ce23a80f3806203ce06680f3830a03ce06280f38ba203ce26580f3828603ce25b80f3831603ce34280f38a2e03ce70080f398b203ce32480f3879a03ce3a080f3833203ce69b80f38fce068a028c06b00a3019c028c06900a3017c028c01100a32b04028cad700a3045c028c05101e72b2c07940518036014656b805180d60146033805180d2014602f80518022014608b8051958e01460038051804201465608051836201462ae805181ee014677f8051818e014602881259b4203ce00d80f395ba03ce55980f3898a03ce02380f3897203ce02580f381ee03ce03580f380c203ce02f80f380d203ce03c80f381e604960668125830a04960be81258e16049633c81258f0a049614283de80a32b24028cad500a32b5c028c24300a33a2c028cf5f00a33dbc028cab300a3115c028ce5d00a3316402841178036045e5648117958e045e003811795aa045e56b81178486045e74581178362045e7b781179ebe045e55981178aba045e010811788ae045e07b81179dfe045e72e811789ae045e56581179b42045e063811798b201466c480519a0a014621a80518bb601461c4805199f2014668780519a5a014620780519b32014621080518d3a014621d805188d2014620580519b2a014634b80518872014635d8051827601463878051959201463d98051821601464f480519c0201466c880518d6e014634880518eca014621b805193b201460ad8051822e01466e580518caa) (ReplayFast.packedGroup 6 0x29612180a5959602966d080a598b2029630880a58062029667c80a59a6e029668780a58c8e029669680a59b32029602d80a58e1e02962b580a5807a0296052801080173414005cac700172b3c005cd890017031c005ceff001702a4005cf6f001700e4005c90700170414005c0f900173804005c22500170fdc005c46300170b34005c2c700172b0c005cc5900170f6c005c3eb0017132c005c7f100172b5c005ce8b001703bc005c10f00170b04005c939001715ec005c31b0017128c005c353001734dc005c1d7001703a4005c35700171514005c7ff00172b54005ce5d00172b2c005cdcb00172184005c0ed00171ecc005c00b01e73d7c39940ef818e03be56780ef959203be16680ef844a03be23180ef87b603be0a780ef858e03be1fb80ef958e03be08280ef81f203be56e80ef80ae03be09480ef845e03be21480ef958203be07780f3959603ce40380e881df1b3428b40e98c02057a063c0e3159d02a61228ace80f32b3c03ccac900f31b7403cc61500f305f403cc4db00f3018403cc079015302a4063c54110fd02a621685e280f32b0403cc58300f314f403cc42d0e9d019e56780678d16118a030c05f00c32b2c030c42d09ad017e682805f8c22017e1c2805f80ba017e2ed805f99f2017e687805f9a5a017e207805f8c9a017e62c805f9586017e183805f80be018637880618e0a018637c80618dea01867b780619ebe018638a80618e22018621680619b1201866cc806180c2019e56780679c02019e2a2806780ce01e655e8079957601e677f807988ae01e62ae807989ae01e66d080798d3a01e621d80798d4601e64828079878e01e60e7807989ea01e63a18079958201e66e580798f6201e63db807988b201e63d980798d5e01e63ac8079987e01e66ca80798d6e01e633f80798d0601e60c180798ce201e633180798d2e01e654180798eae01e663980798d4e01e619d8079807a01e64ec80798de601e638780799cae01e672f8079837e01e63b0807995ae01e674580798f360b82035c34f00d7114c077406983de09da033c06100cf0c1c033c05f00cf1bc4033c70500cf1c54033c71100cf0fdc033c46300cf1ec4033c62300cf1d0c033c67100cf19cc033c2f300cf1d5c033c83515090186561866680bf2b0c02fcadd00bf009402fcacf00bf0a34196404b8c2207fa01fc13b007f00f401fc833002100ae093833080431aac480401b852a2b5a007cd05001f0894007c4db001f1274007c499001f34dc007c45d001f1e44007ca0906d100360668110800f0914003cac3000f006c003cadd000f2b1c003c0f7000f2b24003c021000f001c006cad5001b003c006c225001b2cdc006c00d0057179c015c6e30057160c015c42900571834015c5ab0057205c015ca7100571314015c42d00571374015cacb0057045c015c7b100570d3c015c3a701dd0036560800d80960036015800d801a00fe035803f80c200fe02f803f80d200fe5658078801b00ac006cac1001b012c006c06b001b0184006c05f001b01a4006c00d007f368403c400d80420036007800d84460036700800d803600366c4800d9a0a0036035800d80ce0036034800d80be0036008800d886a00362ed800d87120036003800d95aa0036564800d958e0036112800d801a00fe56b803f848600fe354803f806200fe69b803f8c8e00fe6cc803f884200fe063803f99f200fe687803f9a5a00fe266803f9b2a00fe34f803f887600fe351803f9d1600fe0d8803f9ede00fe7af803f956600fe30f803f8ee200fe2ae803f88ae00fe07b803f9dfe00fe72e803f8d2e00fe21c803f8d6e00fe3b2803f807e02a63d580a998b202a60e180a98192014644a819e807f001c01fce5d007f008401fc00f007f088c01fce01007f006c01fcd89007f341401fc06b007f019c01fc069007f017c01fc011007f10d401fc5db007f0e2401fcad5007f2b2401fcac7007f089401fc00d007f2b5c01fc243007f1aa401fc031007f34dc01fc647007f366401fc421007f031c01fccf9007f343c01fcd2d007f133401fcd95007f1a7c01fc43b007f1a8c01fc697007f10e401fc6b7007f1d9401fce8b007f06c401fcf6f007f3d7c01fcab3007f187c01fc771007f157401fc457007f03dc01fceff007f00dc62c402b801a00ae56b802b8d5200ae00d802b959200ae563802b800e00ae56a802b848600ae745802b804200ae007802b9a0a00ae035802b80ce00ae034802b80be00ae008802b886a00ae2ed802b871200ae111802b9c0200ae112802b95ba00ae0d8802b9ede00ae7af802b956600ae30f802b8ee200ae2ae802b88ae00ae07b802b9dfe00ae6c4802b884200ae72e802b805600fe262803f959600fe6d0803f818e00fe67c803f9a1e00fe696803f881e00fe6cc803f8d3a00fe21d803f8d4600fe018803f9a6e00fe266803f9b2a00fe34b803f887200fe35b803f8eca00fe62c80379a0a00de0e18037819200de44a803790c200de3e2885680632b5c018c86900631b74018c5a5023d00ae560802b803600ae559802b830a00ae066802b801a00ae56b802b959200ae563802b800e00ae56a802b848600ae745802b80d600ae033802b80d200ae02f802b802200ae21a802b8bb600ae010802b801e00ae682802b844600ae700802b836200ae2ae802b9ebe00ae7b7802b88ae)) (q (ReplayFast.packedGroup 6 0xc4054cc59015334dc054c0a501530c3c054c55301532174064403f95aa00fe567803f95ae00fe745803f9cba00fe700803f9b1200fe682803f886a00fe2ed803f871200fe4b4803f9b3200fe210803f8d3a00fe21d803f8d4600fe695803f8c2200fe67c803f9a1e00fe693803f881600fe6ca803f8d2e00fe21c803f8d6e00fe3b2803f832200fe22b803f8c3e00fe3b8803f8aba00fe77f803f959200fe0ab803f806200fe69b803f98b200fe052803f861e00fe01b803f807e02a62d680a99b96098a052c435014b176c052ccf9014b343c052ce01014b14fc052c781014b15ac052c70f136101ce56580738c2201ce5678073959201ce112807395aa01ce3068073958201ce03a80739a0a01ce10f8073844e01ce2ae80739dfe01ce003807386e201ce1ce8073863201ce0098073921601ce2b580738e1e01ce03980a59a6e02960f580a58dba02962af803480e73974039ce0100e73624039cd1d00e710d4039c5db00e70e24039c96900e73664039c42100e73684039c69d00e710ec039c6a300e734ac039cacb00e71844039ccf900e7343c039cd2700e7102c039cd9500e71a5c039c43900e71adc039c76500e726c4039c13100e73a34039c32500e501ae567806b813601ae59b806b958e01ae564806b81c601ae112806b819a01ae052806b8b0601ae2d5806b898a01ae565806b80d602a621680a9885602a63068ad480d72aec035c5f900d71374035c06b01531d4c054c11715a9029656080a59586029656780a58136029655980a581c6029600580a5818a029606780a58ba202960c280a5919a029625b80a5890a029629780a58a6e2cf204dcacf01372b0c04dc22501372b2404dc3f701370b1c04dc2cd01372b1c04dc0e30137009404dc00b0137001c04dc2270137087c04dc5f90137029404dcac1013702a404dca8701370c6c04dc5a301372a7404dc15f01370f0404dc9310137061404dc0c70137026c068cacb01a312e4068ca1101a3248c068c53501a3044c068c48507d1026e560809b80ea026e012809b8b46026e18d809b821e026e564809b858e026e166809b844a026e3fc809b8396026e04d80d18dca034625780d081372b2404dc22501371d0c04dc22f01371ec404dc38b013704a404dc7230137205c04dc1e90137026c56a40d1958603462e780d18212034649588a4818f2b0c063c225018f10b4063c483018f14d4063c4b9018f2b2c063c5cf018f163c063c321114902a656780a9958e02a656480a9844a02a623180a987ee02a605280a9958202a668280a981c602a616680a9843e02a611380a98aba02a634180a98cfe02a656180a99dfe02a66c480a9884202a60c880a9800e02a670080a9898a02a67af80a9959602a66d080a9900e02a602e80a98ff202a640180a98c2202a630f80a98bb602a66e580a9870a02a63b880a999f202a63d980a98ebe02a668780a992d202a669580a98d4602a669380a988b202a66cc80a99b2a02a634e80a98d2e02a635780a98d4e02a635b80a993b202a60ad80a99cae02a63b080a9871e02a605480c78922031e21580c7892a031e1f580c795aa031e72e80c79262031e0c280c786b2031e30280c7828e031e4df80c78d4a031e34880c79b22031e4e680c79a6e031e36e858e815314f426a40a59592029611280a58bce02962c180a5885202962d580a5898a029656580a58e7a029621684d480d304c409440578582015e56b80579586015e54080578636015e4fa80578f7e015e413805786c6015e45280578b12015e0888057806a015e23a8402801713bc005c3bd0017031c005c00b00af034402bca6f00af29c402bc05700d30fac034c4cb00d3247c034c0a500d30d741034057959e015e05480578016015e55d80579566015e7b780579ebe015e22b805795ba015e48380578ef2015e2ed80579a0a015e1c48057958e015e6c480578842015e06380579dfe015e7008057844a015e0be80578372015e3ac80578a66015e298805780ae01a625c8069890a01a66e58069959601a66d0806987e201a63d980698ebe01a63088069829e01a64b480699a5601a6351806999f201a66cc80699a1e01a634e806988b201a669380698d5e01a66ca80698d6e01a634b80698d4e01a64ec80699cae01a63b0806984fa01a64df80698d4a01a634880699b2201a64e680699a6e01a60ef806881a32b3c068c0a901a3002c068cabb01a32acc068cf6f01a33d7c068c45701a3087c068c22701a32b74068cd0501a32b1c068cac901a33624068c0c701a33bfc068c90701a31de4068c5db01a300e4068ce0101a30894068c6c301a30294068c17d01a306e4068c75901a314cc068c53101a3015c068c4b901a31214068c46d01a3372c068cacb01a33684068c4b101a30fc4068c7b301a31844068cad701a33a2c068c14f01a304a4068c22f01a31d0c068c74101a32b0c068cc5901a31b74068c6e501a317b4068cd3701a1029656780a58152029600580a59576029655980a59ede02967af80a588ae029610f80a5844e029648380a58ef202962ed80a59a0a02961c480a5958e029656480a59b12029606380a59dfe029601c80a59c02029611280a587d6029626580a587de02960af80a58bf2029648f80a5890a02961a480a595ae029674580a58292029656a80a59cba02961af80a59cea) (q (ReplayFast.packedGroup 6 0x3d7c01bc457006f187c01bc771006f087c01bc227006f2cdc01bc0e3006f157401bcac7006f3bfc01bc025006f002c01bc007006f2b2c01bc4b9006f00dc02dc42d00b710ac02dc48300b72b5402dc52f00b714d402dc60d00b70f2402dc3c500b724c402dcac100b7004402dc0a100b701d402dc43500b7347402dc5db00b701ac02dc53d00b7016c04ec0cd013b2b0c04ecc59013b01cc04ec09d015334dc054c1eb01531b74054c1ad0153034c054c11b0c9d027672e809d9c0202766c4809d886a02762ed809d871202764b4809d9b320276210809d9b46027634e809d88760276351809d9a560276565809d81da027609d809d86de0276687809d9a4e0276205809d9b2a027634b809d8872027635b809d8eca027656a809d959e0276564809d800e0276223809d89ee02764ec809d82b602761c7809d843202761b4809d885e02766e5809d937e0276474809d8bba02761d2809d8d520276121809d847a0d4a039cc7300e731c409a406b8972136202dcac900b710b402dc0e100b7055c02dc0a100b7347402dc42b00b72b5402dc60d00b72b0402dc07500b7109402dcacb00b712e402dcda300b7341402dc55d00b7362402dce0100b714f402dc78500b70f1c02dc74100b7162402dcd3700b7094402dc20100b71fb402dc8fd00b71c7402dc47700b724d402dc00900b72b0c02dc79100b70614028c015006900de01b8aca807f04d4094401380262b0a01bc4b90b7d004e0098037856600de04d8037959e00de0128037958e00de5598037957600de30f8037832200de7af80378ee200de01f803789ae00de0098037959200de0718037879200de48f8037844e00de0038037843e00de0318037828a00de56b8037844a00de2fc8037959600de56a8037848600de01880379a6e00de00580379b4200de0ae803787d600de2428037822e00de02d803789ba00de25d803780d600de25b803780a200de0838037896a00de59b803782be00de7008037959e00de6c480379a0a00de3088037870a00de564803795aa00de56b8037848600de01880379a6e00de32380379b3200de21080378d3a00de21d80378d4600de1f380379cba00de7458037832200de22b80378c3e00de3b880378aba00de77f80378f6600de27680379a5600de3b98037899a00de20680379b2a00de1a280378d2e00de00e8037887200de35b80378eca00de052803798b200de187803680d72b54035cac900d7090c035cacf00d7038c035c3c900d73684035cacb00d717e4035cd0500d71574035ceff00d73624035ce0100d71eac035c2b300d7057c035c4f100d72a0c035c9ef00d71ecc035c4af00d717d4035cdcb00d711dc035c05d0bb50146028833e80b7044c02dc05100b70cfc02dc4b700b714bc159405181ae01461598051825a05b2009cacf0027026c009cabb0027038c009cb37002700fc009c9e5002701ac009c21f0027089c009cac70027002c009c00700272b84009c05100270d5c009c75300270aec009c8db00271284009c4dd002714f4009c11300271b0c009c33f00272b04009c01300b701d402dc629116d014656780518136014655d80519a0a014656380519566014601f805189ae014656580518c2201461c280519b420146564805181c6014659b805193ca01462fc8051832201467af805188ae014630f80518ee2014610f8051844e01462ae80519dfe01466c480518842014600580519c020146112805195aa014672e805198b2014602e80518bb6014667c80519a1e01466968051881e01466cc80518d3a014621d80518d46014602d8051869e014656b80519d16014608b80518486014600880518062014669b8051899a01466ca80518d2e014621c80518d6e01463b28051814a01461878051806e01460648051838601463d5805080b72b3c02dcd8900b7026c02dcabb00b7341402dcac700b72acc02dc03f00b7135c02dcacb00b7184402dc38500b7017402dc5db00b733e402dcd0f00b734b402dc40f00b7366402dcc5900b7397402dc21f00b7038c02dcb3700b7279402dc22700b7001c02dcae100b7368402dc06b00b7064402dcf5f00b7115c02dc55d00b73bfc02dc02500b7002c02dce0100b70fa402dc3eb00b7236c02dc4a100b714ac02dc51b00b7063c02dc53d00b7044c02dc6c300b71f8c02dc90b00b70cfc02dcac100b7004402dc38300b701d402dc62900b7004c02dc02f00b7060402dc19700b70c9c02dc31900b70c8c02dc55700b73a3402dc05b00e7071c039c54300e734dc039c09d00e707bc039c89704f500fe035803f959e00fe071803f813600fe55d803f8bf200fe10f803f844e00fe7af803f956600fe563803f801600fe003803f885a00fe248803f885600fe1f4803f87d600fe46d803f879200fe1e2803f926200fe050803f807e01ce02380738226284201fcacf007f362401fcd1d007f341401fcac9007f089401fcad5007f183401fc21f007f089c01fc011007f10d401fc5db007f0e2401fc969007f366401fcd2b007f397401fc191007f115c01fc61f007f1dc401fc0e3007f157401fceff007f108401fce01007f2b2c01fcda1007f184401fc69d007f33e401fc43b007f343c01fc6a3007f349c01fc40b007f365401fc697007f10e401fc6b7007f1d9401fc073007f2b5c01fce8b007f00fc054c2430153) (ReplayFast.packedGroup 6 0x10e56480439586010e2bd804395ae010e2798043958e010e03c80438abe16c201bc223002100563968015931e2b2a009c89d0c3500460008adc80172b74000cacf00033624000c42100032b24000c1910003001c000ce0100030894000c0250003038c000ceff00032b1c000c09b00032acc000cabb0003187c000cf5f00031574000cb370003089c000c21f00031dc4000c45700033414000c013000305f4000c1b900031d64000c03700031844000c7f90003200c000c80500030e14000cdcb00031ecc000c969000334ac000cd9900031ac4000c6a300030054000c0110003002c000cd3700031334000cd9500031a7c000c6af00031adc000c019000301b4000c001008711b4021c9e500870d24021c52f008714c4021c42d00871094021c42b00870fc4021c4b9008713c4021c2c300872b54021ce5d00871fc4021cda100870d94021c60d00871d94021c69700870074021c6a7008710d4021c9d90087176c021c15b008733e4021c38f0087343c021cd2700872734021cd9100871a44021c6a5008726fc021ce5300870e94021c9850087051c021c5dd0087195c021ce450087390c021c17900872a0c021c8630087093c021c69504e100665678019800e006612b8ac280170044005cacf0017004c005c09b00172aec005c21f00172cdc005c0070017002c00cc9e50033095c561400b959e002e563800b8136002e009800b82fa002e04e800b9582002e0f5800b83e2002e00a800b844a002e564800b8372002e559800b81c6002e0058019885a00662488019884a00662418019835a00661f880198586006629780199586006649a8019896e006626980198ba200660168019820e0062008c01500233804008cacf00230894008cac90023004c008c17d00231d64008c03700231fe4008cdcb00233624008c4210023026c008cabb00233414008cac700231844008c38500231ecc008c96900233664008c6b100231a8c008cd2b00232014008c803002306e4008cab300230644008cf5f0023115c008c61f00231dc4008c21f0023089c008c0e300231574008ceff0023018c008c06500230d64008c07300231de4008c5db002333e4008cd0f0023349c008c45900233654008c69f00231abc008c6b70023010c008c42d002310ac008c48300232b54008ce5d002314bc008c60d00231d94008c4b90023004402dcda100b715ac02dc69700b71c3c02dc6a700b727a402dc9d900b7364402dc15b00b701ac02dc38f00b7016c69b4043959e010e11280439592010e0be80438eb2010e3fc80439a0a010e0e58043843e010e113804381c6010e2ae80439dfe010e03b80439a6e010e0f7804383e2010e0f580438dba010e04e80438bc6010e1e380438e86010e0668043845e010e3d8804384ea010e40b80438086281a04ecac9013b160c04eca710cd101de7008077959e01de3fc80779b9601de6c480778c2201de1c280778f6601de4b480779b3201de695807780e601de3bc80778bb601de67c80779a1e01de22c80779b2a01de34f80778d5e01de35b80779a4e01de032807780c601de21080778d6201de3518077959201de0038077939a01de6c880778d3601de353807793b201de72b80778ec201de04e8077802201de2f38077885201de14a807780ee099a04ece01013b372c04ec611013b0e1404ec7b3013b25a404ecd99013b34ac04ec779013b176c04eccf9013b343c04ec459013b365404ec69f013b1abc04ec6b7013b108404ec6b1013b1a8c04ecd27013b273404ecd91013b1a6c04ec6a7013b276404ece57013b1d8404ec15b013900567008015959e00561128015802600560be80158eb2005601b80158ff200566e580159b12005621080158136005655d80159a0a005656380158c2200561c280158f6600564b480159b32005635880158d4600566958015900a00564018015837200565598015832200567af801588ae005630f80158ee2005610f8015844e005659b801581c600562ae80159dfe00560038015879200561e28015926200561ee801586b2005603980158ef200562ed801599f2005668780159a4e005622c80159b2a005634f80158d5e005635b8015802a02a669b80a9939a02a66c880a98d3602a635380a993b202a60ad80a99cae02a63b080a980d602a625080a9831e02a629e80a98d8602a6008809d8ad60276387809d89ee0276352809d937e0276729809d93c602761cc809d89ae3682035c15b00d70e3c035c77900d7176c035cd0500d72b3c035cac900d73624035c00700d73804035c42d00d710ac035cad500d73974035c60d00d70044035c56b00d713dc035c6a500d726fc035c5dd00d7051c035c1790c0900563fc8015959200561138015800e005610f8015926200560e58015966e0056112801583de00560f8801583d6005636e801580d600562508015885a00562158015835a0056390801595aa005649a80158ade00563d88015958200563a180158b22005642b8015806a00560048015802a1e42035cac900d7063c035c51b00d714f4319405b959e016e564805b8dba016e3fc805b9b96016e402805b9006016e700805b885a016e215805b835a016e56a805b9cba016e2bb805b8db2016e30283ec806f089401bcacf006f2b2401bc013006f06e401bc09b006f2aec01bcd05006f2acc01bc191006f))))) (q (q (q (ReplayFast.packedGroup 6 0xe0ad80038c9a000e35880038d46000e02180038022000e445800395aa000e0bc80039cba000e35480039592000e2c180039582000e124800386ce000e2f68003849a000e39780038462000e3a0800380ca000e15f80038b12000e3e2800387be000e3798003845e000e7af800382fa000e33f80038be2000e43080038d02000e03a800380fa000e72880039cd2000e74280038d8a000e01f80039596000e6d0800380ba000e2a28003900e000e25780039462000e2ed80038ed6000e3a6800399f2000e68780039a4e000e4e680039b22000e34880038d4a000e4df80039c9a000e73280039d02000e02680038136000e0818003820a000e06280038266000e31e8003803e000a04dc8610137394404dce690137393404dce6501373a0404dc15b01373a1404dc6c501373bfc04dcf4101370f0c04dc08d01371dc404dc09f01372a640ed404d9dfe01367a0804d83a6013606e804d8c2e013601c804d811a039a01fcac3007f170c01fc0db007f03ac01fc4d1007f11ec01fc349007f1b1c094402b806e00ae022802b959e00ae56e802b959200ae563802b8b0600ae560802b811200ae243802b958600ae003802b8b8a00ae019802b802200ae2f8802b927600ae0d5802b835200ae397802b8e8600ae066802b8aa600ae117802b805600fe565803f805200fe354803f858200fe2d1803f950200fe380803f911600fe275803f916a00fe455803f916200fe3c8803f8b2e00fe230803f885a00fe22f803f851200fe3ae803f819600fe0da803f84ae00fe01f867c80570044015cacf00571514015c777005713ac2ab4029869e00a65618029808a00a601b80298b8a00a656380298b0600a65608029802200a649d80298e5e00a60668029811200a62f88029835200a60d58029809a00a61ce8029872600a63778029942200a6086802982fa00a6014802b82b200aa026c037009b0114026cac7009b160c026cac1009b1714026c011009b17c4026c1a9009b06ac026c2d5009b0cac026c159009b00a40264079868601e6264807990b201e64df80798e6a01e6352807983ee1a42032c0e300c901b634b806d8d3601b66d0806d9b2201b6076806d88d22732035c08900d70d3c035c1930be1016e237805b8c52016e2f8805b80fa174a022cac3008b062c022c27f008b0b6414c40438ec2010e3b280438e623952019cac300670114019c03300872b3c021cac700872b24021c18b00870b44021c2a90087016c021c741008717b4021c06b00872a1c021ca8100870a4c021cacb0087010c27e406b806601ae28a8ace80b700cc02dcacf00b7011402dc18b00b70b4402dcac900b71dec02dcacb05250116019804584462b3a019cadd0067016c019cac9006700cc022cacb008b1dec022c4fb008b16b4022c7f9008b0394022c673008b0a9c022ca81008b0c6c022cac7008b0bf42574033958600ce02d80338d1600ce0be80338066011656380458d86011656080458b860116075804581b601163f986e08067016c019c68b006705f4019c007006700dc019cad700671aa4019c2c10067128c019c9c900671eb4019c5a300672a04019cac700671154019c0450067222c019cad500672b5c019cac300672b24019c6c3006723a4019c3e700670d4c019c5c300670dac01940458446002a019cac1006712e4019c2b700671154019c033008b008c022c1ab008b2bec022c1a9008b1dcc022c203008b18bc022c1d1008b07040bd4033958200ce25c8033856e00ce22a80338066011624f80458a6a011632d8045856a05ea019c4550067058c019cac100671174019c46f0067018c019c8bb0067248c019c35b00672b84019c07500670814019c1c700670114019c0a30067065c019c02f00672bcc01940638162018e0558063890202b202dcac300b72b2402dc00700b700dc02dc75100b72b7402dcac700b71b0c02dcac100b7018c02dc05b00d72b5c035c6a900d70b04035c9c900d724e4035c5a300d72a04035c06b00db1154036c76f00db12e4036c4d700db058c036c0cd00db222c036c53500db0adc036cad500db11bc036c62900db1d14036c25700db2b84036c0530b51018e56380639592018e56e80639586018e5658063929e018e27e80638ef6018e3fc806381ca018e0c580638dca018e153806380c612ba02dcac700b71b0c02dcac100b71d4402dc05b00db1714036c34f00db1274036c62900db00dc036c5c500db1d44036c0890be1016e561805b95ba016e564805b958e016e361805b9582016e474805b81e2016e2e5805b904e016e14f805b8eee016e0c5805b8b86016e075805b81b6016e3f9805b80b601b6271806d80aa01b62af806d914a01b656a806d8dca01b63e2806d877201b618b806d8d0e01b608c806d869e01b6394806d8e8201b632e806d9242154a02dcac700b71ddc02dc34700b70a7c02dcac300b72b7402dc6c300b72b0402dc15500b717ec02dc0cd00b7016c2f5406b8d0a01ae3f2874080cb15b4032c3df0e5d016e33a859880870bf40b0403780b600de5638037958600de0218037831600de56480378dba00de01b80658e5e01962568065819a019626d80658b52017e2af805f89c6017e02f872280b72b0c02dc04300b7062c02dcacb00b5018e2fc831a80b709fc3044043959e010e26d804380ce010e30a804382fa) (ReplayFast.packedGroup 6 0x3a2c006c045001b3804006c033001b372c006c037001b34dc006c7b3001b15fc006cacf001b2b74006cd89001b3664006cda1001b1a74006c6af001b1adc006cac3001b3164006cd05001b2b1c006cacb001b1844006c385001b34ac006c4cd001b3654006c06d001b1a9c006c9d9001b0174006c5db001b33e4006cd0f001b349c006c9cd001b3644006c691001b1a94006c9bf001b000c006c011001b1714006c0c1001b1ddc006c88b001b1b24006c75b001b19fc006c775001b1dac006c64d001b1ac4006c6a3001b010c006cf6f001b3d7c20e40039a0a000e5638003808a000e567800395ba000e56480039586000e2e280038066000e01b80039ede000e24380038056000e56b80039d16000e35480038582000e25180039272000e2d180038636000e00880039116000e56a80038006003600f800d8aa6003601f800d959600363d5800d900e0036519800d895e00361a9800d8de60036172800d843a00363a6800d90b200361b0800d8c320036271800c807f3dbc01fc037007f00cc01fc5c5007f011401fcadd007f2b1c01fcd05007f121c01fc02b007f2b5c01fce8b007f0b0401fc4a3007f24e401fc6a9007f168c01fc31b007f000c01fcacf007f157401fc015007f380401fcdcb007f34dc01fc7b3007f15fc01fc64d007f362401fcd99007f1ac401fc6a3007f075c01fc385007f34ac01fc4cd007f365401fc69f007f1abc01fc6b7007f010c01fc011007f222c01fcad5007f05e401fcc59007f013401fc353007f1bcc01fc03f009f019c027c0c1009f04e4027c67b009f08dc027ceff009f202c027cda3009f1e6c027c1c3009f3d7c399404d9586013656e804d80560136022804d95ae0136160804d8b8a0136008804d9116013656a804d9592013600f804d958e013636a804d8e86013611c804d809a013e563804f85ca013e3ae804f8e3e013e21684d6809b2b74026c02b009b2b5c026c2c1009b1714026c045009b0044026c88b009b3974026ce8b009b3804026c033009b372c026c037009b34dc026c7b3009b15fc026cd89009b3664026cd05009b1aa4026c31b009b128c026c1d7009b0e14026cd2b009b1334026cd95009b1a7c026c6af009b1adc026cac3009b3164026c06d009b1a9c026c9d9009b056c026cad5009b2b24026c487009b007c026c553009b2174026ce51009b39a4026ce85009b1b14026c64d009b1ac4026c6a3009b010c026c38f009b3dbc026cac7009b24e4026c5a3009b000c026c015009b11a4026c9cd009b3644026c7ab009b368c026c691009b1a94026c9bf009b160c026c6d5009b1d0c026c241009b1b3c026c4c3009b07d4026c419009b3a04026c2c5009b3d7c399403f958e00fe022803f959e00fe3b5803f958600fe56e803f9c0200fe019803f9b9600fe01b803f9a6e00fe3d9803f8afe00fe6c4803f9b3200fe682803f805600fe56b803f8d5200fe18d803f894600fe0eb803f870a00fe695803f899a00fe6ca803f8d3e00fe357803f8d6e00fe62c803f80da00fe353803f93b200fe0ad803f858200fe2e2803f802200fe445803f9cba00fe56a803f959200fe243803f803e00fe2a9803f90ba00fe728803f9cd200fe742803f9ede00fe745803f927200fe2d1803f800600fe2ea803f8aba00fe00a803f88d200fe4e6803f9b2200fe326803f8d6200fe351803f808600fe1c7803f8b0600fe560803f86a600fe379803f945e00fe42c803f807e013654b804d8e6a0136386804d8e2601363a1804d86c20136490804d9dfe01367af804d80f21cca01fcad5007f216401fca2f007f056c01fce5d007f217401fce51007f39a401fce85007f1b1401fcc59007f104c01fc5db007f380401fc57f007f193401fcd99007f1ac401fc6a3007f010c01fcacf007f05e401fcf41007f2b0c01fc2e5007f1d6c01fc6c9007f170c01fc67f007f198c01fceff007f036c01fcc73007f00f401fcf5f007f13dc01fc6a5007f26fc01fce4d007f023401fce65007f1dc401fce81007f027c01fca9901a9007e022801f959e007e56e801f9b12007e01b801f9a6e007e682801f8056007e56b801f8d52007e18d801f8946007e0eb801f98b2007e243801f9ede007e019801f8b8a007e563801f9d16007e160801f9272007e2d1801f8006007e00a801f88d2007e4e6801f9b22007e700801f9b96007e3d9801f8afe007e326801f9b32007e358801f8d46007e1c2801f9a56007e266801f9b2a007e34f801f8d5e007e35b801f8086007e561801f80da007e353801f93b2007e0ad801f871e007e008801f9116007e72e801f95aa007e564801f8b06007e560801f8e5e007e118801f8e82007e032801f8b12007e3e2801f87be007e379801f845e007e77f801f8be2007e430801f8d02007e027801f8cf2007e03a801f80fa007e728801f8686007e0be801f9cd2007e517801f90b2007e742801f809a007e01f801f81f2007e2fe801f803e026e36b809b89f2026e7af809b8d4a026e4df809b8992026e399809b8182026e386809b95321cd2026cacf009b2b2c026c545009b201c026c717009b08741b040039c02000e6e580039a6e000e3d980038afe000e56780039b12000e6cc800383ae000e1c280039a56000e26680039b2a000e34f80038d5e000e35b80039586000e62c800380da000e353800393b2)) (q (ReplayFast.packedGroup 6 0x21628c874280931994024ca41009313c4024c5b300930b2c024c2bd0093002c024c049010b065c042c195010b0214055c27f0c1102160be808587ba02161ec80858f0619f2024c4f100932904024c2ad009312e4024c049010b08b4317404989e2012652080498b66012641e804981ea012615680498972012613f804985b2012613d804984f2012605f804983420126024808584aa02165618085830e0c72027c59d009f194c340400f9576013a005c00f00170214005cacf0017002c055c08f015705c4055c4c515b9023e7b7808f809e023e001808f95ba1312027cab30741003e042800f959e003e0128adc80170ab4005c04f0017096c005c26900171434005c55d001714fc005cac300173164005c0ed001702ac005c0b100172b3c005ce0100170044005c0bb00172b24005c0c1001705c4005c7890017245c005c00300172a0c005cadd0017372c005ceff00172acc005c4f100170b2c005c34f0017114c005c9d100173624005c83d0017023c005cac7001712e4005c55700172b04005c53300170074005c06b00170614005c00f0017002c062c0cb00b5030629e8046817727dc05dc4550177004405dca010177096c05dc2690177143405dc0bb018305f4060cac9018310cc060cac100d502ee56780bb802202ee56480bb93ee02ee22a80bb869e02ee24c80bb885a02ee45880bb915602ee50080bb958602ee12d80bb84d202ee28680bb800a02ee05d80c19582030621980c18bce030634580c187d2030637480c18652030627180c18be203062c4831281772b0c05dc2150177170c05dc89b0177138c05dcaf30177036c05dc0eb01771bbc05dc7190177077405dc7f301770ba405dc99901770dd405dc53d000502c656180b18c5a09fa055c0ab01632b74058c025159d02ae56180ab8c5a0a0a054cacf0153165416c409f82c6027e32d8ae08137022c33040938496024e12d86da809f2b74027c04f0127024c04dc28d013700945674093809e024e5618093865a024e0128adc811f167c047c5e70d01013e027808584fe021614980858b722b0a027c04f00c32b74262404f809e018674580618f0201863d98061959e018600180619b1201862bf80619b3201865598061855a0186210806195ba018625c8061957a018677f80619c02018629f80618ef201862ed80618aba0186561806198b201860768061807a01862df80618b8201861b7806180c2021656380859a0a021604780859a5a021622c80858d86021627b80859b2a021634f8085814e021621d80858872021621b80858d46021635b808593b202160218085887e02164df8085885e021620a8085803a171a03ccac700f3341427b40619a0a343a02bcac700af1b7402bc4db00ad013e12d804f84d2013e286804f9a6e013e2d2804f9592013e03c804f89b6013e561804f80c2013e33e804f8d02013e0be804f819a013e563804f8dba013e2d4804f89c6013e027855e80c30b2c030c08500c3096c030c26900c31434030ca0100c32b740304085804a2b7203ccacf00f309fc03ccac300f3062c42340658bea01960f0872080c31314541405f8496017e124805f9592017e2a987408017002c02fc9db00bf2864564405b8b4a016e354867c80af1c8c02bc0610359013e0308722809b343c696403f8976136201bc68f02a100ce56780338bca00ce59a884880572b24015c6dd00571cbc35c402980be2b1a006cac3001b02ec006c18b0b85000e0068003800600a6160802980522b5a001cadd0007000c015c00d005712e4015c04500570044015cacf00572b1c015c58300572b04015c00700571714015c0370057058c015c06b00572b5c015c6a90057168c015c83d00570adc02d400d808a003656e800d802200362e2800d95960036015800d911600360068ad480572b1c015c04500572b3c015c7ab00570044015c58300572b04015cac300571714015c03700570b04015c08500570564015c77700572b5c015c17d00571a2c015c93b0057132c015c25300571cbc015c18500570f04015c67300ad0036022800d959e0036565800d801a00ae401802b900a00ae700802b806600ae6e5802b806e00ae69b802b8f6600ae2bf802b95ba00ae6c4802b9b3200ae6d0802b8d3a00ae357802b8d6e00ae561802b98b200ae682802b958e00ae308802b870a00ae695802b899a00ae6ca802b80da00ae353802b93b200ae0ad802b80ba00ae2ed802b99f200ae687802b9a4e00ae4e6802b9b2200ae348802b8d4a00ae4df802b87ca00ae742802b8c9a00ae358802b8d4600ae021802b871e00ae3d5802b800600ae008802b8b0600ae560802b8b8a00ae7b7802b911600ae035802b9cba00ae56b802b9d1600ae354802b894600ae49c802b82f200ae362802b863600ae257802b86a600ae379802b86d600ae430802b9c9a00ae732802b9d0200ae00f802b805600fe345803f9ebe1072015c08b00572b5c015c17900571aa4015cf4100571574015c61f00572b24015c291005719f4015c217005717b4015c2cb00570d0c015c3ff005728dc015c8590057296c015c73500570f54015c431005711c4015c21300571274015c49f00571b2c049401f8be2007e0118152801b0114006c011001b2b3c006cac7001b160c006cac1001b1714006c037001b0304006c777001b01ac006cad7001b) (q (ReplayFast.packedGroup 6 0x14e3c8805386ca014e00e805386a6014e261805390c20fea026cad7009b2354026cac9009b0094026c6a9009b1a2c026c433009b2b04026c003009b04f4026c01f009b008c026c08b009b014c026c271009b24844d14049958e01263bb8049809a01260be804980220126040804995ae0126024809987ee1682040cadd0103000c040c02501031314040cacb01030264040cac701032754040c777010308d4040c9f70103235c040ca2701030cdc04040998006026656e80998a7a026656a809988561d3a031cac300c70334031c7a100c7157c2d4404d809a018e14f8ac6809b0044026cac3009b2b1c026c777009b20ec026c2af0099014e34580538efe014e4b7809a80930abc024cac300932b1c024c77700930044024c0030093178c024c04900a7019c026c27f04d901265618049958e01263bb80499166012656480498022012600180498a7a012616e80498b620126244804995aa01262718049938a012602b804988d60b9a01cc4130073176c01cccf90073343c01cc965007334ac01cc907007300e4024c03d01f9000e0018049804a2b72022c38d0b4d006e229801a80830e24020c64700833664020c69d00831a7c020cda300833654020c61100831334020ccf9009900ce3bc80338bb600ce5048033803a00ce2b584f680572acc0014001808a000625c8001808e000626b800190ea00060198001800200ae2e0802b8a7a00ae216802b958e00ae003802b8b0600ae560802b805601060be804182ea01060c4804180a6010602480418b1201061568041813201060ac80418972010604f804180c601060de804080930ab4024c047009314f4024c4d7009312e4024c0490133115404cc4510133114c04cc47d01332b5c04cc53501331aa404cc4f11505012656380498066012602480998eee026602380998a7a026602280998972026600080998b82026626b8099885a0266015809980a602662c1809995820266003809990ea02660b1809980c602663c880998ee602660e280998cb60266020825680c705cc031c1a500c70f740bb40498066012602380498a7a01263a18049805601260be8049958e012626b8049885a012625c80498b8201260228049800201260dc80498e42012628c804880a705f4029cac900a72b1c029c4db00a71b74029c1b900a71c84029c74300a71ee4024c10100931114024c1a500931174024c3dd0093056424e402b806600ae023802b8a7a00ae563802b959200ae26b802b885a00ae024802b89b600ae01580538dba157a024c04500930004024c047009314f4024cac70093160c024cac1009312e4024c5c1009321d4024c2ad00930124029c09900a71144029c773079d013e1ad804f80fa02b2024c0330093011c024c53d0093000c024cabd00932aec024c26f00932b1c024c58300932b04024cac9009312e4024c8f900932b54024c00700931704024c04500930004024c8750093135c024c16700930f24024c3c500930614024c049009f14d4027c4f1009f2a0c027c455009f1274027c34f009f0d6c027c04f00a706f4029c04109d9013e1e2804f8792013e498804f8142013e3a2804f8046180a024cac7009318a4024c46f009311f4024c65b0093018c024cae10093014c08a4033959e00ce0c580328023088c00840218aae13aa006c0ed001b02e4565400b959e002e26d8066800b2b74002c00500170094005cacf00170a34005c2930ab10016002800b9592002e005800d95ae00360068021959e0086010804995760126008804988a601260358049958e012656080498bce01262d5804680432b74010c0030989003613f800d8c1218c2002c00d000b0014010c17d00432b74010c049004309cc010c7550043131401040498092013e1228ace80930014024c18b158500163558005958600160278005801a001656480058016001656b8005800a012602480a9958202a610a80a9926a02a602b80a98b8602a656780a98dde02a61ce80a9958602a600580a995ae02a61a7865c809f013c054c0ab01530a4c054cac901530034054c00501531af4054c04901532b04054c0850153015c05440859586021627185fc809f2af4027cacf009f0a8405440498bce013a006cadd001b0034024c049010b02c4042c293010b021405fc27f05ad021605880858c4e021656480858d560216005808595ae02160028085810a02fe43780bf958e02fe02b80bf95aa02fe2b780bf926a02fe2fd8ac081632b3c058c025016102ee21680bb8c1a2b02058cacf0163136c058cac90163002c058cad701631aac058c085016321bc058c45301632b54058c9d101630d3c058c4b901630ab4058cac701631274058c6dd0163155c058c0610163011c058c817016308b4058c743016306ec1fa40ab959e02ae26d80ab959202ae00580ab95ae02ae03380ab8c2a02ae56180ab82fa02ae2d880ab89c6015a042cabb010b27e4542404984460042006cac9001b002c006cad7001b0014006c2bd001b0124006c085001b0a0c006c609001b05f4006c669001b2b040064085804a2b3a024c049010b2b3c042c011010b0214055c4c500050216520808589e20216564808589b6021641e8085855a021625c80858016021656b808594ba021655d808593a202164ed80858aae021622e8085958e02162168085845a021636e808591da) (ReplayFast.packedGroup 6 0xe403fc2e500ff009403fc08f00ff014c03fcad500ff2b2c03fc75b00ff013403fc3f700ff1dac03fc68300ff19fc03fc60f00ff004403fc6a900ff000c03fcac900ff28ac03fca2900ff14f403fcdcb00ff078c03fca4300ff0f4c03fc4af00ff0bbc03fc4bb00ff28c403fca3300ff137403fc7c500ff0d4c03fc38d00ff10b403fc42500ff107c03fc56500ff1c7c03fc36500ff11e403fc56700ff1e4403fc60300ff06dc03fc4ed00ff096403fc73900ff0f2c03fc5570a71018e56b8063800a018e0058063958e018e01c80639586018e30780639a6e018e70080639dfe018e01280638d52018e00180639592018e51580639452018e68280639d16018e6c480638842018e29e806398b2018e031807f9b9601fe32a807f83c601fe521807f8f6601fe3bc807f83ae01fe2bf807f8bb601fe05a807f9b3201fe020807f887201fe21d807f8d7601fe35b807f808601fe023807f9c0201fe32a807f8ef201fe2ed807f808201fe21c807f8d6e01fe0eb807f959201fe565807f8aba01fe1e9807f8ef601fe376807f946201fe519807f8f8a01fe1a9807f871a01fe2b2807f8fee01fe052807f847e1b3a031c04900c72b5c031c00500c7002c031cac700c700e4031c75b00c72b0c031c2e500c7183c031cd3700c70fdc031c76b00c71a0c031c67f00c73804031ceff00c7000c031cac900c728a4031c19100c73414031ce8b00c73d04031cd8900c71084031cc5900c71d7c031c6a300c7018c03fcacb00ff014c03fc05d00ff184403fc5db00ff0e1403fccf900ff010403fcd0f00ff1abc03fcd2d00ff1adc03fc4cd00ff010c03fcd9500ff1a5c03fc6a700ff276403fc55d00ff262c03fc9bf00ff1a9403fc69100ff364403fc9cd00ff349c3d940639b12018e21080638ebe018e35180639456018e7af80638a7a018e076806389aa018e209806385ba018e21280638bb6018e56a80639cba018e3d980638096018e1c8806392ca018e02080638186018e23480638d5e018e1bb806393b2018e4e680638086018e0ad80639b22018e1c780638d22018e3528063937e018e729806387ca018e4c580639d0a018e77880639de6018e362806392fa018e2548063807a018e38780638c56018e20280638822018e328806383ea018e7408063858a018e50a80638832018e05e80638f2a1812029c01100a7000c029c53d10c90136563804d8006013629e80d880732b5c01cc0050073002c01cce010073000c01ccd890073108401cc8070073368c01cc7ff0073372c01cc75f00731a8c01cc7b300732b2401cca290073012401ccac70073009401cc53d00732b2c01cc4d50073109401cc04b0073316401ccac3007303b401cc4130073176c01cc965007325a401ccd9900731a7401cc6af00731adc01cc043007334ac01ccd05007311a401cc40b0073365401cc69700731a9c01cc9d900730b7401ccad5007305e401cc08f0073202c01cc80d00733bfc01cce8b007300e4026c4db009b34dc026c9cd009b3644026c691009b1a94026c9bf009b262c2ae4039959200e656b8039809200e65638039800a00e60018039804a00e65618039900e00e6565803985ba00e656a803982f200e651480398a7a00e626a8039884a00e602580399cba00e648280398ffe00e63d98039811e00e66e580399b4600e64058039901a00e600580399c0200e677f80399d1600e66c48039916600e6031803981c200e601c804d8c3a013201cc42100731d7c01cc6a30073316401ccac3007303b401cc4130073176c01cc965007325a401ccd9900731a7401cc6af00731adc01cc04300732b2401cc3e70073341401cca3f0073157401cc353007308dc01cc79b0073070c01cc03900a734dc029c08503590136024804d800a013656b804d804a0136001804d95860136403804d95960136482804d95920136459804d958e013616e804d95aa0136031804d81c20136005804d9c0201366c4804d884201366d1804d8ffe01366e5804d8ebe0136351804d8f660136514804d8a7a013626a804d884a0136025804d98b20136076804d882601362ed804d92ca01364b4804d9b32013634e804d8d5e013635b804d808601360bc804d811e0136405804d901a013677f804d9a0a0136745804d9402013632b804d9a6e013611b804d8f3601360e1855c80172b0c005c011001709fc005c26d0531001656b8005804a001635480058006001656480058a7a001607180058d16001603f8005886600165608005800a002e0ce800b89b2002e25d800b801601360a5804d80060136564804d94520136563804d84fe013606f804d8c2601363cf804d8c62013647084bc80172b0c005c2af001709fc2dc40059a0a00160018005959200165148005804a001656b800580fe00160eb8005870a001635480058d160016219800581c600167458005809200166c480058842001629e800598b2001656180059c0200163ad8005801600162c38005897e001669b80059b96001656580059b46001632380058f660016002804d81da01363af804d9b320136234804d81860136351804d8d3a01364e6804d93b20136357804d9b22013635b804d8d220136021804d82b60136352804d871e01364df804d87ca0136742804d8d8a013616e804d8e9e0136047804d833a013656a804d9cba01360268053888a)))) (q (q (ReplayFast.packedGroup 6 0x17400cc5db003333e400ccd0f003334b400cc40f0033366400cc69d0033002c00cc7f90033372c00cc6af0033116400ccd9500331a5c00cc6a700330ddc00cc03900330dcc00cc15b0033108400cc43b00331aec00cc04300331ecc00cc01100333d7c00cc1910033187c00cc7710033115c00cca2b003328a400cce8b003314f400ccc590033380400cc9bf0033394c00cc55d0033009c00cceff0033098c00cc43f00331e0400cc015003300f400cc073003312a400cc9850033130400cc865003311b400cc46f0031009e5648027800a009e00180278092009e56b8027898a009e56580278016009e40180278aba009e3fc80279b96009e6d080279b12009e6828027958e009e308802780ba009e2ed802799f2009e6878027870a009e696802788b2009e6ca80278d2e009e35380278072009e1b980279c02009e4df802787ca009e20780279b32009e34e80278d5e009e1bb802782b6009e21080278876009e35d80278086009e40280278022009e7af80278322009e22b80278d52009e51580279452009e29e802798b2009e345802780ce009e21980278eea009e560802780a6009e56a80279cba009e01b80278732009e3878027804e018e00e80638d9e018e0318071807a01c661e8071987e01c636f8071802a01c630b8071849e01c6038807f8422277a031cad500c72354031c01100c72b1c031c00300c714f4031cac300c731cc031c4a900c70cbc031c20d00c70634031c92100c710b4031cb6500c71c6c031c81300c70a74031c3e300c71cac031c01307f1009e3d98027804e130a01bce8b006f3a1401bc6c5006f0e3c01bc457006f2b5c01bc1f5006f0e6c01bce81006f00dc031c7950e49009e61e8027987e009e36f80278c2e009e254802780e2009e2b58027804e07d2029cac100a71ecc029c61100a73d7c029c4c100a70d5c029c42b00a705bc029c47100a7155c029c36500a70074029c05300c70e64031c4c300c71c3c031c6df00c712a42b540539d16014e74280538d8a014e1c7805388ae014e56b805383ea014e1cd80539d02014e73b80538f36014e44a80538572014e1a9805380a6018e379885e80a7397c029c30d00a700dc029c867075d0136700804d870a013667c804d9a1e0136696804d881e01366cc804d8d3a0136210804d88760136357804d8d760136353804d86ee0136021804d84c60136052804d802a04ea012c2af004b2b0c012c27f0b71002e008800b8016009631885a080170094005c00300170124005c00500172b24005cad700171314005cda100173624005cd0500172b1c005cacb00171844005c38500170174005c5db001733e4005cd0f001734b4005c40f00173664005c69d00171084005c43b00170044005cf5f00170644005c45700171aa4005ca2b001728a4005ce8b001714f4005cc5900173804005c6c900171d6c005c3f70017183c005c6a300173bfc005c17d001719fc005c68300171dac005cd3700171574005c86500171334005cd9500171a5c005c4390017111c005c6b700172764005c04300171074005c9bf001700e4005c1e300171dec005c6ed0017002c026c4af009b1d2c026c2a7009b12ec026c38d009b1374026c425009b1ecc026cd27009b2734026cd91009b1a44026c297009b30f4026c015009b185c026ca4b009b0294026c1b7009b0074026c739009b0f2c31f40399b9600e63d984e880171aa4005c003001728a4005c1e307a5001656b80058006001629e80059586001601c800585ca00160268005800a002e6d1800b848e3682002c0050017002c029c03900a70fdc029c04900a72b1c029cac300a70b94029c02500a7000c029cac900a728ac029ca2900a7018c029c08f00a72b2c029c05300ff2b5403fc07f010328fc040ca41010312bc040c08501031594040ca33010311cc040c74d01031bcc040c35301030a94040c735153101fe031807f80fe020656b8081800a020600580819c02020600180819b12020621080819a0a020601c80818c1e020669b8081809202065638081804a020604780819596020602e80818bb6020602080818d42020635180818c2202061c2808199f2020668780819a5a020626680819b2a020634b80818872020635b808180860206223808193b20206561808185ca020602980819cba020656a80819592020651580818d5202061fb80818eb6020633f80818ed602062ae8081809a020634180818022020677f8081945202060c880819e82020629e80818c3a0206177808193de020625780818f6602066938081939a02066c880818d2202063528081937e0206042808184ba0206040808d8e3e0236464808d885a02364b5847281032b2c040c4af01032b24040cf5f01032b5c040c56701030204046c353011b11cc046c54d011b1df4046c663011b131c046c1b7011b1ce454f40819d1602060ad808187ca020674280818d8a020656b808185b602061b580818f1e02060468081803e02063b880818116020634480818102214a042cacb010b181c28140819d16020656b80818ace02063cd80819cfe020650a80818da202067818081920602067808081887a02064ee80819cf6020673280819c9a0206722808190ba0206302808190e20206436808186860206447873e80ff012403fcad700ff001403fc00b00ff2b1c03fcac300ff) (q (ReplayFast.packedGroup 6 0x914012cf6f004b003c012c55d004b3bfc012c00b004b0014012cac1004b20b4012ce01004b136c012cd37004b20a4012cd89004b001c012c465004b11bc012c01f004b022c012c075004b0a44012c07d004b19f4012cae1004b17b4012c12f004b2b0c012cc59004b0174012cc71004b0004012c5db004b3684143401b8006006e008801b95ba006e55e801b96de006e445801b9cba006e56a801b9566006e006801b9ebe006e122801b9ede006e30f801b8ee2006e2ae801b9592006e563801b9dfe006e002801b9582006e416801b9c02006e26d801b9a6e006e414801b9b12006e210801b8caa006e561801b8ef2006e000801b8bb6006e565801b9b42006e308801b8aa2006e323801b9b32006e34e801b8d42006e351801b98b2006e3d9801b9a56006e266801b9b2a006e34b801b8872006e35b801b8086006e00d802588ca009600f802581160096148802584e600962f680258aa6009600a802590ba009668280c88037000c00dc01100372b7400dcb6f0037222c00dcac900372acc00dc00b00372b0c00dc00100372b2c00dc77b0037003400dc00500372b0400dc81f003720a400dc4db0037127c00dc49d003710b400dc41f003704f400dc35d0037007c00dc2610037096400dc08b00370a4400dc531003714d400dc273003719f400dc55300370f7400dc4bb00370a3c00dc6770c690036001800d96de0036002800d9582003626d800d80220036229806a80170014005cac10017000c005cb6f0017136c005c01100171fc4005c00b001b114c006c089001b17c4006c1ab001b06a4006c34f001b1aa416a400b8d522b5a002c003000b2b1c002c583000b29c4002c00b000b3bfc002c005001b3974006cad5001b000c006cb6f001b2b1c006cadd001b0644006c829001b2b24006c5e7001b006c006cf5f001b160c006c429001b1b8c006c76b001b1dd4006c82d001b3804006c4db001b34dc006cd89001b1084006c011001b10cc006c5af001b19e4006cad7001b0884006c1e5001b1f9c006c08b001b2744006cd05001b1734006c1f7001b1d7c006c6a3001b0034012c7b3004b17c4012c57f004b1884012cab3004b28ac012cd99004b012c012c61f004b1574012c69d004b0e14012c06b004b0084012c771004b1abc012cd2b004b02bc012c6b7004b1334012c401004b010c012cd95004b10d4012c697004b176c012c6a7004b33e4012c9d9004b343c012c15b004b00e4012c38f004b26fc012ce53004b2614012c147004b0d0c012c6430c090036563800d8b060036376800d80c22b2a005cabd00050016001800596de00164148005959200162f380058036001656e80058022222a001c04900070014001c45300072b1c001cac30007001c001cac900072b74001c00b00070d3c001c0110007066c001c49900071274001c025000705f4001c3eb00070034001c003004f2b2c013c6ed004f2b04013c04f004f1174013c46f004f0dc4013c3c9004f18a4013c185004f009c04f4003800600a656e84c4801b000c006cadd001b0034014cacb09890036014800d80060036564800d9456003656e800d80920036005800d800a00361a7800d804a00360be800d85da0036197800d9b9600362ae800d95860036006803b8d0600ee33f803b88a600ee008803b893200ee216803b945200ee563803b889600ee025803b8f6600ee2c5803b9cba00ee56a803b9a0a00ee77f803b839a00ee7b7803b9ebe00ee6c4803b98b200ee560803b8076014e2b780538c1a014e22b805380ae014e3b580539056014e69b80539c0214ea014cac900530124014c0050053002c014c01100532b0c014c025005305f4014c45300530064014c0530053136c014c0290b61014e229806a806f0d3c01bc3eb006f004401bc453006f127401bc499006f066c01bc45d006f01ac01bc371006f0614013c4db004f13cc013c02902550096001802595ba0096012802795961312012c025004f0124013c003004f2b74013c00b004f0044013c005004f0d3c013c453004f1274013c44b004f2b0c013c027006f0abc01bc021006f058c01bc46f006f145c01bc007006f147c01bc4b7006f144c01bc4cb006f0fc401bc7f3006f095c01bc23300d1009e0248027800a009e2298027869e009e564802795ba009e00880278932009e22580278336009e56180279076009e3ad802789b6009e28a802784fe0752012c049004b0014012c453004b0044012c34f004b066c012cac7004b15a4012c6ed004b253c012cac1004b022406f400b8d16002e071800b958e002e012800b84fe002e00580278c622562012c025004f2b2c013c049004f038c013c005004f0d3c013c453004f2b24013cadd004f1274013c1af004f1a2c013c6c9004f17fc013c5f1004f1624013c6290c950096001802595ba131200cc4f31275002e13f800b8006002e564800b95ba002e002800b8d32002e345800b81c6002e229800b8a7a002e09e866a800b2b74002c003000b14f4002c00b000b001400cc4bb09b1002e001800b9592002e56b800b898a002e565800b8d52002e514800b958e002e29e800b89b6002e018800b95aa002e215866a800b002c002cd37000b0094002c003000b0124002c00500332b2400ccad70033131400ccda10033362400ccd0500332b1c00ccacb0033184400cc3850033) (ReplayFast.packedGroup 6 0x91400acf6f002b003c00acabd002b157400aceff002b341400acd0f002b029400ac447002b005401ec9d9007b04ec01ec4c3007b056c01ec70f007b01e401ec9af13d900ee001803b905a00ee700803b9b1200ee26d803b9a6e00ee00f803b959200ee014803b80ba00ee2ed803b8aa200ee323803b9b3200ee210803b804a00ee6d0803b8d3a00ee21d803b8d4600ee563803b8c2200ee67c803b8bda00ee00d803b889a00ee222803b801a00ee745803b95ae00ee122803b9ede00ee007803b957a00ee2ae803b9dfe00ee002803b903e00ee29e803b8f3e00ee514803b8f6600ee682803b9a5600ee687803b899a00ee6ca803b8d2e00ee21c803b8d6e00ee021803b807600f632a803d804e00f600e803d8ad600f6052803d8e1e00f6263803d936200f644a84ae804f009c56e403b800600ee416803b9c0200ee6c4803b89b600ee69b803b803e00ee564803b805200ee02e803b8bb600ee2a8803b8c8e00ee6cc803b884200ee012803b9b4200ee34e803b887600ee351803b96de00ee00d803b945200ee3d9803b9a5600ee266803b9b2a00ee34b803b887200ee35b803b808600ee563803b8c2200ee67c803b957a00ee682803b9a1e00ee223803b93b200ee62c803b8baa00ee2f6803b888a00ee006803b9d1600ee56b803b848a00ee7b7803b801e00ee7af803b956600ee30f803b8ee200ee2ae803b9dfe00ee56e803b800a00ee008803b9b9600ee01c803b809a00ee4df803b803a00ee422803b8f2200ee1ab881280530094014cda10053000c014cac70053007c014c61100530034014ce8b00532b5c014c24500533dbc014c00f00532af4014c55d00533bfc014c00b00531dac014c775005320b4014ce010053136c014cd37005320a4014cd8900531ecc014c57f00533664014c69d00533164014c05d0053176c014c551005334ac014c4cd00533654014c697005310e4014c6b7005300a401dc53f0077024c01dcdcb007734142b84029805200ee001803b905a00ee700803b9b1200ee26d803b9a6e00ee5b7803b958e00ee3d9803b8afe00ee6cc803b884200ee012803b9b4200ee34e803b887600ee351803b803e00ee02e803b8bb600ee2a8803b9a5600ee266803b9b2a00ee34b803b887200ee35b803b808600ee308803b99f200ee62c803b958600ee006803b95ae00ee414803b8b4e00ee745803b848a00ee7b7803b801e00ee55e803b956600ee2ae803b9dfe00ee7af803b95ba00ee002803b8ed600ee3ba803b802200ee01d803d8b5a00f66e5803d8d4e00f6682803d93b200f6687803d8ae200f601c803d98e200f6483803d937e00f6322803d861e00f620e803d827600f6215803d86ae00f600e8812807700a401dc003007720b401dce010077362401dc4db007734dc01dcb6f0077006c01dc44d00772b1c01dc15700771ecc01dc57f0077366401dc4210077009401dcda100771a7401dc43b00771a8c01dc01f0077017401dc5db0077154401dcd2b0077133401dcd9500771a5c01dc43900771adc01dc0430077316401dc54d0077184401dc00d00773a2c01dcad70077091401dcf6f0077003c01dcf5f00772acc01dc61f00771dc401dcabd0077157401dceff00772b7401dc00500772b2401dc011007728ac01dc0150077341401dc13b007700f401dc1c30077007401dc6550077225401dc5570077372c01dc4c108ed00a60018029905a00a670080299b1200a626d80299a6e00a6563802982ae00a63d980298afe00a66cc8029884200a601280299b4200a634e8029887600a63518029803e00a602e80298bb600a62a880299a5600a626680299b2a00a634b8029887200a635b8029808600a6308802999f200a6006802995ae00a641480298b4e00a67458029848a00a67b78029801e00a655e80298aba00a677f80298eea00a656480298e1e00a60bf8029805200ee515803b9a0a00ee131803b936200ee6e5803b9cee00ee022803b8c8200ee15c82a28053007c014c05d0053176c014c00300532b1c014c15700531ecc014c02500533684014c00d00533a2c014cad700530914014cf6f0053003c014cabd00531574014ceff005320b4014ce010053136c014cd3700533624014c5ad0053372c014cd0504c5009e3c8899e804b000c012cadd004b2acc012c0011585007e001801f9566007e56e801f9596007e0008ac28037000c00dcadd00372acc00dc01b003f2b2c00fc0011585006e001801b905a006e700801b9b12006e210801b8036007e6e5801f89b6007e69b801f8f66007e2bf801f9b32007e358801f8d46007e008801f95ba007e55e801f96de007e445801f801a007e745801f95ae007e7af801f848a007e7b7801f9566007e30f801f8ee2007e2ae801f9dfe007e005801f800a007e560801f958e007e414801f9592007e308801f804a007e24f801f883e007e682801f803e009e1c280278116009e14880279a56009e10b80278bda009e26680279586009e62c802780ba009e6ca80278002009e2ed80278d3e009e03680279b42009e67c80278d5e009e35380279a1e009e35b802793b2009e01c80278086279a012c003004b2dbc012cac7004b1844012c01b004b1ecc012cdcb004b2b24012c00d004b2b5c012c011004b2b74012cabd004b222c012cad5004b090c012cab3004b058c012ce8b004b))) (q (ReplayFast.packedGroup 6 0x2a0c00bc2e31419005600180159576005656e8015800600565648015958e005600a8017905e005e70080179586005e0be80178f66005e6e580179dfe005e6c480178322005e7af8017802e006e69b801b9566006e0ab801b8c3e006e000801b804a006e3b8801b9596006e6d0801b95ae006e745801b8c22006e2a6801b80ba006e2ed801b8aa2006e67c801b9a56006e266801b9b2a006e34b801b8d4e006e4ec801b8036007e2d5801f9582007e682801f8016007e1ab801f80aa1ba200dc003003720bc00dce01003705f400dceff0037004400dc8650037341400540179592005e00880179586005e270801780ae005e56380178bbe005e0be8017800a005e0c1801782ae005e03080179596005e432801795aa005e2b780178062005e01b8ac0802b000c00ac011002b2aec00acadd002b2b1c00ac01f002b053400ac015002f005c00dc70b0037027400dcad700372b0400dc4530037274400dc20b0041005e00180179576005e56e8017848a005e0028017801a005e04a80178022005e45e801795ae005e3548017852a005e00d8ac0802b000c00acabb002b007c00ac14d002b2b7400ac245002b001400ac00d002b025400ac011002b005400bc53d002f03fc00bc54f002f009400bc5f1002f2b5c00bc455002f113400bc6a9002f169c00bc01700472a0c011c3f1004713c423f401584fe005600180159576005600f8015829a005656e80158022005600a80239a6e008e012802395ae008e7458023804600a62f88029889a00a62228029852a00a6563802982ae00a656e80299dfe00a60258029804e00a61b28029803a00a6014802f88561352014c00300533624014c7b3005310d4014c5db00532594014cd2b00531334014cd95005333e4014ce0100532aec014cac70053055c014c24500533dbc014c00d00533d7c014c61f00531dc4014cadd0053372c014c029005f1a5c017c6a7005f2764017cd05001500a600680299b4200a60008ac2804b0014012cac9004b0044012c453004b162c012c9db004b01ac012c0bb15a9005600280158006005613f80158eb2005655d8015958e005656e8015801a005600880158bbe00560fd801594e2005644580158cf2005656a8015802a2b0a00fc003003f2aec00fcac7003f2b7400fc00d003f001400fcac9003f004400fc007003f0f2400fc3c5003f007c012c453004b162c012c9db004b0d3c012c9d1004b2b54012c42d004b1274012c021004b1834012c46f004b2b04012c07b004b01ac012c20b004b177c012c27f004b29c4012cac3004b1d64012c0150cf1007e006801f8782007e001801f9576007e563801f82ae007e564801f848a007e7b7801f9ebe007e22b801f8c3e007e3b8801f95ba007e002801f812a007e77f801f8022007e003801f95ae007e745801f8e16007e354801f852a007e2d3801f9a6e007e33c801f9582007e045801f8b36007e00d801f84fe007e598801f8046007e700801f8eb2007e102801f8452007e22a801f888a007e226801f803e00964e1802586ca009600e8025804a00a629e8029802e00a63a08029845e00a60948029826a00a623d8029824600a608d8029805a00a60178029816600a62be8029926200a61ad802980de0fa2012cd89004b1ecc012cac7004b1134012c04b004b10d4012c5db004b2594012cd2b004b1334012cd95004b33e4012c025005311f450740259b96009621a80258bb6009656e8025802200962608025907a00966d080258d2e0096353802593b20096682800a803f000c00fcabb003f2b1c00fc04b003f362400fc421003f372c00fc7b3003f15fc00fcd99003f1ac400fc27f003f380400fc6a3003f1aa400fcadd003f091400fc55d003f004400fc4f1003f146c00fc25f003f2a0c00fc4c1003f31c400fc53d003f1de400fc027003f341400fc5db003f0d9400fc01d003f0e1400fc041003f00cc00fccf9003f15ac00fcd2b003f1abc00fc6a5003f133400fc6b7003f26fc00fcd95003f010c00fc0a7003f1a9c00fc9d9003f002c00fc98b003f200c6d1401b95ba006e008801b82a6006e4f8801b82ca006e0b4801b8146006e4e1801b804e006e22a801b89e219ba00bcac9002f14f400bc113002f0ff400bc741002f2a0c00bc4b3002f08bc00bc4f1002f04fc00bc129002f04dc1da4015959200560088015800200565658015802a005e27983de802b001400ac3d70c450036559800280173624005c4210017372c005c7b3001715fc005cd9900171ac4005c6a300171a74005c6af00171adc005c04300172b54005c55d001711dc005cd0f00172254005c039012100160058005800a0036560800d800600365b7800d80220036003800d95660036122800d95ba003600d800d88aa0036222800d889a003601d800d95060036278800d801a005600e80158d9e005636b80158aae00563c88015868a005640980159386005600b8015896a00561ad80158a6e005649882b0801b1ecc006c003001b20b4006ce01001b3624006c4db001b34dc006c01f001b2b24006c029001b0174006c5db001b1544006c647001b3664006c421001b0094006cda1001b1a74006c43b001b1a8c006cd2b001b1334006cd95001b1a5c006c439001b1adc006c043001b2b1c006c611001b33e4006cc59001b17b4006c00d002b3a2c00acad7002b) (q (ReplayFast.packedGroup 6 0x1c007c655001f1de4007c5db001f2b2c007c551001f1ecc007c969001f3664007c69d001f1084007c43b001f34ac007cac9001f2b74007c00b001f2b1c007c611001f33e4007c6ed001f1dec007c001001f3bfc007c011001f105c007c28b001f1624007cd37001f0094007c4cd001f2b5c007ce8b001f3654007c895001f1a5c007c439001f1aec007cd05001f343c007c447001f0ddc007c043001f003c009c02700271e44009c44d00271034009c49900270f7c009c0131371003e3bc800f8bb6003e67c800f9a1e003e001800f9ede003e00780178aba005e6c48017803a005e0e280178ad6005e38780179362005e700801784fe005e4178340802b000c00aca71002b297400acac9002b2b7400acab3002b2b2c00ac77b002b1fe400acac7002b001400ac011002b12bc00ac3d3002b0a8c00ac4bb002b0e3400ac4dd002b1fdc00ac065002b072400ac747002b162400ac7a1002b009400ac681002b2b5c00ac3df002b082400ac47d04750036003800d95960036564800d95ba0036005800d958e00363fc800d80020036002800d8022003644b800d95860036012800d874e0036137800d95ae0036432800d847a003656a800d807e0a02000cac90003002c000cac70003001c000c00500030044000c53d000323a4000c58300032b04000c00d00032b0c000c001002b2b2c00ac7f9002b1dec00ac5ad002b13ec00ac5f7002b017c00ac6e5002b091400acadd002b1c9c00ac161002b2a0c00ac455002b222c00acad5002b006400acad7002b08f400ac4af002b1bcc00ac8a50b51000629e8001958600061228001805600060008adc801b2b0c006c00d002b001400ac007002b0e9c00ac7f9002b2b2c00ac00115b9002e55d8002800f000c003cabb000f001c005c00300173624005c4210017372c005c7b300170054005cac70017005c005cd37001715fc005cd9900171ac4005cac900172b0c005c5d5001717b4005ceff00171574005c01100172acc005c2450017042c005cadd00173d7c005c0470017187c005cf6f00173804005cd0500170094005c77100172b2c005cda100171a8c005cad700173a2c005c61100170174005c69d00170e14005c5db00171abc005cd2b001733e4005c6b700171334005cd0f0017010c005cd95001700e4005c697001726fc005c6a700172764005c845001710ac26a40078006001e55d80078006001e5598007848a001e30f8007800e002e001800b9b12002e210800b9b96002e3d9800b802a002e563800b802e002e69b800b8afe002e6cc800b8d62002e564800b8bce002e561800b8baa002e2f6800b819a002e77f800b8aba002e008800b9ede002e56e800b801e002e085800b9ebe002e012800b8002002e700800b8ee2002e682800b95ae002e745800b9596002e6d0800b8d46002e308800b80ba002e34e800b870a002e2ed800b8d5e002e695800b99f2002e35b800b899a002e687800b8086002e6ca800b8072002e34b800b937e002e353800b93b2002e422800b8576002e089800b84fa025a003c53d000f2b1c003c017000f34dc003c003000f2b24003cac3000f1ecc003cdcb000f3bfc003cd89000f0044003c18b000f0034003ce01000f187c003c245000f3dbc003cadd000f2aec003cf5f000f0094003c771000f2b5c003ce8b000f0004003c6a9000f2b2c003cda1000f1844003c05d000f1eac003c5db000f1544003ccf9000f34ac003c4cd000f3654003c697000f1a9c003c9d9000f001c005c88b00172b54005c2430017341400540078a7a001e56e80078006001e0be8007801a001e56180079576001e00080079596001e7b78007801e001e0c4800782ea001e0028007874e001e0c580078aba001e003801b88aa006e541801b89e2006e00d801f88fa007e236801f88de007e570801f9a0a01da00dc00d0037001400dc1b90037004400dc531003714d400dc3dd0037134c24d4017848a005e56480178dba005e00b801b8a7a006e3a1801b802a006e2f3801b9582006e561801b800a006e008801b8056006e56e801b8216006e000801b9596006e3d5801b8036007e3ac801f8f62007e00f802195ae00861a7802180b2015a00fc02b003f001400fc6a9003f280400fc5a5003f016c00fc757003f246c00fca83003f083c00fc2cb003f0cec00fc121003f0eec1ff401b9592006e561801b819a006e0658056802f000c00bcac9002f005400bc5e7002f2b0400bcac3002f001400bc011002f2aec00bcab3002f2b7400bc001002f2b2c00bc017003705f400dc6730037219400dc03700372b5400dcad70037090c01840178006005e5648017848a005e56e80179566005e00a80179586005e55d80178002005e565801780ae005e27180178022005e08580178dba005e2f380179582005e2f68017819a005e0028017800e005e3ac8017802e006e445801b82c6006e56a801b902e006e3d8801b8dfa006e3a1801b8afa006e538801b9452006e018801b93a2006e010801b806e006e044801b8352006e0288256802f001400bc095002f2b2400bcac1002f004400bc455002f114c00bc445002f113400bc1fb002f07e400bc1e7002f07f400bcad7002f009c00bc209002f00b400bc035002f1aa400bc05b002f02dc00bc757002f021c00bc27b002f09d400bc33d002f13c400bc083002f) (ReplayFast.packedGroup 3 0x56180018002000e0018005865a09fa001cacf0003000c000cabd00030014000c001000f2b74003c4b909b100161228005959600165638005800e00165648005800a00263728009945213ea002c007000b2b24002cacb000b1dec002c00500132b24004ca2b00bd00160018005959200160058005958e00160038005959600163768005958200163fc800580020016002800980220026006800994de00265388009802a0026004800f8f42003e561800f874e003e085800f90ca003e01b800f80ca003e10d800f8eb2003e56a800f95ae003e341800f8ce22652004c009001f3684007cd89001f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000110000000100000180020002010000000910210000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000110000000100000180020002010000000910210000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000110000000100000180020002010000000910210000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [40, 45, 52, 56, 59, 88, 97, 113, 127, 128, 152, 184, 188, 248, 253] 0x2100000000000000110000000100000180020002010000000910210000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 44 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 63 ≠ false
    have hv : Q7.OrbitH7.ext p d 63 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
