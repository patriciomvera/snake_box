import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e4748b9)) (.fork (leaf 0x1aa25449815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f637c6d89b)) (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c62cc51883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021fc3783f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd0d9a244)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35462895)) (.fork (leaf 0xf61bc35863) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12689c)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21642b849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x13225c4a889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda19426845)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd7da8248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c71867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x120810)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xb215c2a849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb4d62234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee35c5b897)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xc21742a81d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x5602c)) (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbdd742e6)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc568ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x121892)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1a233c668cb)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12e25449883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc6250)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232462889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10116f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd259d338)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xfe17c2b81f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d81f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f2fc)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2bc4f88f)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdfdb824c)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xc21642a849) (leaf 0x12c828))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1422644a889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e434839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcad8e240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xda1942682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1288a0)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xc21642b849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x10ea1b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x18628c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4346)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be33c6384f)) (.fork (leaf 0xe61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10c14b) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b435865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe2dbe37a)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x102a03) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xced96242)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a626c49883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232462889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xda1ac1682b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f879) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe15c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc2d7e23c)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61ac3184b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdf5b724c)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346588d)) (.fork (leaf 0x1b21e42c857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb9d6c236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43b839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe45c1380)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xb215c2a819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5d64234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3446784f)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4d81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c71867)) (.fork (leaf 0xfe1dc39857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374688cd)) (.fork (leaf 0xba1542681d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x6704e)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1f61ec3983b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xcdd94242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13625c49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11a804)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1bc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3345686d)) (.fork (leaf 0x20220438841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021842e859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc4581300)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5788f)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0xf21642a849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x4e01c)) (.fork (leaf 0x1b22644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe61ac31843) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xcbd9031e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21842c857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x114197) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x3783f0600bd1742d04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11318f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61b43584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdd5b324a)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467891)) (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d877) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x122814)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2644a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x129822)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb155b2b4)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x620bc1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a473869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd159b244)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1181df)) (.fork (leaf 0xf21d42a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdedb624c)) (leaf 0x37c3f8600bf1742b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b819) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c460881)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd85a9248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43b875) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x120890)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10e1f5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe45c124e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e334658c3)) (.fork (leaf 0xf21642b855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xb5563234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23bc678af)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1322240c809)) (.fork (leaf 0x13e26c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21dc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c4f89b)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a23346284d)) (.fork (leaf 0xc21742681d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x5702e)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d80a)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0xca18c22825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xcd593242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13625449883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe6dc638a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b234464889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043c861) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f88f)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xc21642a819) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x87)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126645274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbc5712e0)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63d4798e3)) (.fork (leaf 0x19623445883) (leaf 0x142854))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12581a)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba354668c5)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe5dc4250)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b63346588b)) (.fork (leaf 0xc21642b819) (leaf 0x12b826))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x10d197) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c6786f)) (.fork (leaf 0x13224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e31c4784f)) (.fork (leaf 0xd619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3284d) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x79072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3184b) (leaf 0x134838))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc71873)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1b432845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcf597242)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe7dc838e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232462889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeadce252))) (.fork (.fork (leaf 0x102131) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb255d2b8)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043e879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c336)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f23c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b736c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a23346584d)) (.fork (leaf 0x1b21642b819) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x128820)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0x1b21642b855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4b817) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6565234)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4246)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19e32c4784f)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc33857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xda1a432825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xce595242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d236464889)) (.fork (leaf 0xc21642b855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437831) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb4561234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1a433827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123896)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x18620c21803)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3a4738e3)) (.fork (leaf 0xf21dc39857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4d82302)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2dc4f897)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1b21642a849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x4f01e)) (.fork (leaf 0x1722844c889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbd5732e4)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63d479873)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe61ac31823) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121812)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14685c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe65c5388)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21642b849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x117197) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8569236)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635469853)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124898)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1c61ac32863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c718a7)) (.fork (leaf 0xee19c2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17a2ec568ab)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe3dc024e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea1941a825)) (.fork (leaf 0x1c62ac51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1298a2)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25aa18dc73d0e76056a18cc28913850c564f683118d361d4a181c8ad06050c364398989107d0c2639c873702b50c1640a82f6860722ac0ad43018de22b7437942ff90e221cc52342fd93da26643a987390e6e0a240ad87f512d50bee09c8160826304c451b42f98512077a17bc8a7125a243a179c6c10d9e0752178c73513da1d4a177c8af02b50bb651a82eb154e0e0a175c38714690ba639a8a3a85cf05c42b542dd85b60aca16cc45908be077c51d42d388a2133a166c34b068e055a165c4810912019c250815c84c70d3c13142c9946216fc38186de857727bc3a942b782ce1cbc3438682856327644e242a7857e085415742a58d2e1bc2150c20905650a7e1598a9905590a76357826085330024506899513d2287214bc86515de21a2149ca3b13962bf44e34289929625340ad428790ea21bc0b0428388a614ba137c8df04dd0a0648c8913148d04c609888cd04df238c0b04263869a055a130c697129a1a0a12fc1110226057212ec3b50766055a12dc867146904c651b88c90262233212cc38d0726057212bceb71d8d070e0e18d1c84ab070c68d425383863462128c1c31a2d09360e18d1482eb05d461a424b82ea30ca11dc175186108be0ba8c2e845705d46164197832e309a112c1971849088e0cb8c22843f065c610421d832e307a0d0c1a1181107f60d08c0683ef068460241f38342300a0f8c1a1180106e60dc8ba683df06e45d241ed83722e8a0f5c1b9174102fe05f8b84834b06945ba41e9834a2dca0dac1b516cd05f60da8b6482f32d5c0bc817d1691079e0bc8b4483c7241c57a890a83bf27ac3fc896a83b30d2426941d7914e24b448241d58df62b3437c41d38d221be20e8ca3509ea0cb41bf405f80be055a0e7c107145d071e6978d31038b1fec1978a34838734440008d1283831d843b187650ece05840dec8871116291a0ddca2f146a011c1c3802b020d06de17081a38d361d520d0cbfd02ce2ffa0cbcc1b0d3a30720c5cc0b14fa30320bdcc37187205de0c58a310d6905d6614816b1855002e0058be317a5002e0dd81bd03722ea40cf8b9b036e2e2c0d28b7b034605dc0bd8197034205d40058ec51d862c2a005c00b163105d60ba8b26834306845984197832e2cfa0bdc17b169d05de0bb8b5e8347068c5b641bd977a2eaa0ddcbc1179d05e60bc8b3302c62cd20bcc179166d06e65ce8169173d067e05f81b7171102fe0dc81bb033e05f40bc8b5916b62d4c5a38b4916862cdc05f8b34837706d45b441b9834a2dda0dbc1b7036a068c5b541b7834a2de20dacb6100062d8a0d2cb6f02ca2dc20d1c177033e2d720bbc17b02ee2d320bdc19702f62cf20cbc1a1032e2cba0d0c1a103463b0c7608b088347002c58b41a182ea2c920cfc17702fa2d2a0bbc17b02ee2cea0bdc19702f62cb20cbc197033e3b0475f8b06833f002c58a419782ea2c8a0bec17702f22ce20bbc17b02ee2caa0bdc17b02fa3afc75e8b0482fb002c589417b82ea2c820bcc177165205e40bd8ebb1d722c020bdc00b161d05e60ba8b1c82ef05dc0bc8ebd1d762c0a0bcc00b162105de58f817594522c6a005ca25161900260048ac5001505ce0048ac3001505c60048ac1001505be0048abf001505b60048ab50015001e0048a9f001500160028a57000d05ae0028a55000d05a60028a53000d000e0028a51000d00060008a4f0005059e0008a4d000505960008a4b0005058e0008a49000505865158a27148505765148a251481056e5138a2b147d055e5128a29147905560058a230011052e0058a1f001105164ff800a8287269c005413f934a002a09dc947001504e64078006826f203400341359016001a099c809000d04c64038006825f200c003412d9002001a095c7ff000d049e3fe8006824b1f3c00541218d56001a08fc6a9000d0476353800682371a8c00341058d42001a080c69f000d03fe33f800281fb19f400140fb8c66001a07bc62d000d03ce315800681e3189c00340ef8c4a001a071c621000d03862fc800281bf17dc00140d98bea000a06ac5f30005034e2f8800281a317b400340cf8bd2001a066c5e7000d032e2f180068193178400340c78b66000a062c5af0005030e2d68002818316a400140bf8b4e000a05ec0070b4a001205dc0070b46001205cc0070b3e001205bc0070b3a0012059c0070b360012058c0030b320002057c0030b2e0002056c0030b2a0002055c0030b260002054c0030b220002053c0030b1e0002052c0090b12002a051c0090b0a002a04ec581001102662bf8008812f159c00440938aca0022048c50f0011023628680088117142c004408986860012042c3410009020e19f800480ff0cf4002407b8676001203cc339000901de199800480eb0cc4002407385f20002037c2ef001101b6176800880d705e4002406982ee0012033c173000901960b8800480c705bc002406182da001202fc1390001017609b800080b702cc0024059815e001202bc0ad0009014e0558004809302a4002403b814a0012016c0a3000900ae0368004805301ac002402780ce0012012c0630009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9462078d56847708ec12881c71a7109462088d468477103c6aa422f845e08ec0e38d36847710446a2422f881e354a111c223045e071c69a422f8822350a111c40f1aa1070e0e18223086a3402111c4131a1d087e12a821f086a33fa10fc4131a1907ce12981f3086a33f20f9c4131a1507ae12881eb086a33ea0f5c4131a1107a60f4823b036a304c11141e982f630fa0f3c1e7045e087c0f98c1083cf05ec61e417d83d60ffc20481e902fa079c20a41919cca10ac733415f889628ba02fca39142a1334269819d00bd04f60b3819102be04f2216cdcf1ba20f9c2164523800220743fa87dc8a3f062420c451d82ca17f42fd43f78dfe0fda03ec165010201f21fcc00107f10c1e000830f08aa0c1a16cc45105b104de0048136836f0b5c0db42a1857e0a82130c16704c10a760b3829c885310a451c4107820e042a15bc94d056d0cbe1978a34816b05a405a451b8a5628ea28cc0010fb905be0b789a88a2f218451a417382e615ea073c0e7145914564678a368a27232c51b429992660a62288c001060d143e4668a368a1b000c2f7450b82da252214bc297146914164358a348a03219451a44ff82ce04f2227c16d089d13de0b586ac81d703ac51640e581ca28b2074c0e9145913c60b1802e89cb05bc28a41b1836228c20d5c1ab146101c60018070834f069c51841ad835a28c20d7c1af146113462688a388997132c51c44cf899e28e2270c4cd14710bd60b38682800f001c17a4381870228d226fc4d3147113560b98a1a87130e2451a437f86fe28d2264c9c71475131e4e18a3a8987273451d44bb939228ea258c9c51475040e0818a2e83ef149451d41ed8012160a01fc03f0b8228c20dac1f7036a2fc45f48be7145a046451741b583da2f045e281b5175512ae10482d7056906a60d48a3089430d441a98156893728ec4f6873507c912664828af31215124e51782e30096040a247cc6d0e0e31ba245c45d02ad11de00485710b0504260848a2e88eb058c40b85d10b6d074e37f81d2870723bc47b8a46805728d41bf8383064600ac0ae4415882a2d521dec3bd1d1511ce1de8e8883db07b45ee440988122e021ffc3ff172111be1228a7f049111ae6c183951b09113665d87691979111e6e788e51ba1110e65d876f197910e61aa8906886f1c541008161000a057221accf705c233d2218ccc919762a6c65e442f9b0621dc6c2442d91e2291a215c4ff133628d21fac28707ea0582214c4d115561322140c2811215108e51680eb14b6039a20dc5bd10790b861708a2e88330b0415544178d361bc21c2c189055506860a98242833f0e1451a419788b2136c240418b8d261d8c3ab4175913a22640ad410d945e073c535810c817f360c1d28d848017062c20b8175032e069460c81a100162eac05f8bb517822f22005cbc1033e2f2c5f0800b17f5105e0bd8c428317315c62a8417188a062c6234417834a3054112824b03fb05ec62041a583fa105c0f68be1034a067c5e6441797ee07b45ed8bd283db06945e08bc8836b05e45d841a582f202fc5db417983da105c20c81a5036a10540bc441988122e0a20bc3ff172510565178b5100aa2d4a209cd03000e3412208cd3d000a34fa207cd4b06aa3532206ca2f1bfa112c6fd440b9cb60f1c72e43bd877a3a1c29d8e84877b0ef451d41ef9d4e05cc75441b99d5e0024758419f817e2eec0dc83ff033e2e5a05fc1ef0816102405f440b87fe2e52204cb7d145a023c5bf440785de056c40e8904880b1a6c3d6875a880332ec13f8cbc87ff2e340508b8e85e31a6c3d682f087fb05a40ae43f9864e0d4418343f78d221bda1fac7e710890fbe3b28763050d0fb671f84ab1c810fae51b83e915f2233a1f4c8c7146d040637881010de90f9e6e78dd111f228da1f2ca3b13862be44e541d9947213d40ec43e38db228c2106c04d06fd082e105820d02ad0f8612f815d007203b21eec4dd08b612021edc45509060f6625084a302b90f5e237846d02ad0f5651a83850712297c51743d3910a223c0b04355947220841aa8a3487a30aac15a8a9d0f210f3e4648a36879b09a40ae43cb91ea23ec0b043c9921a2b5448742438486298c12343c789be28e21e2ca3909a22ab4265429f85b605fc14f43c3924e24cc523405580aa176451a42ef91620bba1e0c81902b50efe4578819120d0ef67428e8713b628da1ddc7710ed6291a1dcc775148d0ce63f8833912f225fc5234031806228b21dbc38314690ec66398c8884db32ec1368cbc8217042c51743af9472119427a837c875b234451b43ab933a0e1a1d4c4b114890e9e4b78aef12e50e1e51c84c91572133219eca3909ea0cf21bec4c914710dee737816f1ce10de654a82aa86ef28bc16b810c85f703c417d4375902a24321b9ce3f1c8226144c3816086e30434517436d82c21f9c46843598f7a073a083ca2f14d2041a17ec69b05f902860508a2e86af369c6dd434b9c0e05b470443419d220d021a2ca2f05b6041a1a1c7f102c105c60b88e9a868305c474c433f902a28d215bc6af0d2e0ada09bca0d143904ce099813710750aa61568a930551049e093812b10750cf622884c886771fc4099833992da2bfc4b8431193ee0c4219bc6b10f460cd638086f886671c043828a46866338fc2528e40865f21ac5668868864b23ac52341719d2a05c474b431d8d36)) (q (ReplayFast.packedGroup 6 0x18c640d8269922e241a074ca2d01ca298c0744249810e09a4124462f82a200f427481b28c4b11ac6bb8d591ac114de409881702b5002e31485370c5e31643168625001518be0f4800a8c5b0794622462b9472384c22f8e148c53302c0a98c0c8323064451c462782fa28b22d8c5b1146d18960da81a48b930b6c2e44623830e186a310c48f188d187e518803309ba05440d4461d830e1862021c043006213c2097cbe902322f9a06ac12f12e5030606a80c102b5186e0268619806613c230bc19505b60aa2082c1050de504be097896a8c2b0b040c482ac8c2328e40c484dd0995183e37f868f0df5182e034815c8c131bfc34781d48b870a1c2e145639b4636e46e385628c0b27b4094459d8b3a21122e6c8750b9918061cd815c8bff135c52245fb8dfe05822fcc7e10a3117de65d8773197907be6e18dd482f32f040bc417d83de00fc0be45f59ac235da2f9cc6d0e3231ba0f2cc6d03ca31ba213cdcf084e37420f0ca3102ba078401b81b0823f1a444b9811f0df117c67118e328bdf1ddc0b040c9882e1a6c06445ed98da1c5463745eb995e17a66498c9a8bcf1a3c37c811d0eb91796347875b023a1be22f1c5390a5d17862ee875c8bbf32ec3bb8cbc8797373c1e58dd08bbb03c4071850e8bb703ec079850e8bb3054424340f7875a03dc1e745d78fc614622d6c2cf05be16b22eac2cf0559174e108821302ad173e2e684dd1461140651a850115da096a2e6c5bf131a16922e4c2c102fe0ab22e3cc6d0e1a31ba2e2cdef0b1a37c22d8cd1f0fd234822d6c49f0b59162634282f48193032437c45638ac616242b28de70ace09542d845bb8ec216ea2e1c16107ea1f9c2cecac7108504a63b1859c82472fa45f38123025205722e0c2f502b516ee3b38a468b73371c6ec40d181a2032c37d45b79bb2379a2dac61302b502360468a448b6728d414381610fde14122d8c56b1c3616bc7138e371c8d16be2be840d02e214c40fe8341049516b624e8a44853f0b0414f45ab8eca05822d4c6af0d66056a2d3cc9b195d169641f8aeb10810db634787630eb5046e090811b0eb5033e41e80cf108904c651b813104de180c1b645a3947206242d0ca3909ba0f122cfc4ed09ae137a2cec6930eb5166e3588790836328c40d58a7b0361162e14387710b1516664cc84168b2f28c427181510b2e06340d445979462138c0a8830f030a06a22cac6bd0d76056a2c9c6bf099506160c2815685ab0b5415a44578d721adc0ad445588ae11540ab459182c20a1c3f885048917116c245458f946213a40a881a7834e2a0c0d441e183ba07840ae4199806a0664278458d924628da2c5c2ff0ed60a1a2c4cddb1b8636ac6d94313862628dc48b83ce8b0f09f411f41d989b628e422881d88b0b136c1a484ce8b07388471842539c2e37cc12945819ba6378a126c24d1b8915fe6d78dc48af336bc6e0452d9b12367a295c1c71ae514a66ae8d72882735746bc440f8826103a293ccc119a914966608cda89a7095c65544cd992e32aa225cc97196108ae1158c8882f705ec63244379896319221ac17b18bd10466258c5e849b09342968db0849b088c2958da0844707ac21a8d8a83d7071c2088d74838f071c0f58223049a349a0e3c1c71abd07ae20581eb0a5233b2205c3bd0a4e335a1dec2cd0a4a330a166c25709a632b212bc257099a326212bc22b0896322a115c21d045631d210ec17b043a31820bdc1f102f63132017c00f001a058c02682cd005d081e38681f9086d079e2bc820682f305e45eb81e708162fba0f8c17903e2095c5ec437b86f60ef220ac415077914ce1bd85328afb1054299457b9c7639322b6ce3d1c9515ae71d8e4a8ad3387471645679c3a38aa2b2cdeb07fd158e6e68dde8ac3372c6ef455f9b9a37722aecdcb1bb915566d38dbc8aa335fc6ca454f9b0236522a5cd811b2d15261288d68838733840e1454599c6070a2a1ccb9199914fe65b8ccc8a7b32e4667453b9922328a005c00b190114de0058c7e82f314dc0bc8bb28a6f2ebc5e341b99d3e06e2125ce9d0371089674f8ea283fb3a7475141a5834a31a20f4c1a518cd002e0d2800b18d506d60f48c4e834b14dc0fe824b044a06d40d28c168a6f07a4629453583d231420dccea1037105c67498170877b3a0c1de45339d020ef2239ce7f08e514c673e847286f739641bd44159cae0dea206ce5308291026728840887ff37e41ff42559bee09521a5cdf506961034700434b86963832296cd9d0a57361c21acd710823071c6ad42519a5a094211dcd2b047508be694822e881f349411141c7849a103c2088d23038e34ca208c4111a81103e2078d4e838733cc0e1421f99e2087a0f9ccef03e5104e67581ea849b14a4126841319d210d467c44138826341a294ccd30a4f32fc292cca909a73254266cc87089731c4115cc5d043b05ec62441f197da079a0bdc40b02f608ac10e8c0f17d607c20bdc17b1875102e5ea8257975e2f0a0becb4302f907be5a0817c8373095c0dc81ef1d5906e60dc8eb484af095c20581ef1d55102e0dc8eb286f70dec736840b1cc50dee1bd8e76882b1054735840b1cc110561bd8e7488131024734840b1cbd10261bd8e7287ff0ffc2068e0487ff0d2c708425584aa103470142558696383a129c253081a37fa129c34b1c1509461288253038e34ea129c4111a91) (q (ReplayFast.packedGroup 6 0x1792387cc6d0e3a31ba2c9ca390d621c3c2c9472f903e174428b43c9922e20541e4472b891a38ba394ce3f1c82261c07e40bf9b06361405f86008e4b1bec37c805508560dfa391c2e105750dd648b83748deb172c38186f4880f284c05480a70c8a101a38fc00502c1091e13382468e37019c244471982ee0f12389c2e1082d1c3e2718a308ccf284c3334375925a0dd2377c26b04ca29120cfca350712297c0cf46899b060f4c6c244f78d121d8c37f84f68ddb0b843d682a68cfb28b415f866b945a044421c465b887619f22d8c69905e90b1e67382c719c906962d881a50c36318a0d2c1a518f5186e6368c6f151e31621cdcd9b1b32227c51b40fd9c7e196c72040df8cd60df205ac0df01fa056a02bc877073628d2024c18d0c3500b60248057005a02d2375cdb71c8e371c71b8dd90d5a19ea374cc47086e28c463b8c7903ca3164208437986f20ab228cc2bd0ba60aaa0bac7e302ea1462373c9ed0e4e04a42d5875a85ab082416a46e586961b8e6ea8dd7088e36fc2bc46e1857e0aaa192c8e90649015602a8a2e8dbf226c51b46dd997609e465e45438a9a09020fbca3b0a7207da29ec5430a7a32ec65e8cb31536329a36dc2bf042a0ad2328ca3b09622b9c26145698ad215dc51c456994260aaa2b3cd83111a3612013c485035e06a401383d88acb15942b443ff87fe15a2117c3ff0acd07ce0f9822e83d307a463d45b1834a31f22b4c6510ad109463288e28847708ec2d882511ad51b6611d8d668daf08ec6b242559bd2095236aca3707961c4c387842c8cd710ac51c45038a0628d44d042c7858e28b2176c2ed0cd516462c88a348cf32ba433c44ff9476085c27f46d3857e174c1574669913619a22c2c585147118be162862e8baf204c2eb44e189c228e20ccc34f033111d62de84748cb712d432d46418c8228da324c64914711a1e39486870d6e0bd20ecc1d9147110de29a84368d9712ec363c57714711b064ec84ba8d7b119c23481568d731cb42584669942619a235aca3904c61abe26d84ca8d5b379c12a404f809e13c2355c0d502c11aa638186f68d4f01340854245842a0afc12246a5945e042452e810a8d4715942b346a1873e0e8c5224653843a19541d881e518b10dc6517810914be0dc2016c02d0076091221cca2d010e108a1f8cdd50697194c6f2834a868b245c21c41f598da07d4637405b945e01441a2405987e236fa02bc05700b60912024c04900b209122fdc7030bf5048e010801f024628b22dbc5b704a90e8e6c183a31b090e7e6c28d83073e16062178a348a37360c5578d84874721dc1d18a3484a7160412943c190360f020fbca3b03ee2acc28d469f8eb22b5c3ab469d945e0b5c08440538482014c123468b994e11346578cc483e328b45e081f0879b099c1e642bb8c261ce415d4685997632f42218779148d19fe0ce800d069e00d433f45ff89b217fa218cccb0862329c657468381a205821dfc917113618c41df815a8d0328d40cf8aa5076d09a644d82688cff055c27845f78bee177c0b044758d6611d21d4ce3f1c820fb41d4465b896605744c2865a8cfb10cc522467b8ca2389a33cc3bf120e206c18d458589fa161233bc6450c86056a33ac349146919ce191815c8ce325d456c896e8cdf1374240466d808e041a047c08f145919ae1db82eb085607144b543d583c60f52334c72d13b2273a333c73513da273a332c00308420572331c25f0cc3011c085465f807203a232ec0a1013e0bc232dc00302c118ae3fb8518880f075c496881f080d18a616282408c4f052424043a1874229120efc99903bd171601c815c8ac70b843ad4007822a001a29bc64505dd04d651a842f1b19033e42280cf026a058227fc9ed098d08065178111012a04220fccc6d18de07e4100815c80c706a403181aa80cb0904032824482b3045408b8a44828305040ac84fe86330164024823e830f061c0d4423d947627b418c4239847a08e424041f182f207c40978bd0886b05ac0b0422b8c9e14dc28c417d8c523164516817d178210d41d88621045506460c885c50c56364c6d28d8d0ac516be0c885ae882b064420a45658b8a1592129c62b0b8a094a204c19108110d2e2e2834a8a6b18a429a440f8b62103a0e3c6290b62189c0e38d78845f16c411743bd8c52189c1de8cda847716c411d45498b6215220f4c62903d106d631481b482f7189c314817a834b18a40d241eb8c5216c431381ea8a57189c31485b10a55134e314862709a50b3631486270599088e31386290b62088c6cf46598c4e18a421a440b8c52189c20546578c4e18a41de8cd48cab18a4313822a843b18a4313821c83e318a431381f082f318a4313817884af18a43138257196114ee005853a849b18a42d88627049915f60c8857c86f706441bd4533832214ca206c191081915a631585688acf18ac2b342558b8a09521ffc5c51bda0ffa329c62b1c3119463158e1a8c9f1fa451b464d85ae0a820c9c1a9004e06ba0c7c18f0326055a325c19b033a055a324c4cf1516137a323ca31058206240d445d78fea175a320c51315d6143a2c7ca31007a0b142c7463f997609f465e463d94761cd44f784c68c7727b434d875a8c730b5c15746378c4e18a410e83b1091d1386271818909962aec270439185820624159438f871e0e445224635925a2442319c08f079d) (ReplayFast.packedGroup 6 0x1543794071808e01c23decc931936112c3ea47af9b92376231ac6430c69103e64982cd0a4e1edc207427384e609c41c7467f997632f420087ae840f081c6364175903202c40ba45458022003c33f423b8a8a08ea3afc75f047515262a28548844b1d7c2a4417182e208920fec17103f915563de85548f7f1ef46dc47a98f7a36da0f4c1e90f8106960d287c08ec3337c3b0478b98f21efa392c78b14710fb60ea8724840b0fb410246038c0628da3bec77d146d1cbe3978a34845702bc058822a8923124471740b5818e02d2399c4ad095e097a31ac9170c690c4639986130f5a0c42336ca2f022619b232bc7a91c810c7e18f8510881f195c2074809901238fa2dbccc50a490ef66e485b683e70ef40f948358c1a236a418c0f30c811f0e43a85cb10d907361d8844a839707340e5810c835b06bc52c81ac8dd31ba43df41839b1e1f0a0a3ca310582060c0a347e7889a33123bec7e711ea1df2417c5cb0ded20b64898927121d180e30188fb0c8120ae16d82b48a1b172c28648298fce21bc42143fd9c7e39041b984b509660ff23f4c7e9145d20961288e368a37031c0ad41358f86146c09a48239aee204a273c15109ce151c24047d58d1609b466244538faa28ba212ca3b08a607da20ecdcf1ba210742128a44835328c401e81a883ef07dc51d472b99ba1d82248c72b09221e6a410cc770f7d205e2f685f6840f081c63748139b1a1f0a3b4ca3b13da0c241f2460781421da228ec6070a39078651781e104be1a92408c9170cee078a405ccc51015203e20883b0901b086410d8156901735dc66c81f31ac120263f78e40900f0ec464e478d87621332239cd831b0a159c4448a46886b373c6e8842708690d062398340858f1e34163470d9ac635da21ac8fb0869081671f8e4100d2261425982050e1a0572402c4cd0a4d200e6e180919b1a1f0c6d9408b811602440d7411f8192047a400ca3506460e3417547b38f9600142fb470d82d21c32345cc9d194e1a2c65787b28fff370c1f847fd99b207ca3fdc3b1193a32ba249c09f09251fce2a38a448d570c9c288440b8816103a08fc11f0d551fbe25984b502b91fb63d686088fd708c411a84808d4b0254352419980960662349c693130e25b2329c65302ad00be01a802e8fd3027c08147e580aa04323f0c25d0bc512ae15f84aa8c4f14e4313452b8a5607ac16387df88d635622f0c7650bc11f7629482c68fb71f8c31547d9858610ec0b946b99476276435c44ff842a13fa3ebc5ad0f3517e63f685f88fab056408647cf98b21f3a3e9c2170e6a0af415547cf8cb21f3a3e8c42702ba10866e784211ba11f3e1d8862107351f3607b82868ccb373c6e884270cca0f2a386c70d0e2a05823e5ccbb0f3e32f23e4c16902c116ae0a88636820b04740824031806216aa3e3cdcf083a37423e2c8d706211ea64be8983148d1d36143874c8bab26140b042b9857217523cec7650ec616ec43d8160819b0334379465384ba0fe2298c531068118de2a6848087371e745d5865283870e6c3d481c283230e6c3d4819082fb2eac3ce817c8a5b1e745d58636858f0e6c29641c78f3a2eac16381c6877b2eac3ce83bc8aab0e6c2aa435787360d5a0bdcbab02f514ae5d5879d0a55134e5d5879d09a50b365d5879d059919665d5865888172eac3ce840a8caf2eac3ce86568cab2eac3ce8654843b2eac10e4179975605e21d8c79d0761095e3ce8bab04ad14ee3ce853a80171e740058c91194909361cd879d17560b1c12641718f5205c21a0c7a906811f0e1cd8da28f831e7464747bf8f3a32323dec39b1b491ee62a68539096116ae02084f0890b1d8c2d5422382a214e4240408d890a023404bc481012e12120f5c79d07362eac0f5852d0f56088a3dbc26d194d1ece6638c9309991ebe13a8a44867b28e4250833c8a4b14940f94147946200f45188147035313a40d446c19476226c36047ab9ada146c6b747a99d1a27e474747a5996a10c23cfc27d04f205720fbc21503ed1e76641821719091c6622f87188f37122453f8484805300a40ae468180aa17443404799810e11ba18dc4750635063633d8e36830b06340c2478d8a52149e293840e8f17122c32584ca8ce328d44cc87f1103e174412d424982a2092209cc4590a721762096c12d027219c2124c2c504911e1e5d58a2f17a604bc10e413d829204f20f8c1f117551e1636b8d7a8bb313742ec451388b207da139c25904e60e3a1f4ca3707d22bdc2894781891619223bfca3908b215cc2d1477d946e245c1d6477b8942052424342d5832a0b520c3ca310066061a21ac42111ea10d23b4c05502151bae01f803d108516be0f98cc519b103ae51680e901d62474319421f828e12020f9c2c703e5070e163853d196a070c664854919ba154410f83570dae15746bd86a31b2215ac6d286eb0b5d103e163840e8ec30b1c10f4545858e15123afc2c7038507ae16381ea8a570b1c2954223858e088a21ac43502b91d7610a82bf05551a76517809f0d391d4651c84510e9f1374267474d946a0a5c2e585908e9728ec4ec889509910ac651d889b05611d1e518803d0c8d1d0e10d83b5013601f239fc14f0946121a39ec4471b7d17a66648431089a17a22b1c2ad06f2158a398c28707ea16fc2d2445f88be28e2354c5cb0d511c7651c84e30312132a2f3c5e715a2)))) (q (q (ReplayFast.packedGroup 6 0x214e16688528d171d84255868a8d4b28bc08886a48caf195c71f41ad835a28c2434c45f08b213222d8c0810b61219e5178bd3025e1962432c45107b2176242aca13102104f6245813c90831db42c542299ab208a240eca3507022ab417541f983f228c424740638e6a131a014c1b100c600a230fca31058a187a31cc2bf041218e23dbc81d0ced14965e08a2d145e2f4c097840e83e707c429a8c63104210441d887bd19260b340f987b70a4920c632584aa8fab276443047d38b76220c0e0479d829e128c241471b888a0742314c54105cd1806040848a805b099c01645b182a218a206ec0d701ba053c11f43978cfe0e5c13a420b94760a2410543a5874a1802253c4a7095a05622c3c71b0901076e4be816e80c301a403081da89ab0a242d843b7829e09e411f42f5929a0bd203bc3b700ee0dfa200c0870b0d0e861ab855c871b1dd40b04273871a0e4c139439d8092055a13accbb197a10043e58275073a0e8213bc79709a909ce13b82728efb22dc45c859c8263276409846878d321a1a3a7ca3b0e5a284c158463d8c7a0b8a3a3ca3b0e5a1c764ec84b0805b0f34016815c88fb11f423d8242841727ac1f2413d82ae082c09e463d8c7a28ec5178051088a0b6c08180a105e113564908a0913aa135220dc81b08351c4e033823e8db709dc11f46c183021d3a2f0c3c7099d0d9617a8153090d09ee1b1836501d109de13d827702b90b8e517805105c61782227c117089d1036727840c8437086c03e46938f3e090a016c0870059086610c821b09411a3621b8821091d18f631e8a2e8c570a24315463d945a15d62b985748baf053c121806b090d099e13385d68b131a342c445e784be108a2f0ca2f088a1fa22ebc14f048515d60ca82db0db5146e4a585d6896312ec57f84b08a3333143b045098ee61c7c3cf45078dae2102281c7a10eb5134e6e18d6310d1130e51d8a130d8110ae2158a38898328b45e08786840f36442aa4027947228c4013817f040e06fa24bcdab0af10f76293844d081d0e4620784d3089a149a103ca3109ba28c415e820686eb15cc44d8a3a85ef1dfc51a42378d360324045c75301161d6a013ca39004e08dc2b9889b08b207da114ca351ada10bc3ee42278a3e089c11480fe849727b434d83150c760324045c0ef011508de013889b1475081e0a881ae840b177c31f820683cf21e43ce4191817e05a4344411b946213740a8864681ff28e4131871c81ab092c0ab409d946a35bc235882280df0b841544027946201bc51c8027106a10ac51d811b09ba27dc06a8a15098216ac36584c30e6e252c04e8a2c81ab28c451d811b145a03541aa861108b616ca06aca311476046c16084dd0312187c24b89f70b421e6c51a892d0ff21a4c3be406f945a009c518806f10ca046c51d406f804e28c403780d50faa03fc51c411b94261cd44f7863d0976117c2d584dd147103fe51d89ef09ea2aec25b8a35122e0bdc40f881d061216ac36540d581fe21940378a31004e035451c40ff90ca28ea06ac9ef157606243e984bb09ba16aa037c0d50aea01ba06aca391462140c013883509ea2aec0c484dd147628d42d589ef125a18443e9835509920dd4518861505c206243e989ef0b6620c400085010d1e179c15d80ff0a3501be50a8a3a804f28c451c8835004e035425b8a3b142a01ba06aca39004e12dc2608835147610ac518857713da16ac32886cb12962534516809d94620c2439c8217077e02d406187130721022e4b980d502360582013ca2d147220d451d8a31004e1374509806f94761cd44f6849b0976117c2d54027946228e426e80271ab205443a34027946228e401381890582137430f806f092e0f12037ca31147206241608151011613740d781930c3e387c6f08cd11c9e38bc41a8e79085636fc62381b518b2318c51a8d6d085e07c428f86150a32104404e806f07ba1e2c2838237045a142465d8dab03ce08140c845b394620b040c4861f0a31125e24582130831096e2e986e0804f28e45188867004e138412d4027804e28b224ac2bd0ba60aaa12dc34d069e28c40c48518804f28e451884dd1462219c1608d591b5628e427a8a35085e393c0c48cd11ada2aec41a8e79147636fc62381b518b2318c42a8de103e210443c586150fa6387c19885ab004e0b8448b8a3909ea28ec215869b092e0c5424a860513da178405085b30992057c4b2825b0805009e0a88491004e18fc0c848699aee0242433ca39106a28ec39a8abb1462284c26e85ab0ca22bfc25d41b98bee000c3e5417182e206e2432c8351471218e04a810a90c30a2433348359462116426e82228efb28d43e188350a011c5638a86f284b728d440a877d0c060584143825a90ab0d542654853889a1492418c60d11c620c43ac4105820a1d6a41dcdd504a920d61378834906f0854415474d8db235ea12dc5cb04b5194e1eb86528b671d3451a4501946a0a1c2d985cb0a0117062ca85c08e171a6c06486f90e120582218c59502b617443d68416849728bc41b41fd83fa092a0e1c69112d9064662381b5034a324c64f8c9b196a10c439586d71af6002c29e85490aa20d5c5188191038635dc21384211ac207e441d47098e121c2c523482b858205fc415484b82f21042420cd7b107b36443d4483b8ffa0ec43de46e58afe1b9241bc09b02151f562b98a388f83) (ReplayFast.packedGroup 6 0x440681851125074651a87ad0b2a19dc0b384a1111e105c11b81af80aa07420d0c2e3032504f62bf86e28107190c32287d480f72664218402b8056252c4a686768057226c015854d0ccd00ae22c820f013e15642b989ed0a5e0ecc1da8669145a099c09e869b005615cc10785590a5e0ecc1da8a2d027a1a6c3d689ed0cd2191432187351332146c1e486770b2a17040af82a50342015412787e8805728d42228083085600ac516866d13da19a432185590ae6059c0a486770782148437487cf049e09ac13283cd080610fc0f685ff00f5020e51a84450cda1eb413381af02ba020c02a804d0de20c0435f88c11461020e51a8323088a027c3f4810b103a0b44172824f022e01e4042808304921e6a015ca35088a055c250804d10c600ac085424985ce17fa0d7c863049201541808a30827b06bc09e436586ca0b8e03f8480835f0b8c0d78a3502be0f2233cc02100320afc1e68087041211ba315c5d103ae28b4452430381620c0c31545178ee6183c34780550eaa028408541358f1219e2065c0cb0a2d027604e81351025232651a839907111b7e36f8a3a8a5328bc12f837686872664178863b13da1a6c06480ef0bca0d0c4bb41839026060c3d58528918f149c462c8990e1e1eca1d7ca39033a0eba2c8c30f09010a5e51a8287052e26642e585908a070ee428182fe918706940f885349183122c2d047d591361f52261ca3b0e9e2bfc26148bf851228ea45ec6f515ae1aa245dc1fd0aee05c245ccdcf11e2374241acd6f146a152c2a887df0dad0f3e1e78834916f044c023810e831f084c1088157094200cc0c743cf8c9e0f3a0bfc17f05b90dfe51a832706fd0de60c48378916b28d422288b380a20c9c27e837f86a20dfa458cc59091e20da457c87b0e5521ce2f48cb30956329a0d6c45903591dde0af81028a5b14b4266472f804a05720becbd3145e28b4097817c8a9f28d43fc89990e5d152e2a5854f0f5635ea2c5c05109fa0dfa208c1f108210ee643988710eee0ee42c544cf9472138c26748ad8222025408740cf81f6033a455c86302b920de63188208ddf0d342884629885620da2cdc7ad0b35029605286ef0c51080e10187071461229e10488a5857e0aba1d6ca3711220eb2451ccb3199113de34784f6900b14b44024823946a35b4217882289ff1c3c27f45059232244c19940cb81961412450c0470701227e51a8d6f017e1542123c14f048d06a65188151035108ae4a587f5045522762a6853909610c7e185831e9127014c0c946af8d5e28e2447c42b111d21b61a48592906f05dc1be42d389b60b4a0d3ca310dd621141e381a68d570c3c35542838aae0a0a415c75b01de1d4a40fc1610bf6032c37b433f94720d5426784f5067d1f262a68539146e226c25841c3930e070a3c7c60d11c6236a399c9f70ff225b2290c20f048513fe2f987c903f10b0e399815882e70b0c0b942ad85c21eb415644fb93ee08da022c04502191126224847689df13bc27d8a4488eb11d42b98a2f106e28b223ac47514761e3c3218645145e0a24516882b09fe226c51b44758f12190c322878f047a0dd451b4407842e14821fbc2bf0ba60aca0ebc2e105b61662062c999114e24b440f8475018a229c4968a39145e101c40f87f913d628345038a15112606240ca8a310ba221b42cc83f710e6075a449c6170ba2166417082a888eb243c48b8a36864b085c15f889283af1e9c143860d064a236a062c92d1472207c06380c503ae28543fc851708ea1a6c51882d90b45225e22f85a28a43148426348938f120aca435c3010856133a23fc63915161932234ca3b08b215cc0fb41dd804e13420d6c64f0445022651c846906f901ee03d808908fd0536518814d03ba06b23e7c1c5129605d2296c1f10f9d0e6e296839b1461214e39f8aa10f39210607d80f10ea901060208a2e83d307a463681a5036a311c6228a8d18dd0d9635b83648fb7214c0f9473181521cc231ac8970c69195632a886a831f00440c744d581521352315c0af0c551dde0a588408e77284c13442f58e760bd2360c6c114711c6e38d8a348dd3224c3ed42618d7609821fcc3b307f109de4c582768a131ddc284451b9142146a024c353009105d605581748d1b1a343744899803a00640fc44938046007c0fc41af892628ba0c9c487032606ba012c389004a0dfa447ca3906fa2a1426f41a7834e28c2445c88b1475223626d864891170c2411e47259472136c392406380c628ea12ac6e304a91f3e3e787e68c1717ec0ea44b1896228ea0c9c1930c150cae13e846e860f0cac183449982be1262443c3c70995203e0bb84ca8833148420c47e798b228c4622848f101d13ae27584f302b10a4e51d872713da0a4a21fca2f022e10fc08442f58d6e0bd20edc98f03b512de25e84b7033d098639d82608597057418b82ca81cb28b401c811301c91ef63f387bc832f054c1878196910b375c1a5404182ba097c020810c91070964176487f945e055c025810c90fb1d0c1ce45238c8a190c177c28902b60bbc291439d89420e72431ca2f0222218a3e9c92712111b0627e86c08f631ec414c47318d2e1702236c8150e610bde40a82f683831f4c44081c087f311b41fc418f831e013a43dcc9b196a17a243cc5730d951b6e2a086da90d707c429a8c631042327412b87e703e5190607180f10c81)) (q (ReplayFast.packedGroup 6 0x440068831145d00b651b8a2d057e083c50982091136245c09a87c9029a00b4291426188b215643f0414d829a0b5c517414d8d36083c1048a2d057e0b54289889b122e04d419182b50336067429a8a13068a098424c80050d621eb428e814c84c3284c44d86310f92245c1df828904c21a5c0a982410102122c0ab8365061612e4241808507a914d644d8a130056190c322823c8a4728bc222866c8a4310ac324451394260824518811b031200cc51b889b122e04d413c87c90b61010e0ce8042887b114427a8349111908ce21e8388841f28ec10782328a0715043f94045945e044c02244d588a21e6a267c45f0d8113364b681c30ba907c60f888210f16186c20844a590820582246c52703f21e3223ac1cd0b5e0b44231c26d07a1115e410862d02f1112e3c6862d053d112651a8323119110de02886f088630154180420d865a111410644078e5620d2201c3830bf5083651a84a1041a055a1eec4110f19079e0f3848487af24b445488da87a3329c3c640cb86aa0d2451a892d01950f362438aa1090505e60bc88210f16186c42543c9849e318c3c588b1188e212a1d8c27d100e311c24741af8a7606ba0bdc24f02f50e6e6c987a886f3364c3df43479b2615521a1c6d90a950c0e36c8d7c85eb1b5c2a542e78dae35f2172ccc70ec10b4666387fc83d307a464f42cd83d23282005c1e9001506960d28c9e8563069465042a5834a002a150c39b08950a7e1cd84cc84fb0e6c64e41f183e210da0cbc1f10a6905e60bc8436814b065c51c40a38146029213cc8c1147109de32a87da84d7205431a42658d621e8c3c9879082cf25340b34257868e1aaa124c2df089108ce2898a3a83c31cdc26a41db81560c0a0e8c34f033a00c20dfc45f080d05f60be8a2e835f14f40f041ad85820de20beca39035e06b40be86450c860a220bec26502fa15dc0d787950e5a166a0d7c1db03320b6c0d6817d151607c429a81a508be33440d7875f0e5611fc65381d10d1a311415f83f7007a05fc271834d046606cc0df84ce83b709940be8a8b03e214d462c81e903b6086413241db99a206bc3af872b1162328423f821e82fb09940be8249188a06d40d28bd302f21a3465081db091e28e40ca887304761a2c26083b0849317243938795142628e423a859a82fb09941248a3918b207a4132818917a605e429a88b103b63284439823b02fa1a2a124cc5903d2123c0978c45036a22c40ed8bd302f21f9c1248c9d04761d843de8bc104ad0786457875e835b06b451c81e10ae61d3c51b41e184ca06b43588a39146e284c396889b0d7219a43dc8459042a27e429783b30e86284c3ca872d057e192c0f083d0835b07c40d6864d0e4e329c66882650a6a06940d7875f0e56074434688b1188a0a7c2e48a15056228da0d6c26519a228e423f8189032a329c62288c3036a06b4458875f03a21caa132ca39146200f408d424f82f214d2124cca1193a1e9210fcca7089a228a0f0c6450c86078414486868433284c0f6c7950e42166c15b81e18a6e284c39a89ed0cee00ac4a584c683b7002c650853c83a3328465985e881db097c07641af835a0b5c15041ad994e002c29f853d089a324c64f41a7859a0f72073c58d01cd065e2288649091a1e6a0c0c9990d51059e34b81de820f162c51a40e1820e1c8c0e740b993321bd40e981608163118c313402b945e00ac51c408380d6090a03dc0e301e61d62015ca370ae61cd44f6802b00f628b43a1889b016201ec3a1889b0332190c322886107ae153431e84db0b1e28d404181670d320bd40cb81568163190c32282890f5a1a6c22c84db105602e44f687350d361eb441584db08b21914321886113a227542a68289142615cc3d88999016219dc3db80830bf220b41a785930e1502e63d68a35088a0d2443680b90856137a05cc69b023e06bc20b40b193321cd434d87ad105602c439886bb02a60d0c08f84a5090d020e33b85230002193c313815680f700ac39a89ed122e01ec13b84591136190c322886105122744041851b0f62205433b84570d320bd42c4850302a616743278637078e11b441587ac8107038444d86450c8621842a68289010628b448b807b00561cd44f68a35088a18f432e84050f5a1a6c358882b03020bd42c48153042a090c13e8279017217ec0b083ed000619ca0c0c63d0d62190c32282890cee0f043e785f9029902e613c80b9000a198c284414d8bf60fb2070ca2d0e86245c03d802b0e6a27b41aa80e106aa116448b807b04ee00ac39a89ed029a02a4056894d0d320bd435b858902a614e444d88610f620f244e885030b3a193c31b8483078e11b42d2882b0d921e840ed83c2829b146c33b40e1946a18f425082190c86191444d88610106059c20287ad0d361ac4144815b0a9a20ac0a487e30bf2090c2ce87730d0501ee041807b029a146c0c080ad01c221520c0c08300f60534015851b14621cd44f68645113621843d888150cee28b44ea89d10d32054426e81ad058a140c0d3414d9462060451a844500a213f43218645113621841bf8139145a153443e845909ba0534162821f00fe078203dca31005615cc39a89ed05e203640e887350d361eb4415851b133201ec2ca85e5129a03241a18161130a04e20e8ca35088a191444d8861027228b4144854d08b2054426e8743058a012431b807f03a2) (q (ReplayFast.packedGroup 6 0x17e2374c5af118a0f42371c85f10ae243236cc18d0af9168665d81a689a716e429f848d09a510de0f485a0859b115c16643d1886e09b613683d105a11b5e29a85230f951b0635685b90a7e1234360454f946a24b42a74461854613fa12bc4610766095a1a3c6b90e7a0d1a04ecd6d01391b561988e2f0be11b261f886c1854613fc6e146bf885e135235dc42f044519a62178090860f10dc23141cd992607340fc41c787660c1a0d3c277034e358c0e3414b817a02ec0a540ad947602a405640ab815602bc3344457829a093c22b437b9c920dea206ce49081914ce72385328afb391c20643039ac60c0a279ce4f09e51586727857c882b393c20a4207840e15821a3c3470ac10d5e1ab85608abb081c2ae455f840e157a35cc3470abd0de640387a48307060c1bc43e3830636d2111c8131b69072617081c904450ec61f18a30839b0ec40e6436b87620daa044c0891471112e225852c8baf175c51643b182f60ec235bc1af0b25159e64981230c7e20120dec443037a1eca201c7010e0a100a0bdc17b04310be606282f8885b1e9c21643bb87ce10b43d386f886d70dac0f281f8871b0ee434f414b9b0636142b3814b07760e345234133851204ca355c97b09ed1aa634d80bd08e61e9c37346979476226c4ec84c90d96225a13ec27d195d1a3634d89990df91a2e30687650d3d17ce27684d70c9117be3b985ee8a5731145188d590a561f7424985f30321103e6498c45194e0a7c51888c7081d0a866df85b8843b136c20f41f9992631140f88c9b14620a8410e81f888eb19ec2d741f98b5e18fc64984750b5e177c0fc462b9b86148c048417f857a05fa0facc9302f2326c10e82a108ea16bc0fa867e827304e451c42798e6a1eb4125423d8c561ab2111c0550df504e627a8750815b02b439b823c826709e40ad4127824e04cc4b6407f88b228c4111813900fe13740a88539042a062415e8892899b13343cd42798fee09e21f1c33307c6291a2c8cc930fba14d429180bf0f961642343c83d079214d429187cb0b5d1a0e17082b287bb31641ee4591824607aa22ac2130ba611542c8467b8cf628da246cc93084e1084246867b8a6e1b7433245138bca144a231c51908c60b921eeca31188a123c1ee409d813a36ca33cc5cb0d360604331817700dd198e4cc869b060102260cd8088814b192c131830f014917a65038a0d148d138671285e8869f0aec0ad4205947213840c4834f069a12520e6c2050cc6073431082a08ce703ec34f466d8e720c24334c7f50cd10e1615e83848cd30a24333c99904f1198e13682048cbb0a24045465593de26643fc869b051225da326c5cb0e2918d61dc8562840b329c65785af040a11d210cc197043118c651d89ef0e95104e4ec872713da104a2aac5311175027604e85548c4f1a3c2b145c5912227dc313443981d210e42e2462d842e1d5a315c4350b71189e3fc892d0f1d189651c8575145d17fe6e180bd012105ee0bc862d02f517e629881fc8bd715ec2ea83311c5d172671185c88b2735b451a842f0aa1160e6ac85928adb160c722425184a215b22f4c2511c71175633d856c8b9319ec71c45c19b92376a2b0cdc70ac114fe6e38dda854b0a9429f400b801614fa29dc53b0a7d14f6152853c8b43002c29e457d9cf215f2299ce790a6514c673c853089e739ec2be44779cf614c2204ca1314750da6359862a848f0da412343d3881228ea0aac4f308ed052e0aa814b11121db41dd83d280870d4c021443d887a28e2150c27d0541078605681e08893112428e427d83e209f20bdc17b104116561ab855e8aab35642aa45939ac2208c6d944778ab611da2c6c44500a222b2261ca370b1a1cb42618a39145a15d4517458f89b60f1c236458d88d228e2283cd59146a35b4217850688db245c236458b9782219a2c0c9890785028e05185268aab3584411455397820e420fcc5f30e1e07e21f3c3e711721c2436a454b8a72152c165451d9ada28d43a6851c813b358c6bb809c8a9714e439f4537997a1dcc65d45358046008405f40bd816602dc34440bb817602f434445238032006c05f451d885e20f20fcc71f03f1032e3fc80ca8a2720ac0b041cd839a09b227fc1831b65115e631845687c726241f144d590260de2098ca37112a04c2224c74d079100b66b0802c886f201c0e6402d860600b2204c28909350d061a08e4f081106165188157030a187a20fc3d909a9104e44d89ce8697329c39385ea83df0d2c6df81ee87ab378435643c9907a18941cd426d84da16ba1b5cc9308e904f609e834a86cb111c6df8dc2826304c451b431d805612c2106ca3509ea0832173c21f192621ea16acd6105cd0ace02a8436855f1ac43f642a39ac6104a14dc25d05050a2e170826084471374111427993da0c7209ec13d146d01ae035871284c30acc54582ae848f0dac43183a4844316842c040bf817e160210cc1f11162311a107c48f10961e320a6cc590791028e27f878c805b20f41cd87ab1aed004e0098573146e0dd42bb874714760a8c14d828b0ade15c448b81350f92091c51686790a46057401686430c8a08f2016c917068a12640f18a2f013e0dc421f802d02b20b0c2a9841f014500b62768448802700b400982170442130c51b4013805a083c0a682610026066c10c827914610986107872d04c2130c51b414d945a) (ReplayFast.packedGroup 6 0xf3c1f7864f0182210a1faca31145e1db41fa8917102a19e42e143f5946a1d741538743033a066c170864b0ca618ec3a4831287cf212c1e841a189ba05440d085d8821b28bc4048047022604321ddcd6f076b24b440a89171122243a042c0850e5d09f65e9814d18b2219c13e436d9c3e0cc4312427d84fa18843fd428b86da0afc145433580e6009a15bc4f5065a067a11ec3471b7e050c312852304790ac64968815122e17143fc89990f86170a005ca390562205451b800b15aa1cec234400b801611fc51742b1801628d4009847f145d002e0058a38819b0a1c1fa85a50b96033214bc3e7105e0f2a0e0c8630d0608020d8c6ab077500a63d38334801715dc51b800b08d22bf45038a0d0051050e6df84d5040e1894356853f1b56200a098c6c5117900a60c484c30582245c4ec8129146a205415689990e4e13744f6869b0c0a18ec18a8869105602ec14382970ece0284268802702be16ec32788450dd6050c0d886f30c9a015424288630216001401441298efe1d442d140bb89861a6c1568663025201be41585cb0b85002e2348727146228dc48b89ed056e01bc00588150a36266449687f9018a1f0c0ad87610261002e70f8de11ab2130c62c844d194e002c62281b51462123c41b82b105ce15242348a1319a21cac17a8dab146e2bf41da85af005a01bc22385950d4627645038a0d145e04bc5e98577122e35bc05d85f501221ebc35682c90fba15fc1f881c10bf10b2662c8c451462123c6538bc10721070639382a70eba0b840bb86050c7604c43a08745059101be2618a37146211a45038a0d145e04bc5e98d591b5631140da8c59091e20dc15882e714263344395844d15fa0ed42d7802d0e4e27644f688690d36329c005854905ea15dc70f8de11b7e0d5c35185570c820a8c27f8dc30a7e1ab403784151ada07046e786030aa6181427b897b0859154e1e5858f0ee606020e0cde107e207042fc44159c3e10bc6df8dab1ab237843ee8579110a07042fc406f9bc236fc6ac8dab188a06d42618c591462123c41b82b105ce11a45098cd10e56113451b8afd076a16bc0168577140e28345e98a2f025e155c32082a309fe370c29f86ad1332387c653800b0a920bd41ab86a30e4e27644f688690d3638bc20a8d6d0aa60fc46e7842707ce180c39486251376199c42d86f702ee0f143b1806e8aa715dc2fc89bb0cce216c33182e1054d1056717842f1bc2356462c844d194e002c62281b51462123c41b82b105ce15245098cd10e560bd46d58afd076a16bc01683570d462f4c4ec85f50122370c29f86ad031a15ec2a98dcf084e180c394857d082a22ec1a08e430be222142bc87dd17820e422a9ce2f031a15ec5098cd1194e37841f885f1081a0dec45d83410ada094c2bc85530fb91dce0bb83c48c8328c4668848f188a329c62c8bc10721155e70f8de11ab2130c62c844d194e002c62281b51462123c41b82b105ce15242348a1319a21cac17a8dbf1b5628dc57e83b50b5e00b41ab86a3140e2834517812f17a61c9c4ec89ed10d215dc6b78557017617d40488dc30a7e1ab40e085f9110a15e43ee8bc10721155e2618a3108d22bf45038a0d146e276405d8d6f1b7e284c6688dab089a329c6ac85571b8602442fa85af0ebe2f4a2abce2f1c3e37846ac84c318b21134653800b188a06d4518848f106e0ac4173854908d2284c668872b05ea36fc6d58d6f0f0a2bf45038a0d146e276405d883d06ae1a8c29f86ad031a15ec2ab8dcf084e180c394857d082a22ec5178bd3068204bc72185f1110a15e43ee8bc10721155e7178e1f1bc235642618c59089a329c0058c45036a28c4247883705620b9c2a484691426334439582f51b7e36ac6b7878515fa281c5068a3713b202ec41e83570d4614fc356818d0af60fc42f8840d06f622ec5178bd3068204bc2b682530af21f745e083908383155c0e043b59462316462281b5091e20dc65384110ff5070615f82150bc60ed41d9864b055502ee4f687271b0a02ec0e086410d3d1db641582e1054d1d8e3b182bf0ac501be2c7806f10550a264f68727102a0a2449687f91332184c1eb87c3031609ba3b0c61303151aa662c8a31188a123c208878c817702ec34486a9130213da0efc28903bd1d7e0a68c5914623114247884b0ff51d6639483730402218c38182e10f81189651c86a30a65130e3128a3b0e4e28dc4ec8a390986226c4f686cb0c2e28ba2eaca390a7e17521b2c7af06ca170236cce2f14720dcc1e586d88ea3117c1494289818a0a22169c2d31471155651c86fd0b9238bc19885548e3b28ec44d871c899f1284267474f805a1d3c2d746d98b721b623a7c1f10b4d1d2e48b83048e63193c3cd45d590761752269cdab09a628da391c2bd03120aaa390c45f0c9117561178533831a175429946c1805a0d5c351856b0ac205c4298857d0d820632051c53501761b5c051471f81221b5c293470f8d5a024438746d98ad61b62384c3571b8616e435183f1107617e62e485f88db3158435686d91175155612885338afa14cc2aa45f98e1217e41988e2e8e2b1eec14c45bb924e1c9c1e185bb0f4e18ea37ec8250af6158437e81708e1f370c387471387e21c22387c3f107fe1c22385c57d0a6117e612885f88e1320942bd856103fa1bf629886f5881a387c2f846d98db214c22fcc5610afa))))) (q (q (q (ReplayFast.packedGroup 6 0x4d46688225145e2f4c097847f08ae329c43d834b0f661cac2d782f50e9e165435183bb0a4e2f0429643bb9bc211843d786ad081a0fc46e1857f1b7e0eec3ee440d9c3e15521faca37091e002c44d807f14750d9e32d836687df123c00589ed00fe28ea1f3c48b03410f5e51d821713da0f920f2c1e51462123a1e7c917102a243a1dec9ed07790f2639a89ed09750b7615f82dc877b0c2425d439982ee1ac4155437b99260dea1cbc6c707210e4e1dc86268723116c308425b801a005412d437d82a6150a1bdc0910146051a157c2af08d9019e033814f07990de6358807f14710d6e215837c868328d41d288a102b90c1e2db844880db01b404980991489018e51d89ed00c50b3602981a08593002c5164275872e0e6413a42c182f2316424783e6854b28d45178445037608040ae42978d8e284c30b42938a6e177c3d982870b7e1c0c286428b8a6e177c2e14289910a125a13ec7cd0b39087e649824f034a053443d8c5914623114247884b060d04a66b68128841f07c42d3800b19250816152853d089a324c0d241299ab21544094418d9ab235b46df8dab0a0e0d5c351856b0ac205c4298857d031a1ab42dc84750181020e17087ad04c1019e033808283fb0b8416b863a807b28c4162803d0b2d07b62be86d50819079e1878586838f11243d5883c8383316410741b180561cea0d5c815122a1f4a0c5c8250be209440c5417d8ac205f20c5c57d06f6390c1a0817082fb1c2c0b8c1fd0d8e05c2060c5f51b7e0302003c2cf000d051e386813388c21f7c04840cd90560332094c5f5146a10bc1d085070b721c3a086c5f31471002e51c800b052e009c50981ed146200f408d40e59472071c26d84650ae60afc33e87430a96192c07286af0d6a0d6c05840c1818202dc11340ff9b5620f451b83470122050c3128447077903161d9830f0ddd009e51b8027018a04a451840c5945e28e423f8cd10986123c5e9814d18b20b3451b80270252311442583790e56043414b800b087a387c2238dab02fa378465380c5089a1d7c6b788350b5e1d341e485950d4604cc00580ff004d04ce261800b1472136c21e8297146e226c4ec89eb0e4e21a417b844d17a6329c3af85af1b56123c0a68c59059a311442583790e561d341e4868b0d3638bc223846b145e04bc6f084450eb214cc35687af01220b24386410d804e28dc0868a3102530a5c4ec83930d8e04a2086ca2f147211fc0058027087a38bc51c84db1c3e130c2478133145e11142358c5917a60b340978297146e226c4ec8cd102fa3784653821f089a1c9c3a8869b13da0a4c395871d05ee1a5c43c8719140e28340e08c450ebe16bc1a1810d028e2f041c841478d3636fc6d58a37060620f41ab823d0c4a1c343568d6f036216e2086c69b145e11143ac810d05c220aa099c027001603fe51c8a2f04ae032a013ca2f147211fc07f8297026628dc07f82970e4e226c4ec8a3913de21e4013875d033a066c10a8727146e226c4ec89ef10f214e414d4133946e1c9c3188289146903fe5178a3908fe002c07f8a311472138c01e81510c8d03fe07f84c300160a5c0be8cd118b22f4c166821f0e56164c6538dbf004e28bc0978de11c3e123c393844d146a28dc44d89d91b5628e46688c5913da0a4c43c8955040a19e427b8c450ebe0f2c2d783a10a3a1a8c2dc86ad0bf20fc46e1809d17820e4207fca2f1472002c01381c7019715cc3ae87430c95009e5178a39146e28d4013847f018b1fe414b80c513d6130c0b389991136276451c800b0e4e1a6c099866710f20aec30983d708be136c170818b04de18540658a31101e22f2013ca2f147211fc14b83cf141a281c36384c3146a266451b89d91472002c393869b015627b4013829308be253426d80ff001628dc14b8727004e387c0be8cd1098631645e982cd043e1cac2c989ed194e0f3c3638dab1bc22f04261848f089a36fc7178d6d146a28bc0978bd319a2316413e85af0a3a1d341ab86a3051631141c8870d013a08f46e18e3f1c82170425a89870d5a199438940ff9462051c160803d031203fc2b182ad03560594326815b0dce079c338428b89861a6c4cc8a39058206242b182ad0ec61d9418085cb0db1009e1e786c7052e002c0138a31147228bc1e786c700160a5c39389ed0d361db451a84590515009e51c81890832009a1e7ca2f147211fc0058297146e28bc1c98a31146a226c4ec8a390e4e1a6c4f684130e3a21e43b6845f0517136c261869b1332085433c875d0e860a2c0b0864b0fe20c3c266439394720a5c005872708261c7422f8026863b01342a2420f9462311410742f7933219d4290429788d228e2038c11300e1089e6df8dab146e16e429f862b086901c601c839300e106c60d88296838f0d340e340278ae6089a005c02705ee28dc44d800b0e8e0c741e7802705ee002c0f643cf8efe28c218ec02705ee1cb451b889b13b2245c0058a35063a078a17bc4691471009e51c802708fe28ba013ca37004e002c51d87270e3908f611e80bd028507060e08a2e804f009c51c40c19b5600b42fa80bb9b5628dc2dc853f0bfe0f2a013c4690e4e28dc44d89d90ae6130c34d89ed004e1c9c2b9860505c20a9a013c3f508d2002c51b8413129625344f6869b0e4e116444d89d90ae6245c1608189112e0bdc26e8a3504d2134405d8563004e) (ReplayFast.packedGroup 6 0x226038815d02060a44033406d8a3601b203fca13004a226c1a286450c860f4a036c789063500ae516800b042616c2012c0251471009e08881130595009651780250aea28b2012c23f13da15cc516802b004e085415f807f00da1a6c3768399004a1ce43a9882b01a6026411f869b13da28b401585730dda009439c875301421d6c51780cb042a0afc155819d0336097429c802708b211141a880e5063e02243cf8244813328d43048181133202e404587f1067626cc4b682fb07d100960158a2d004a28bc0658cd1047e31640138c9303d201fc10a8573070a31140da88b105ce1cac0d782bf07321bb4036869b1c5e36fc29c8de11c3e329c5e9884b05820d0c0498a351ade111412b835107f20c9c3a68d5907da17d40448a371b561c0c37f837b0736089c12083cb1b860d5c356847907e21a8c71f818a81271a6c4f6836903022664336865c811315cc0158a2d146e28bc48b889b011e032c013807f042a0afc1cc823f0dda01b434d89ed088a0d441fc832707da193c18987030dfe0fac4d9812d094901b60448a36804b28b411f85730dda009434d82ba804b28dc044869b0356043c0158215145a03140138a2f03a6031426c802b0ae628b415384590a72085408783b30a5e026426b806d0126245c15f823f004e01fc05883990dda27b40ac84410a2e0ac408783b3005608542b98a2d057e0aac06284bf08b20c7c29c852f000212e41e380b1047e1bb4013807f07f20fec327802508361e7c184863a83a711f41fc41ab83be28d2087c02b145a032c51740c5805628b4013807f042a15cc15f83990dda14e422c8a2f018a28dc3a58a35021e00ac516802700fe022448b8573042a0afc1cc823f0dda116432780cb06a2148406481d304de0eb44da89b309f5043e240815303c20efc065800106a2056c29080dd8186105a062ca2f146e26f44dd802b042a15cc51682bf004e01fc1cc823f0dda11644f68089046e26642908a3506a2032a058ca2f145a00ac10a802708b214e403384db0ae601fc15f8399047e1bb406280b1146a1a6c17b86f90e0e01c406e80c90d3627b400283170a2612244e084b312e5037633e815c818b00ac2b98a2d047e1bb4013807f042a02c40b380ab0d360da41a740b1805608542b98a2d057e0aac0cd819d0a720a6a03ec7ad05e60aba015c02b011228da015c0c5142628b4005807f0a720de410a807d047e1eb439a845913da15cc34d82f10056101441580a10f2202c451a83c5021e08fc516800b06f201fc01587350f5a27b434d882b016228d417880a1080a031450985390ae6010c1a983ab0bca047c20b80c902c226fc02a8509000a126406e410f821e052451b889b04860d1424c83ab01ca0324284410f878e1a6c12e821b0942194c1d58a3708fa032437c89170bde1b3409340c5942628b4005807f0a720de410a807d047e1eb439a845913da15cc0ce819b052a0a6c12e869b05e200ac202882b01421e4410d864b016228d42508653064e28dc18f8917145e002c22288b707da1e7c36686cf0bf611f429081268163284c39a87ad0f221e5c132869b0f6226640d583390c1501f611f87ad0e6a116451689ed0ae6136c0d882bf0a720a0c10a80b10bae0ad40ce819b0d360bc417b825d10561bc405085e50192178c03e816100aa192c00280c5145e097c1f9810e850705dc35881a8820b1a3c08242798f6a0a620d0ca2d14620b140d0423f945e08542b98a2d095606740cd855908b21f820d8c00b1459022604481b1102a28d2044c1b10ae60d5429c84f5042a0ebc044829a836308542b98a2f145a14e414183b30362032a072c23f145d02c651b80b105ae28ba058ca2d0016226c14282950ae6085422c84db0d5e14e40d48429085628bc16d86b10e86039435a82790bae02c44d9864f062e0d7412f80ea81cb039451642cd803e006c187821c81bb218c278810b01ba057215ec1130cbd09562bf8254852f28c42478c45036a22c462c841107a10a3e2fa837a847f044c330420389ba054417185d883cb28bc5e9812f02f506b662c81b5106e10441e841a385c21eb41fb403b891e28b4005803b0346284c51c807f1475068e51b848f146200ec51c8189034628b4363861f09ba122c26584d1035a0cd42d941a3945a00ec363825a830b15a451d4135852e28ea01dca2d007628e2029c0f10ce500ee005848f00fe04d451b83750ae215bc51d8053007628d42478a310312002c6378c6d0406171c2f6861f102a061422f848b0b62153432841859462062415e811b035200fc48b83cf145e20a40af816102d206842a685410bba176c0ac869d13da020c0d14135826a014c2478a310312002c15e82ab1462054451d8189057a018c1e4845f0a9a0b3209aca3b113628da029c03b146a123c51b8c6f18da1c4438b82151476014c10a8a3b13da085c1ba86cb13aa27441e183ce80a7226c10a8a3b13da0f5c22f82130422085c51884bb02a213740c2863700e60e4201dc48f146206240058a37057a0fbc0298217042a0f5c51d845f113612ec2a681510342021c18c823f0076225c147837080a7002c247807f07ea123c518818900160af40a8861f026a15342d8805307cd04d651b81e5091e28c40c482bd0352245c2e38493032235646d58e1f1bc228ec1f7861b0016324c0f484370bda0f2c62388990976)) (q (ReplayFast.packedGroup 6 0x28dc05c8089060a04b44084013945a06c41288151058a28e426e8a3701720c14009825d05d2018c202826f08be1004101818900fa064a009c013146900f65168bd3007a17d41574251946201f451b4171945a15bc2a38172827b027409e857904a2094c16b8170808b01145164375988a1e1a1b5c021003a0c5c10e4013802628e2017ca2d033a00ba1b2c6690606071c165435d85ca1252179c4d505e501f611f807c843708fc10d4357847e1c2203fc23f00fd022611f8088812708fc0498a3a84cf08fc133434f847e1032132c23f04c9097611f825c83fb08fc0fe8a3a825308fc094418d847e063209ac23f026903fe11f80fe869708fc3124347847e17521a2c23f0d810a4611f8290847b08fc11e4143847e050a19dc23f0e2a28ea17cc23f05f228ea056c23f015902ae11f80aa848b08fc1224243847e090a19cc23f0caa28ea0b3c23f02cd076e11f81da81c308fc0708a3a845708fc11541bf847e06fa031c23f00c50cde11f888a846f08fc11b420b847e082a125c23f049628ea19ac23f0ed10c6e11f86ca863308fc3284185847e06120f0c23f03c1077e11f81de83ab08fc0ea4315847e1b7a0e9c23f03a506ae11f81aa862708fc1f242fd847e0bf451d418b847e062a0c0c23f030104de11f813682fb08fc0be412d847e04b2188c23f117d049e11f8126821f08fc0874103847e040a069c23f01a5032e11f80ca85d308fc17440c5847e031205cc23f0171017e11f805f14750c2611f84c8860f08fc26340b1847e02c204fc23f013d0c1611f840885f708fc25d4099847e0262104c21704121d4a119ca3504ea08cc33f4033806628b20eec07303b90bce1a38a3685e3162c51642af99261184157809085df20942bd86f502e1017664985a700ba0f4465d8cbd113217b428442e586a20e5a171cd6f1926316421b8dbf043e070411d883507420d5c33d830685b322c40da872318890b5e270857c856f0adc51a423f847e28e2165c365146d0b26653840f05790a3e64985a70dd20a3a15ecd5919261f7436b82988147324c26a80a30305073623087ff03d902961648c9301490216649844b039a17d438f814680f302141c4407580ea01e440e426984d228c215dcca718b20b9c4518817106d07b670f85c90bd607b40b842b599260f4414742af8dae102a153c5950e7a081a14ecc451096329c649852700761e32144cdbf0fa216e2135c02d0b29095e26a8346817736fc05d41f38df21bdc17087e48387008c00d87530eaa085c34941b786ae1cf42ca41339b7e28d411486bb1b860a22052cc45146207c42088256808b28bc16d804480db06bc13c842f0aa101762db803b0f1900f65178bd3025e07ca012c99913ee1fe414e8a2d057e1a4405780a702ca05ac3fc88d5007a1a44363806d0d8e0afc0b28025081218e451c81d509b6020c156805d014901b64b5896d08be048409981b70812040c4538756807b00f41358a3905b208fc26d847f03aa05f4041826f0cfa009c165842303a208c422a403d945a0afc34887f912d625b40e1845f024206dc01e8a39047e2a2c036807d035101b615f847f0c5a098201eca2d026628e426d879b061e00f4325806d05510a7630988da853728c40c481a884af169c3744215842a0f5a0b8c17104ae158214cc52b045107d616481f4804f009c5164295887228b2148c53314710a162cf8a3880cf019c5164283857a28b20e6c36b039909be29c87c9147507de22f826e800f0afc0034025804a10920c3c2bf030d04ce01281f6813b04cc04e4147828e0272140c00b1926065c0d2427990f606bc203427789d216aa134cc450581073662c8659039905c6134817084df10ac26f400b801628b2134c531004a11da03ec07d147501b60368a3a84cf17a451d4265877a28ea12ec9ed1475095e01284f2815702ac51d42458cce28ea121c66d1475059e0b38a3a83b7076c51d422b845628ea0dfc1bf147508fe0128468846f0bbc51d421b8a3628ea0f0c2691475077e1df8a3a83ab0aec51d41d38c7628ea0d5c3eb1475062e18a8a3a83030c1451d4137826e28ea0bec309147504b64a58a3a824f274451d410f93aa28ea081c9b91475034e4d68a3a81971cdc51d40c58e7228ea05cc89b147502c65068a3a813f281c51d4099853a28ea044c94d147501fe2bf86e506ca20ec37e85c91c5e17ac198817c80fb28e4036c07d002628d403689171136284c0f180251426226c25889d513a201f41048a2d00161f241338a2f013e09e44cc807f0d621e0c34d833703aa1bc43828505066601541e1882d0a520ddc42380050232100c285407f942618f451a80251136126c056894b10a901f650980250936252c44d80ad00fa18f44088a3480fb2f0417880a10e6a284c012849b129601fc44d80ad0cee099434d87ad0d6228bc1e489d513a2117c3e489ed145a0afc04c831100fa136c3358521082e032437c851300aa1c1c3828005016228bc0058445011102c651a829907860a0203eca2d0016324c5e9824f034a28bc097817b10f6329c10285a70a5a0b9411d8c590f5a1a6c415859b04ca1ac470f849b08be00ec6ac807d122e0bd46b787850162265c4b0894f0a4211cc7178e4109ba311413b85f51bc2050a058ca3501921be428982b30d9a1b3c38d81268133284c012849b1296226c0568677077d) (q (ReplayFast.packedGroup 6 0x12440fe864f07721672066c2fb079e078c08785ab12660364327859d0719010671780e111621c1c34d89990b4e0b9c0f9872b0d8a1b0c3c2883f10ea049451689990d36031440a891704ba38fc72084b3130e11b4066816905c20102092c1430516202a091ca350e0e086c51a815b0b521a544cc81f281c30044007800d05b621fa044c00b1926329c2d382e70e560632021c04302460134044869b088a0382044ca2d146e06741a98623146204ac0b18125057e056c2d48089146e06741a9804d001e003409d871a8113082c04486c7055a0eac125413b876a1b1c19e412b8fc620640ed4125819603140be83c10fc6076a091ca3502c628dc09182e1015604ec30688d9024a0ed45168451033a0afc3638185013e02c41ad8217025504ee51a8a3702761b1c1da413b945a28d4091801305c206743708217031504ae5168a35125a004c15f825d102a14041c9832e824b28b451a892d0026067415f825d06aa0cbc1da82870d8e061404f80b10d1e085c31a40ab8156059c2da82fc824728dc0ce801305521b1c1da4043946e048c516804b05b611141a9804309fa16340ae810700ed048e51a8107826a0ed2073c00b1926329c1ee40db945a0afc108819b055503560c580a10d4d00c65168031009a22aa060ca2d05ca0e7205cca3509da232205bcca70016324c01d81b5106e169c0098cd1005a104437440a9836a06940098cd105ea1cac0f8887a810b3784717834a80f300f412e807880fb28b401e82bf04ba098403cc1bf0f3501d62b882df0551016e5e981c0807b02e451b40178d32086c0ad4009946e002418a8163007a0c540048a2d0026002c6498bd3049e069451c8017002a09746d580a9014e0f0448b8193088e0bec087812f1ab21534183845f1c3e329c01d8cd11bc20ed44878a351ade2f04497892511ae0c9c25081e500fa1a7c083887b0b4e01b43c6846307a202140a58c5904d600b4351807f0f8a1f7416482e10a4e080c36e82a4807b174c51689170152029c1e082bf121e235c51c8083031500266d5831500f20c5405480a7078228dc48b8193145a097418a82fb1472193c183845f001202a405383c1007a064c48b8a36807b28b432780b70a9a28e40d88141145e002c15f803d022601d4011873f029e136426b86db02b213ac2ad8248807b28b4009854d147206c40a0800b19262f4c12781a5145e04bc1988dbf0152029c1e08d591c3e329c15f803b19a2039c2ce841b078e1cfc0bf8a351ade13d4196805b068228dc62c814d0406108443d85a71bc23114134821f05c62f0435185250b2200b42fa80c1007a095409e40098d36153405480a70782089c0048a2d0b7a28bc05480a707820afc0b4808702221a94100886301ce0b840fe80550392167420d86f1024a051436886cf0bf6262c1284009945e058c00582bf0b3a106c09f83c71316035408b8115022601d40b585d7029e174c2438073095e01ac25487ef146e1c84290808f01b625b40d5817102560564277881f001200a41c140d5945a0c5412e830708be0bec2a680a9014e0f04113898b078e16f434d801302c60afc06a898b0d3628bc12e82e105b607f40c5882b028a0284085805503921bc438086d10d9e09442fd40d584c204242e980a100e6062c34f87210a421eec0a281cb03e6243c09d833280f306e4516825d062a0cc451c8dbf0152029c1e08d5905f61534183845f1c3e329c009800b19260afc668879d031e311403c81b50032109c31f8087034a08144518a2f17a60894395811102f20bd407385a7074216bc0168289045e064c516801319a218fc653800b192631145e981790b4e16bc09184271b7e356401d86a518b20a7415184611782370c0f58de1107604f203cca2d0026153451c81410b7a1e7405480a70782058c15f8a2f02fe28d427a832d088a03540e681490422066c24182ab097a01e20e6ca2d078e28d41968a370b4a0e9415b84b7097e096c25040d5945a28bc2228a3909ea1924240841f06a20524089804701a906e67178a37145a35640098cd1194e2f4c1278205044a002c64981a504ba0c1c22f82fb0a9a28e40c78c4502f221ec39582f5145e04bc6df8e1f1bc22f0426081f9053e0d140168e3f1c8206dc25984b5130e26143518665037216e429386ad039909464cb88810761089e5168a2f00160afc5188a370282054448b8111012a10040c981fd021101d65168013145e28e40b182bf02fe097c03a830b01ea174c13040b7945a153451c81b1028228bc05480a70782058c0408a37122e167420d83c702fe28d405b84f5008e19241ec877a836328b46ac801319a2329c5e9824f040a08940058c93034a28bc0978dbf0152029c1e08e1f057e00ec00c801f02d2109c31f80870222228c073872b05ea0e840c986a50402218c62c814d05c201542d385af17820bc4016856703623564653800b007633442ce860f0d120a1c51a8d6f1bc20ad43ee86a300fe28da0d8c28908c2311c51b822f1bc207ac03f419382be243a0c7c1510cdd05fe2e880a9014e0f042de8a37024e043c48b83cf105a0c3449983c306661e9c3464141946206240d040b7946a111435e84f5065a1c6c1bf83810942192c2e98141074901f65168a35145e11140978bd30f0e19646228c5902fe22cc0c74063844e02dc05d4013860a28dc05c80630026) (ReplayFast.packedGroup 6 0xb2c3568dab0dca07b2018ca37076a1f4405f8de11ab20a8c35f82890d5a0d3c010cdbf07e2370c0488daa802328b40098cd1146e245c6ac800f007a002c649803b04ba329c0ca82db026a185c16e807507ee06fc2b7821710f215340088107032e20542178dbf040a06940c986a5008a08943e8815d04060c8462281f10152169c173872b00421e1416a8d6d0b5e0d4402884fd04ea0e2a010c55d004200c40098cd10016324c01d84c104d900c62fa82a31ada0d4402884fd071609d429384c10f1900866f08e1f0d461f446df84d505121ab41a783f11b8602446d54011945a003c0ca801305b622d41fb400f945a28dc01e800b19260974653819d0042044412f80bf0062356400782db0096004c09a8cd105520b740df821710f215341018c45036a081411280a9002228b40058c93007a067400982dd04ba04d40df82db0552085c43c854d040631140da81a5021e15bc03a84a70222044c404861f1c3e08546688031122e37840258421194e041c40a83cf03e220b45e989330eee169c17380a10e5600cc1a984bd00fa193c2ce818d077238bc4b38756806728b46df800b033a187c70f804b1ab2045c0978c93194e13c401f830d17821a140fa829f0a4e0b5415186bf0aba018c35186ad069e04cc27e88510bc21692008ca3506a613f42228076801f28b4010825f006235640028111017e0044007800d0016324c01d8ca718b210dc0f48057145a002c6498c5903d210dc010825f006235640028111017e0464089819d146e00f415f825d194e004c66882250066013407a8d6d055209845e98551032e1b1c10b81bf029a0aec43c861f0b4e1cac2a682930f0a080c2d78040806728b40058c9318b210dc010825f006235640098cd1044a067403a81e90232044c0b18a37007a329c01986c70ade08642d382e70c3e129c395829305ea16bc16a80410c3a13740a884c5090e1e6c2a6822b04c900ce516801319a2002c6498c5903d2008412f8031000a044405f81190226067451b8bd3049e053415d872b00ba28b451b802104be044405f800b1926316421b80311ab2004c6688225000a07a40ce82a917a6093c15d872b05ea329c0a685a7057e0aac10b82ad0842044c2e587b30b5e0b5401983531ada17d417984d500da010c024406d945a004c6688ca70016324c0a685a70b961ecc2d78d591ada17d46f08c59025e00ec62286a90a4e08a41f182cb0d5a0ffc0f683f11782093202ec06d145a002c6498c59086e35640098cd1044a0bd40ce82bf0556085c15683531ada1e1402e825d10ea01e401e825d0d1e04143ad899f109a0ee404f83ce80f3058434d882a80bb198c0098cd118b235640058ca71462311c024841100ba17d2036c61900660a4c5184057946a35bc1a98623188a06d45e082bb041e10442a48463113e1e146b78d59194e004c66880a50bea0bcc26a8a2d1ade3564653801319a202942fa8113022204bc005880900ae088c1648bd280af378470f82cb0d5a08340424041945a06740b1861f076a316401e8c450082086c19b4049945a37840ce82bf055a245c5168815033a058c70f861f101213742ce864f083e38bc055814280872b3401e825d109e0f3c09b809f077207f2019ca2d00263344010825f000a002c6498c5903d206745e9824f05761cac0188d59194e05342d385af05aa28dc08880bf1bc210dc11282f5025e00ec30c8c450a4a2f0415186bf1c3e07ac17986a307c60b2c35681ed0dca36aa018ca2d033a151407a8013005f28b415f807505520984363856f094e136c18b8078804328b40ce81630086187c0188199005e15140e88a3500aa36ac0668dbf0fa2002c6498c5903d2004c6688d6d146a065c458806d07420b9c3958815146e245c70f8de1007a09740c9803300420dac18b88090486021418982fb0d5a117c13b8289052e1472019ca2d02ba08041708662806303845168033146e245c0ce80430c3e058c01e82bf009200c440a821b0622005c0be815b0b520cdc2c486c7055a01ba018ca2d146e010c0198049122e067430f816304ba28d41a9804d088a0d64188869b05da02dc3a980cb02fa0f043f1803100ae1672066ca2d057e1b1c156866280df09740378662816f02843534049945a067430f80c5019a28b46ac801319a2329c62281b5040a08940058c93034a22c4173872b05ea169c62c8163057e1aa416882d500821b1c1568dab02c631646ac801319a2329c0da8205044a002c64981a511620b9c39582f505aa01043638411085e00ec05b82a70092035429282a281ab378470f86a3085e245c0098cd11b7e00f40058ca70122018c35683570cc607b424686e30265033651a804d088a0d6406a4049818a03640c54041807a02bc48b8815085e03146ac8e1f002633446f08dbf001600ec12e83cf03c6099449980d90a4a043c34f82a303060ee417980630efa1a8c3568dd103da36ac3644033945a067451b861f0092038401984dd057e05440d98163024628b40248d6d146a10bc6ac801319a2329c0cb8205044a15440058c93034a20540ce8033146e010c26e82bf02a206cc48b861f1c3e378402080c5146a20540cb84dd122e378401e825d08a20cc40668d6d146a10bc6ac801319a2329c10282250aa2002c64981a5102a387c36381350162027c15484d11162169c173872b031a)))) (q (q (ReplayFast.packedGroup 6 0x16420f815503da10fc26c86e50cfe0b1a000ca2d00221a6c6f08e1f146e004c6688d590016324c62c8437044a07a40048021001e00ac62281b511620b9c39582f5146a36ac65385a71ade1e1434381b70d460c9c222800102ee04bc01d83ed0dfe06440d685f517a6024416586ad03da1b945e08525057900ce5168de11c3e004c6688d590016324c62c8437044a07a40da88b105ce1cac17a842f05aa0a8c12b86a317a604bc01d8ca706ca118435681ed0dca2f040f5403181421a6c159810a800328b422d801319a235640058c930022316421b822503d228dc0048021001e00ac62281b511620b9c39582f51c3e027c05886c71bc20afc15582ad042e000451686c700260afc1558217055a116c6688d590016324c62c8437044a07a40108c45036a22c4173872b05ea329c2d38e1f122e37841aa835100e628d46b6842f0d5210443c282d10bea095c05186a300661734145852704520f8c16586ad03da1a6c0e9813303aa01bc0188121067100ce5168a35085e1b1c00982bf0556085c15680211c3e378412e84d1092200c4019833101fd00ce055869b0cf208f4415837280030e1c443842b0066000440a8917007a1a6c0c581d300de04743b881210ed60ee4304816f0b520f0c06c890c806728d46b7844509ea1e14717869b03160c04050805501ca218c5e98809017e09a42fa80fe806328d435985d10b3100ae5168e1f00261b1c6688d590016324c62c8437044a07a46f082bf194e062439184950572006426e815100ea0ab41cb845b146a35b42688dab00e608840cb84e7031e12442a888b1011a08b42d382e70f8e32ec28c85af0f0a17d409480ff1b7e0cc42a780aa804328b43638013146216cc0c484dd072e116c0ee40198d8e004c0c4835c8013004c6688ca70016324c00882190b4e002401d826d18b20bc2004c01319a235640058c930022316421b822503d20864173872b05ea0b540048427004200dc5168de10062002c6ac801319a2324c0088c5903d20864173872b003200b46d54019945a2f4c0048095022218fc00c80110026334451b89171ab2003c0058c93194e0a241658181146a35bc22283710bea218c6d582cf05be02442308d831b0a0e7c1d18527048e0dbc28181c109ba00ac3c040318d5a004c668800b1926004462c81e9146e0864173872b0012021c0108bd3012a044431f842702d2356416a8e1f086e089417a8917007a0afc12e86a303da02b434d83f11b5600cc0098cd11ab2002c65383b51b7e370c5e08030806728d46b783710bea0b8402081d50782243c46b8032808328b45e98e1f0016324c6538dbf1b8602442308d831b0a02f4293824706e6070411e8189027238ba01bc55f0d721eac2fa403384120cac3aa40318ace1182010cd59005a36aa004ca2d001206245188177017e35640098cd10016324c0088c5903d228dc10c82e70e560b5470f8437044a0bd448b8de1007a329c5e981c1006e20541da83cf032600c4019852702260a8c35f82f300c61a8c35681ed0266008442f885d008e19941ac8100806f31146ac801319a2002c64981e905ce1cac16a8e1f086e089417a8de1007635bc2fa8dab05e6135404886a305961ab40f686e50a4a1f72018ccbb197a14dc2ef84430ef211b44c58580801328b405f8d59002633440058c93002231640f48a3704320b9c39582d51c3e10dc11282f51bc20afc03a803100060104516801319a2002c649801118b207a451b821905ce1cac0188037001e02fc0218917007a078c0048325145a004415f8217010628dc01e891703c62054024803d079e213c33140498b3a1f8c0be80b50ba2075a004c03d079e24cc40a825d05f60c4c2a68127021e117c0d0800905fe0ee43d381d28013097418989170b3a1f8c2d480090621010651a8d6f088a011c2fa8dab05e6135404886a305960104356821703da0aac372856f0fba012462c800b192600ec65382f10f19012629385df04ea0dcc40e832d010900de5168a31006e046a021ca2d17a6000c6ac801319a2002c6498c5903d20864173872b05aa387c21b822505ea245c6f0812f007a09746538165014e02bc062848b04ca153408781a1008220541da83cf03c624cc14580d917821a7c29683b90a4e1df415186bf1ba20bcc03180210d461ab40f64041945a044c51a8445008e03941ac80a1031500c651687d1017e387c0098cd11ab2002c649801118b210dc1128a371bc204bc17a82d5006614dc2ef87b300820ed46df855d0d4600c401f8d6d0bea135405d86ad069e0fc46e180911b55010651680331ab20b540098cd10016324c0088c59086e089417a880902ba1f4403a80bf146e245c6f0812f007a28d46b784450bea010451a83231c3e37841aa80b901fe38bc22884f5067e13641194041921e2f4c5e084d51b56024416586ad1c3e0bcc35188090026334448b800b01fe01fc0f68e2f05920fc426e88651b86107c2a68dbf0c9e234c1d6403f97a600f41e78c5900263344005803b10ba2f04292840f188e04c42364033945a356416a801319a2002c649801118b210dc11282f5017e387c51b8de1025e329c5e98033146e356416a801319a2002c649801118b210dc11282f50fa202fc70f8de10076329c1da8dbf0aba1a8c018852705e21e32019cd6f0bea0bcc26a86a3178214b429387dd07c6) (q (ReplayFast.packedGroup 6 0x40248009001e0afc00e834d0692098c2e98a3502ca020c1cc8092803b387c0098cd10016324c0048c5903d200ec0078001005e062462281b5106e0b9c39581af194e169c0bb800300921a6c7178de1106628dc00e842f13321aa419d887510e221bc01482d10bee2f4c1a185270606009c34d803d0b8a0be4496802502c1009e516801319a204bc01e800b19260afc01d8ca7178219f40d381431012195c01c8113021e03aa00eca2d02ee06240098cd10016324c0048c5903d200ec62281b5106e0b9c3958ca70b4e0004001869b1c5e37840978a351ade004413c846b05c2034400e8a2d0012004451a82df059e0004235801319a238bc6f0843308760ea40058c9318b207a401d8c45036a20dc13c8d6f05ce1cac65380a50e9a03fc3868524803b039c1688bc105061d345e983fd006d000e00980330006007451680090066000402482bf042e020c025845100260dac12f804708450076516825d146e0c4c363803d06121534000804909b6002400782bf003a28b426d82bf08a2011c0138422803b1a6c4cc8679074e022c17080830da6116c187879b0c6e12cc11885e6800728b400080490066361400482bf0006085c04180570095000e5168a37000200240198e1f08be136c0098cd10016324c62c81e90076065c41b82e70e5606bc6f08d85025e329c02180871b562f040018a2d010e000426d8013007a0afc0c4862f02a201d400e8203008a227200eca2d057e097c0ae827b052a07fc0fd80970cb5000e62280a50686011c7178bd30a4a0c0c41e8003145a002c0438e1f192600ec653801d062e202411c85a101fd000e0db825f02ba1a8c13d80030f3608e465d81a701fe02441b28e4106e61ab44c385c505de19940f7405788be00040248013008e0102025c2430ba2198a024ca2d057e0a6a023ca2d09b60afc1b5825f04f60a543cd8433087616b43f58260808b08d40c2404380663614020ca2d1c3e117c00084db002633440058c93001231640f4803b032e20dc173872b035e329c2d38de1001e28dc097803d057e09745e0867d0846097c089811906d60c5c40482931c5e1e6c2d7869b13321fbc1a18bd312da1ccc29685270606050c38681a71ada311442c8019079d00de3d981a701fd00ce00280c5019600441708009000228dc26d803308be040c096831105ee077c05a80dc806728b434d8011000228d41a4825d008228b400084db001200cc34d8005019603141e0801105c228d41a48a37122e003c01e825d0086023c043808104b2122c17b8037121e0c640af854d05da10c40a04043945a0afc2114041822203e407a8882806f28b434d8217007a0afc12e86c70042034c1cc850f1082047a019c001087a28d2002ca2d0002136c00882e1146a0d24004803d057e097434d818b014200143638a8b060e06a422f886b00aa1114072880111550016516825d05c2002434d882b03fa000426d82df059e28d41a4800f146e00f400582bf005e05dc0c4828d000a28c421582f7132207dc245886906260594040854d024e11bc120802b04e61dbc13f815308e2067c1338099038a05b40ba8a4502b6139438386810df50016516869b05c2000400582bf02ee062414686f9019228c438385fb00e20014284879902b900be516801304b6122c3574011945a28d4009800f057e09842e980111516116c516800f00260afc13085d300020d2426d830f050a192427c879b00661fac0174033945a045c12f81150586140c256865b02e500be51682bf084500ae3ec8a2c802328b40078013057e09842e98217000228d401e825d00ea0aa4363831b037e153426d830f09021e6c1188a2d0ade0d2415f810d0586108a004ca2d000200f415f825d032a0b6c009813504c206fc0048a2d05b60afc000801304c2085c007819507ee0c3c26d8135146e00f41e7804502be08040ae802f145a00f412e81bf057e0bec2a684810462108a004c58514690006007800b002600240088a370042329c649802b188a06d445885a719a2010c1688a2d006635bc6ac85f5002228dc0048021001e00042e980130d8e036c0ab8165001602040208ca7192600ac62281b51162169c6688c5903d20b9c3958785146a36ac3438445057e11bc04d8399010610dc11282f5013e02c401b8a2d088a097429a819104be145a01bca2d1bc2387c0db86a30026334448b8d5901220b2c35681ed0dca1f742938cbd0a6e18fc2ef877901fa021401b80e48087002c6498ca707b90106516803d057e002c12e881b10320f04188817d01320df4184403788a218fc3d983d9037a173c398859c806728b400780010ba600243638013057e004451b80210732020c48b88150c121a6c10d836902fa01ba000c00b1926004451b80090042003c0158c45194e1b1c000835506a21aa40098cd10016324c0da88b1146a329c2d382d1122e19e41458527006636aa000c01319a2002c6498011146e0024010800f005631140da88b1194e169c36389170002205435482d10cf20a2c29380331b5500065168de11c3e28dc0098cd11ab2002c649801118b210dc11281e900120084007802b188a06d445882e70e560bd451a8dab194e169c6b787850d0e06dc351845b021a0c9c22286c700020b840dd8bd3054a08043e88809038209a44258535063e0c2c2fa828f01fe0b2c1ab8e2f0d5a) (ReplayFast.packedGroup 6 0xafc12e818501060c6417d80c50005001651c8001000a003c00b864b005228dc51c80170312002c0ca802100120004007802317a6087c0098cd1192631141608c5903d205e40d783431b561b7465381c10a4e0c0c0e381b702d62a2c33c83cb0036007c4048e1f1c5e356415884611b7e370c1a34017945a28dc51c8021001236ac000801b003e202470f8e2f000a004c6688ca70016324c36e853b025e005c6ac8225003a04d408382dd1bc2065c6df8211042a06945e98bc1114605ec39585a705ea06342d784cf06ea0d1200eca2d194e002c64980010dba14ec0098cd1002e35641128021085e28dc51c800f004600246d5801b003e202470f8e2f02d604bc62c82b103d22f4c6df88a3029a1cac2d382f50b5e0b5401682071bc2021404481430d5a0a8c2dc8dcf1ba210d447d86790d8e00fa00bca2d002628e403a800f001600040a78005079a019c26d84a9095e01a41088587003a1ad4187865b0ade174c161803501d1003e5168001147200840a78005007a0afc12e8ab908b6122c0c3864b001e15140cc80550cc603340df8082801f28b451b8a3900420004002848b02c6116c325814f1572061c22f801302d60afc48b8815043605f419a86c7026a06141548679001e0b842e180ef0315002651c8451004228dc51c800102d600f412e802310a61cfc3ce83c70b1e193c1158917083605f400485fd01c603cc00b87568013000451b8a390042008c429803d0f3a08ac48b873f078e193c20d817d102a05ac2c7825d00121454078869e8047007c0a04005945a002c15f821300090086516800b0002053c6538c930dba14ec0118c5903d2228c0098cd10e5608ec41a8a39146a35bc51b803d057e097470f8dab00561b1c01080db17a605342d385af089206dc0198a2d146e329c0058c9300021b7429d802318b207a4451801319a21cac11d88351b5635bc5e9814d0b4e16bc22481b7147200ac36380db013e02c470f801b003e20240a78a350d3605ac01e82bf04ba023c04080c1094207042938147059608bc0178a2d14720c7426d87250916079a017cd59005e245c05983cb006e1e9c04182ad042e192c01c860d1b7e37841ab40398eae1dd407d84730a2a1f74327825507b6021201bca2d007a002c12e81c30bba034c415403380ca01ac1db821704261a7c00780c1079a120c62281c11ab2193c4258527122e0a3c165822f005e038c0788514805f05ac3448d6f1ab21f7412a81ed1bc21b92015ca2d001600040a78a39146a1a6c222803d057e097401581bf08ba116c03280830102070c24584a10c96028402684f101ae042a015c01319a2002c00086dd194e324c0118bd3029a169c2d7802b005e31640058c930076329c178878c805f149c0058001094638bc51b8ca719261b7429d802318b207a4451801319a21cac11d88351b5635bc22481b71c3e006c00f8809028e0b2c11782911bc21ab2015c001003e28e40a08a37194e002c64986dd0a76008c62c81e91146004c668872b047620d46d58d6f029a169c2d78449036e387c0a78a35079a17646ac8c4510960a3c165822f0026334400580010dba329c6498c59029a07042938de1145a004c668800b00021b746538c9303d2228c39585a70b5e11246ac8c4510960a3c165812f0d5a07b43728bc1053100a626d81e6804728b40008a39146a004c011801b007a002c15f825d05b6065430b84fd026a22d4028826100c201d42b781bf0ba6053c2438353009e135c070845301ae1b6a013ca2d002628e401e82bf04ba0b6c0ca813504c206fc2c24025947213d402f84670c9100765168271000d00463038300801f084c10b848b033a07f4154400982d600f40678514800b02040324001800228e2001c6630ba20c42000ca2d0002000c419882710720024007803d057e136c024801d0d8e2a2c48780250d3600142178849109a213c122830108be010404181a30c6608c41878636800b00f400e86c700121a6c0008003104e20e4487815f146e0784545804909b6003c12e8a35002200141a4839505c203140138a2d05c2012426d82bf00aa03d443586010845009e176845f0622030c4354025802633440058c93001231640f48a37003a1b1c10c82e70e56329c2d3803d0002000c4138839121e2a2c26d8de1001e10f451a8d6d0d6e10bc43a886f076a213c2fb8dbf0b5e1d34012834d061e0b4c6d5851d040e009c0058ca705e2134a013c6ad00510096516843d146a01240d18662803b28b4000801301b60074228802502ee00ba012ca2d003a114400084db002633446f080030016324c0048c5903d2003c51b803b194e0094013842f032e21d443788370bee0aec2d381af0a3216bc1a1802b05c2185436986a9061e076432485271ada0c0c38682571ada1c346d583650d5a00a2015c003000200740248025004e20cc41c8009007a0974304802b050e085c03d80530a2900ae5168013057e098416f82cf0002012400e802508a2136c001800910ea21dc437860902c205a4015830f0f36087424f849d00720d9a015ca2d02d2004c15f8261003a114406d800109b6000c4198839001e00f40ab808101ee0dac2a683e1005610cc1b187d6805f096c35a4029892208fc1b640278006000451a8395056d0096516801301b6000415f835f06c2098c040836b01d90076516801301b6))) (q (ReplayFast.packedGroup 5 0x329c0058c93146231140da88b10b4e16bc00482a2800f1114516803d000a153412e82170612117c10982111472128408685470a820bec09a869b018228c443c8013057e001c0bb862900ea0ab40ac80110411001e516800b00021b740098cd10006356451c825d007a00142a6821705f604d410982110182003c1848a37194e324c29d822518b207a4451872b05ea36ac5188c45036a22c42d385af005a06dc22f84a1021a151c2a0801b003e202470f869b045a2f4c0e08527013a001c002800b007a153412e8217146e000c6ac8ca71926000436e853b002633441128a3905f604d462c81e911461cac17a8dab042608440608a31188a06d445885a70b5e00b40db801b003e202470f82df002a0554717400782b200341678007039e1c1c02a86f712c238bc00a400d945a00f4002854d04ba085c184845f0426084451c84a1021a151c2a0869b10f20afc0ac8017145a0014005803d0a9a097410b8309000635646538c9300021b7429d801319a2089451c82fb026a31640f488a30e560bd46d58213042203045188c45036a22c42d385af005a387c2a085470d42003c048845f094204340ac801b003e202416a8879051a192c0068e2f004a0ca423d85111bc210741ab80590211005e06f82ad0062082200ac2cb045e0f54148400f994e002c6498a31188a06d445885a70b5e0a8c293805a801b378407f4003945a00142a68a39007a0afc12e8003146a0d242a0854709b6003410b8235061221a4390810d09f20564211400d801a28e40098001000628d401380490016334436e8c93194e1b1c16c85a70b5e28b40018a3514720c7400c8001087a38bc013801b003e202470f846b002633446f08ca70016324c00086dd0a7631640f488a30e5608ec41a8d6f0e9a03fc386852703822f4a006ca2d1472004c15f8261059e00142a08547000628d416f838f01061a6c26d80490692153401e825d06320bec22f812d018a043417b85a902b2291432d82b30882113c08583df05d500263548526800728dc002854d147200f412e8049001228b4002800b147236ac024854d0026334400086dd003e006c0b5803d19260afc12e8ca702ee0654545818918b219e462289990d3607a45e983cb058205e410f81c1035e149c6f083430606071c0db800d02ca084c04183690006024c184821d0196193c11b400d9472067426d80010036007c4048e1f0c96122c166830f1c5e1e6c1a584b50d5a1ccc1504009801228b4002854d002600f415f800d002a059410983f7030a0b74170800306310026004821710d228e401e825d042e084443c86b4801328b400982dd145a00142a68a39007a) (q (ReplayFast.packedGroup 4 0x324c00086dd0a76004c6688225000e0a04451872b05ea28e415f826105b60b7c16782e1000a153400f801b007a09740078355102a206c40c8a351ade05f4132878510f20c240c2851f08be05dc00485410a8e04343508159148a0034220818b12c200c2007ca2d057e001c0078a390026098416d8a3700063564653800b1926000436e853b19a2089414088a30e560bd46d5803b18b231140da88370b4e16bc01681b700120b7c16780051c3e15042a386a30d42024416586ad03da1b945e08a2d188a28e400982bf000e098416d8c5900063564668800b00021b740978c930076329c0f58bd2801f28b40018a371b563564653800b1926000436e853b0026334411280070502228c39582f514720afc13082db000a1534097803d04ba062428f818506360c640f08219018a2f4c2d385af005a06dc5e0852d0a4e0a8c04e82cb0d5a0c4406380c30aca0b6c1708001003e006c70f88090522105c4b08e2e800f000400d801f000a00f42a6825d042e000c6ac8ca70016324c36e853b002633441128a3905f604d462c81e911461cac17a8007146a10bc6b687851bc200ec0cb88370b4e16bc2fa800d09aa0bcc40a816b146e36ac48b858305961ab42b281ed0dca08a4293878d0d521044623827d0c9e137420f400d9c5e387c40480fe8013) (ReplayFast.packedGroup 0 0xa39000228b4009847f145d00065178de1145a000c6ac8ca70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008002000008080005000000000000020049000000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008002000008080005000000000000020049000000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008002000008080005000000000000020049000000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 84, 87, 90, 101, 156, 158, 175, 183, 205, 219, 228, 231, 234] 0x49008002000008080005000000000000020049000000820000004000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
