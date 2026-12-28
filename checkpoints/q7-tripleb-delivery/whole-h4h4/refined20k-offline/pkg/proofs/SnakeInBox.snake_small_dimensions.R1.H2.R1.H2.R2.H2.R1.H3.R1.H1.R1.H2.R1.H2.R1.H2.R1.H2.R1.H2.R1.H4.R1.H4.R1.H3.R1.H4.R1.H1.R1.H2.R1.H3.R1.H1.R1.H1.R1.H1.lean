import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15b6af292)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe1642b817) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1aa34c62855)) (.fork (leaf 0x20220438861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61cc31853) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16c6d129c)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2444788b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10116f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c868)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2bb)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842f851) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1776e72a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1be36c6585b)) (.fork (leaf 0x16224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433829) (leaf 0x11a804))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15eeb656a)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xee17c2b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3746a895)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1508f0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0x122814))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1686c929a)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21642b849) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2444688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca35462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846f8d9)) (.fork (leaf 0x10d197) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6704e)) (.fork (leaf 0x1da2c45688d) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15deb4566)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa25449815) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16f6d729e)) (leaf 0x16e2d459893)) (.fork (leaf 0xba16c2981b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c23646a859)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x108a0f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde19c31847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1656c3584)) (leaf 0x1622bc568a9)) (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1b235c63857)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca31461845)) (.fork (leaf 0x1de1bc35867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a6ed2a4)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742d855) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61dc39863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b435863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3d877) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x87)) (.fork (leaf 0x17a2c4568a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc296)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c23817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x151872)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b616c2981b) (leaf 0xba15426845))) (.fork (.fork (leaf 0x105139) (leaf 0x1ba36c6589b)) (.fork (leaf 0x14224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1696cb594)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15d6b3294)) (leaf 0x17e2c4578ab)) (.fork (leaf 0xb215c23817) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea35469855)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e88d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14f86e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10616f) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x164ec2298)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2bf)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842c851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e899) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xf61bc3686b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021f43a86d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x85)) (.fork (leaf 0x15a2ac5288d) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb296)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae17c2b817) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3544a855)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19631461883)) (.fork (leaf 0x1da1b43584d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1736df2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1d232463889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0xea15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x168eca592)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b21842c857) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x10f1c5)) (.fork (leaf 0xde19c2782f) (leaf 0x120810))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023846e8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43a859) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x154878)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c69853)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x79072)) (.fork (leaf 0x17a2b45288d) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e6b5568)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba35462895)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43582d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1706d929e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235464859)) (.fork (leaf 0x13e23c4580f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131c7)) (.fork (leaf 0x1021c43786d) (leaf 0xced96242))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x165ec4586)) (leaf 0x1622bc56891)) (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c698c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x153876)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742d84d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x12e25449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227448821) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61b43584b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5b036)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd296)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x176ee62a2)) (leaf 0x1762dc59833)) (.fork (leaf 0x1b616c2581b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a224447889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b635469893)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 50 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14e8ec)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x10113f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235469855)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b44682d) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14a864)) (leaf 0x1622bc558a7)) (.fork (leaf 0xee1642b847) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea35469895)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744a81d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16ced229c)) (leaf 0x1822c4568a9)) (.fork (leaf 0xf21642a849) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10416f) (leaf 0x121812))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c8e8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2bd)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1021842e851) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635469893)) (.fork (leaf 0x10817b) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15422815) (leaf 0x5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14b866)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x172ede2a0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b23544c859)) (.fork (leaf 0x15e27c4780f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0x122894))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x168eca29a)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c63897)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023846f8a1)) (.fork (leaf 0x114197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f52a6)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc21742a84d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61dc39863) (leaf 0x124898))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1da2c45682d) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15e6b5294)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xbe15c29817) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21b43584d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16fed829e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101c7)) (.fork (leaf 0x10c16f) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4298)) (leaf 0x1822c4578ad)) (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3646b857)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f897) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17aeee2a4)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc39853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x17a2c45688d) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x161ebc576)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e2644b893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1518f2)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14e86c)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x103163) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61bc3582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f879) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15deb4294)) (leaf 0x1622bc5588f)) (.fork (leaf 0xee1642b817) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14f8ee)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0x10716f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394628a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1656c3298)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21642b855) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be3646b857)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x63e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1528f4)) (leaf 0x17a2d459835)) (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1bd)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7)) (.fork (leaf 0x17a2b45582d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(finish h)⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1616bb574)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744681d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10e195) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ba36c698cb)) (.fork (leaf 0x12223c46889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0xd159b244))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ae35469853)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1696cb29a)) (leaf 0x1622bc54831)) (.fork (leaf 0xf21642b849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1548f8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc21742681d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61dc39833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744d895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b2354698c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f4568a5) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15eeb6294)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1ae15c29847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x102131) (leaf 0x1ba35462855)) (.fork (leaf 0x13224444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xfa1b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x150870)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d81b) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcf597242))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023846f8dd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1cc31853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d61b43584b) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x17a2c45682d) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1626bd578)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x420740c815))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1be17c2781f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x176ee65ca)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x14224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e334658c3)) (.fork (leaf 0xf61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21a433849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b635469853)) (.fork (leaf 0x10317b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16bed029c)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec35863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5c50e44278926127c20bc9cf14e110461cb839d062d102e84b90a6876b0ed477b4409876a3bd2203c3b51de510161da8ef088070ed4777434b86963832200c34b1c150ffe1a58e0887f30d2c70343f3869638121adc35b1bfd0fc61ad8dfc87df0d6c6fd43ed86b637e21f5c35b1bed0de61bc8de087d30de46ef43e786f237721f2c3791bb50f8e1bc8dd887c3002c6e843df874e35ea1eec3a71af10f6e1d38d7687b30e9c6ba43d786fa35621c2c3851a910f561c28d46870f0e1c69d43af870e34e21aecd2b075e0d7468e43d3875e34621e6cbe912910f1e5f486ae813b2f9c04e405997ce01621e0c3c706250efe3cc8822877b2fc429283bb860a0e221dcc75d0ebe30021dbcf0b1e1a0c1e1838bf0876b3bac0008eec8767276c5f943959aa2354c1c1c69317e50e063568bec86f3375419d8dd686b737cc3d28df4869b378c61f8de48697380419f8e02837337046df8d951872365a084c1091b55002e0058dbb1b560d2400583a3074e36ec0dc8d6b1af6363400583a706fa36ec0dc8dbd1b4636946ca8d971b1235e41d98d68869335fc61a8d80837336ac6b08c2b1ac5002e1da81b9074e35f41d18d6f072a357c1c28d4f069a0d2c1ad837907020d2400590a52146337a005c00b19d90d261a48cfa87030e04682437986f2344a1adc35b1a450d2e1a58d32869b0e0c6a041b9874e0e8c1be8385070e36446c98d811af635ac6b68d631ab6352469d83b706ba0d3468d8d1d1a2e342c0dc8d08876f34ac3998d26876b0e9c1d1837d1b4e36a46ca8d97076236346bd8d6d076735646a88c251aa50ec66cb8d951afe30c46c043af875e341c1978d08875f0d3468543a79ae20cf46b943a386fa0e546ae437d87460e9c1be835d069a34b46978d271a36347468b8d0b035634221d3c3871a790e8e1c28d4a872b0e541c383831a7d0e561c28d4c870f34d40018d36870b350c19a8d4487070d2c1be8d3086970d6c1a58d2086b70de41ad8d1086f30e041bc8d0287030e041c190a3214233721c1c00b19d50e061a48cf886fb0d2c1ae8d1e86970d6c1a58d0e86b70de41ad8d0086f30de41be90a1213e336a1bec00b19d10de61a48cf686bb0d2c1a68d0c86970d6c1a58cfe86b70d6c1ae909f213a33621aec00b19cd0d6e1a48cf4869b0d2c67e834d06b6426c84c8cd486b7002c671434d869233c21a5c34b069a427484d8cd6869b002c672434b99e60d265f38cee80172f8c6704009801231fc0054347801231f40054345801231ec0054343801231e40054341801231c400540078012315c0054005800a3044003433f800a303c003433d800a30340034003800a302c003400180023024001433b8002301c001433580023014001432f8002300c001432b97d22f945fe431797ce2f8c5fd431597ca2fa45fc431397c62f9c5fb431180162f84004430f80162f7c004430d80162f74004430b80162f6c004430980162f64004430380162f5c00442ef97a6002a176cbcd00150bae5e5800a85d32f0400542e796ce002a170cb6500150b7e55a800a85bb2ac400542db955e002a16cc95b000d0b5e4ab800685ab255400342d192a6001a167c94f000d0b3648d80028597246400142c9922e000a163c90f00150afe486800a856f242c00542a78f6e001a152c7b5000d0a5e3d98006851b1ec4003426d8f5e001a133c7ad000d098e3d4800684c31b1c003425d8d8a001a12dc6c3000d0916360800684731afc00342358d7a001a119c6bb000d08c635c8006845f1adc003422b8d6a001a114c6790005089e3378002844b19b4001421b8cd2001a107c665000d0836330800683cf197400341e58cb6001a0e8c659000d06f632b80068377189c00141b98c3a000a0d5c61b0005069600386190009067e00386170009065600386150009062600386130009061e003861100090616003860f0009060e001860d00010606001860b000105fe0018609000105f60018607000105ee0018605000105e60018603000105c600485ff001505b600485fd0015057e00485fb0015057600485f90015056e2fa800882b317cc004414f8bde00220a6c5eb001105262f28008827f16f4004413d8b76002209dc5b9001104e62da8008825f154c00441258aa2002208cc54f0011044e2a68008821f129c004410b89460022081c315000903e6188800481eb0c3c00240f1861a0012077c309000903b6170800081a70b7c00040b385ba0002058c2db000102be16c8000815b0b5c00040ab85aa0002054c2d10011029e1658008814b0b2400440a3858e0022050c1890009024e0c28004811f0604002408d82fe0012045c17d0009021e0bc8004810b057c000407b82ba000203cc159000101de059800480eb02c40024071815e0012037c0ad000901b6055800480d702a40024069814e0012033c0a500090196051800480c70284002406180f6000202fc0790001015603a8000809301c4002404780de0012022c06d0009010603580048077019c002403180ca0012016c063000900ae0308004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcd433d466b917a2fba32dc8b717dd17de4598bee87cf00242fb4387849e144205fc3e7017e37246e58dc11b7e06e41c380bf1b920f6e6df87551b810e1e5f581351b5636bc6cd8387069335fc3768d80817f196c1ed8dab06920f6c6d5866b0cb602fc1c38d9d1b060f64304839507aa0ebc30e83d31a2a305c68b466b87b636ac32d8beb1b2e366c05f8386869336546cd8349070d02fe6bf80bf1b0119a619983390625199e5358cc514e1199672088311c85198e41483be84c7207c131882d065519865238a4f1801197e5908cc71631187630e8d2887b70f6c6d946118c2241aa32ec61120d1196e1ed8db4872b0e546aa46098c12359232cc03d00920d9a32bc5330a422ffa32acf5f073e3d82328ce93111e3a52327cfb114863eca07ac36501ea0d9a325c83f04120cac00283168c8f3b442798ece8c8b2924600464190f22fb231dcbeb01fa30b407d463791f222ca31ac6e9116518b61b68c1506d118ae06a85d7050d18a64798bec8c4f2fc418e8493009518962288a708c4728fc51d8c0082032fac0828c15020118865f7819d051e0a0a239cbed0d5611ca30fc52f03261422279c90517d913165f782950a8109f65f7829504fa0f86110821f06250f76355873e87af13cc5fa43b18f46206a1d3c19d0a810e8e0b5829d03850e3e329837d871e2fc21bcc32f0c590d6e2628bec869b27744ec8314869729bc6668a6a821329fc54284750b2d002e1a6861f06960d6c1c28df106f20f741eb800b06fa0e8c1d38dd11b7e374c6bf83b1021236046bf8dc11b7e35446a980e10de62faa084cd591ada04246c08dc10e4e358a084cd7b1ad235e46c78da3021236da1ebc3d71b120f840dc8d9e87bb0f840dc83dd1b4636e40058dd28c3f384470d434d9c5a38ac30f834d1c39187e1c28ded07e210041f4ce111c310e161f4861f07b636e41c283dd1b49187e6e783db1b6636ac6e68dc1187636fa1edc3851b42367c1d8838786ba36121c2c35d07ae362a1aec3db0c3e18841c283870c3a0d72310c3951aad187e3048d668c3b349c3298d248c373b740038ede8c333c640028f1a8c2f3c9c4bf8f288c2b3f8424c8fe28c2740ec28d903c8c23419c2ce90648c1f421c1a3908887bf423c004909087bb0f5c6c783df0c120e8c6b543d787ba183c1ca83d68c1f18246b443959aa20e545f580911aa518365f687a311e6220212ace9304aa3a52305c48116e918266b083811ac5181e6df8dc10eda1d9c195460597da1e8c245c8f30915180e17d833305c518065fa89db0b7d17fe4968a208bfb1b34319862c8bf711ac18a421b903e098c10d832a8bf32b3c65e8ad08beb285c5f943ad84162ffa131c81b04c6207a1d2c3ad074a0c5a2f9c8ff0f3a206a2f8cfb11f6629445f945ef841207022f6cbf516ea333c5bd43c187860f022c5c58b17e917ae47c873e80972fc42088317009611fa2f4cbf5175a2dd2078c41b01e210822f2c19d0a2607122cecb890b3a2fd22e5c7430b36171e3a7832a8b7f2e145be45bd8a16143c5ff45bb88de2a142dcc72317d516de0c982ed82d207cc0e442df807e041a15fc2df057e0bb460045b58182031418945af896e12d418945a797e212641c945a197e624bc53f89db170a164a2cfcbf3143a32f450f459b8e8608bc39f459788220d9a2c9ca1917e516063b4876b180115f657f8afb15f22bf419587630eca30022bcd0211602408a2bbc445083a15d65268a53065515c620883908ad729345248a530656159e41c8c00847b08f461082408acb2fbc1588563831e119a2b0c7f3038e310c0e042f985f210e420e455f8d0a1c72240c9f3090113fe2ea84ff119e2fba2adcb05160630022a9c897112230022a8c823190a2082286c8f90a190e361c68bf08a9f391c72e454d94422fca2a2cbed11fe1a9443084be89772e8425d454184fa2fba29ec535071d14ee3c2877e8a6f14bc1df4531845608d43a2452da09e0d0c82844a3919e128a294cf831f31149e7f683411fdd13f683884fc8a3f12ac2c2451191062fb2286c8cf0d9e130445f450797e214bc1c644ff8baa2fbc367849c89d71bd437f84eb09d1131e263907a89fb131c83c44f595f62be4600449989322fc2279c58f18a21612276c4eb0e8909fe5f7827f189e09ea275cc850e8d13a637a86ff0e8913965d488fd17a912fe25f8bec89c71b2c33d44df8f160caa26dc84d0efd12f65dc84bc89ab23ac415882289a320ac4178c00898f41d41a29076898b23fc25f44c190ca218c18a44bf975e12f63d18878894f27bc25344bb9756300225cc86110be0c52254cbeb119e1b3c38e44a793da0c52252cbed110632dc43d44a397de238c10a827c8943096c146832a893f09fc5f7444988922fca13dc27b17dd127647c88b689172fb442d8baf10f112064f8831488ff2fc41c88c5d071911f62ec8b2087230e445f8428597de0ac4142447b850a2fba23cc58917e911d6190831b06250c96196832488e72fb45d8887888e32fbc1488215050111ae3cf881a88d30cec3c1877e88cf0a14629827e88cb2dec5fa445b8e422faa229ca93153a3002222ca3d088911465408a791801112e1e783d10625112616b8a1d088b290419544438e4a2faa192c325062511063cf877e885f2e6c5c5858c885b24b457e8acc88571614214c3cb07920c4a16bcbf31432) (ReplayFast.packedGroup 6 0x1f0e0ce85f68f8309742cf47bf83320c4a3decbeb0afa1ebc31c86be891f123c05e84608f771a7c44986b88f73059c0b981608f6f08c412d87448e072fcc49787028f6b2fac346874d08b51ece3748beb15061a343a688cf08b51ec646388be8f5f2bf457f832a8f5b1a6433d438387062faa3d5c1f70f5300f42c747a7965e2c923cac033018e06442aa479186020b8a3c6c8f517d91e265f5829d010603f2358c18f0bed0aa614a82a90d611e0e25984b106251dfe0e08c4103851df60f981f7062d1dee06a848f08c11de614e816703851c865fa8b850ce11b86370866c8e3325f45354715950a29fc5418beb0a2600fc1b3471385922bb2387c2cb15d91c260b481c88e0b3efc7d28f871f211c0e5f98a7f0b251c067c68fa68df73e347d0464b9eca3dea323cf391e9d186e79c8f548c2f186c30b461d9d323aba30cce991d6917762ee8e828c2739b474146119cda3a222d9c5b31cb90f8e1f18e388c1f388471c440387c638ca1f6ce211c650f561db87191f6d0ede1db87151f450ede1db87131f1d0ede1db870f1ef90ede1db86471ecd0ede1db86191ea10ede1db83d507da100c78043b7876e3cea1eac60907aa1c2476346098bc21c1475845e18bc21c0c74d45e18bba1c0474245dd8bba1bec73745dd8b66187472f45b387e6184c72443f387c60fcc71a43e387d60f8c711402f801e0034197805108ea00ba2a4c8370402192a26dc33b0f3e1e1c26d42c596c62532161c2c50585151e2a4854680bb152402e42598b6609620bbc5b302ed027e2d9809e8a8717842a1405b8bc2016a0a9c5dd02a50d761ae8720875f0d746d783af0c1e371a1f5c35d07d618246d8452d8a5a184238ec71d0c211dde80f902c8eeb407c8154773a03a40aa3b8d00120211dbe800900e8edb3f44203476b9f5e3f0a3b4cfad1f851d9e7d78fc08ecb3eb47e047639f063e6a3afcf851f311d767ad8f708eab3d747b8474b9eba3dca399c3ff1e890ed675d83b48e5b3af41da472b9d1e3a92394ce911d4d1c9e7328e788e4b399c73d400b80163952391c00b1ca51c866d783ea86bb1c841ae8d868e43360c6ce43dfa0fe0f7a200d07d07bd0fc683f908287d341f484140bf817e38f21e9c0bf1c75002e05f800b1c7d0e161e98e24817f1c841f4840107e202fc1c28dee8e430f4c714471f87a6389a1efd08107bd131e83984c68c234184308465da0ba1972296d0390a591c7681b852c881340d42044615a0661022203cfdf080d10167ee84048a4f3f6c29386151fcd149e2938ff28e333e7c38acf8b0e273de4387cf630c8f3d3430cc3b71e6d0ffe78383fe87f33c141fc43ef9e060fba30bceff07d90ede20186170c323bf41db8f0e8c33186478e46178c2e3caa1dacecd07690f9676583e487b33b241ec461b9d8a0f52201c7090806186c76186471da5186e30d8ee08e133ab4382ce970e073a04380ce6b0df7396c30ece450c2738c41f9c3e31c3d0fae6e283ae87c7183c30983f307d6379c6e183e28c273844709460f9b5a18266c18d98872b345c1ca440b9a2a0e521efc40b07be183c84643df87be4252205c40b0c12183c845460987be424a296c52d209a184c821452d8a5a415a204c4092096184c82044098a5a4152203c4070c2a3faa203c5271fed101620286151fd110162938ff487ff0ffc20283b71e2d101630c8f2487ff185c79943f987f20ffc1db8f1487ff186479143f98c2e3cc21f7c3ef07f20edc78943f98c323c821f7c6171e5d0fb61f683ef076e3c421f7c6191e3d0fb630b8f2c876b0ed41f686471db50fb630d8ee887cb10241f286471db10f9630d8ee687b3101c1ec86471dad0f6630d8ee487ab10141ea86471da90f5630d8ee287a70f4c1ff80bf1bd60fba1e9ce111c2d0ebe1d783f907da0f946f443af9c2238521cac3d90c120e541ea83af07a6187237bcfd71faa1bd65428bf2836706cc0da80930b2d159e51f8a3b0ace11122b5ca510ad510ae5fa85ad085519167d88fb30be21912379cbef033a1312365cbf30d1a291c50e467b866a1a0433d4689866a1a2433d45ff97e629142ff407d866a020c03e46c997de23e431a46038002180a2fec32f0bf917be01e85ee8b7f2fcc4988b85143514ee19d853a8b0316fc5fa457d95f22bec2c0857c8abf2fac36a855e89c70cd427144e58012139215dc4f30575110619d84408d8f20dc1008dc11b7e1d6c3aa864b028a2faa362c06f00c6107a361c06500ea107a360c4251852107a35fcbeb0e3e322c22146bd94da326453a428197de150462282808b1f071461e81c68b132fd42c78c530b1102d619e80b48b1b16345fa45858b0a2fd235dc88117d91ae643d8bec8d6f000448e45e7800a25721a3c3470bcd1ad638e8bea8d6322e45f746af916a2fba356c33d0d911a5e50d8bf282eb1e945f38174813b0e0404e42e380020b8a1e3c381078d1a5650e8bf28d270d0455c416186760582347c33500f903ee07d8bea820b04145f540fd81fa2faa07fc0ff17d51556197802e8633001418c418b867e062a1a1c3430aa901ce00180728d170cec3bf42d3800e0b4a1c5c38b17e11a0e1a38bce87270e4c5f8438987122fc233fcb7917e919e60048bd48cef2dd45fa467591762fba339cb7d17e919c65bb8bf48b0f161c5fa466f85022fba141c28317dd119e2338bee8cdb))) (q (ReplayFast.packedGroup 6 0x2fac6cb8134936f1ccc75b875d07ca14a41fc87651e821db47ab876f1eda1dcc7c0871d1f2a131c7d488eb1f7a13f47e6865d080a18543fbc94b0fed10ee21d8bf2936b2fac01f829d01f520a64148797104512f625e8bec936727944f48314936325ec4f28a6c935f27a4354866c835f06bc006832d006a26824d6cea31cfa3a1a4d5cbf1063e0ef24d4c283185e09ea4d3c7af15e526965f8837d18b60e324d1cbad0b0124564ed891493430c4c2da8554875f0ebc42a832a933f276c4ceca8314d907360b381cc893b12745f74207852a0712020c041008e03ea101c203040e2ffa4cdc09b0d1d266623b8bfe8cb303d432c8316932f1bd453849959296402a4c9c3050d8126460cc8978931f1a3419546f18de21bbc18a498d82d62b224c5c85b13132ec45bf4987860e1b024c2c685124e0c5220fc42118b6107a4c1c8f50c81141e02b850693030c1c1828af487072e144b9409181220e0a4bcc51312d525de1c8830715d925d653885a692e72b3464d8ad292e3216c465496f94a61ebc4b6c00308720c5a4b5c03f0385165e18f859692cf2fcc4938b850a99259607c81030c5925860b3829d04751c66535871912c1258e4be896192f61302450c9691141071e0b581c681ff03f403580fe92bf3904721820104120c5a2e3c74d0b8d25760e1808d03891d1e3a18c8d0e8d04ce5448a6e811f08ec047823e826304c40998bfe92b705940b7816092b323e43d84957806e066c0e1495597ea254e5d78b74826b06e41f581351b5525461b18c6306d5111e37a8499088e29d224ec6e90939229e19f832a8ff72fcc45386968def411c37b8ff91ede3e047b487fa8fe3411c3f8476d8dee1db2293c6f70a4d1c7e205871e8c2f201430b43ef900a0fba2f0c40b072a178475a43f9900a0fe2399c8050e650f4e20583d2870b102c1c243e3872a102c1f140bf881602fa2eec40b072a17721dbc395100a102c1db4403872a102c201460988160e54304494f872a102c2f08eae8b67102c1ca85b287e7102c1ca83f287d7102c1ca83ea8373102c1ca81b88e4f002c393472580161c9238ed0470e3914b6823852c8813411c2044615a08e18523b8cff90ee11dbe7fc876e880b1bdc20244078dee3f4c203494d9ff23ff24a5cff91ffd1b6636a86d906290c06180841a834f232449d41a38346069c18946378c6e2fba4a4cbef050630dc23d46cd8d9a0de24a3c1ad035e0c4a4a2cb27165630024a0c1890c86172a389c85710b223cc3d18713062a06ec1d8493f852a06740e1493b91f222fa49bc69719721a5249ac9e113c60c5233fcbaf170a19fa455c85917d910ee54188aa88673a4c1298e94865310cc21d8bfe86470c8c194831292672fd442d8bb10ced1f1e3e3893190b62fb2495cbed175e1e8c35d492982d61e3c12149258f5e2b42491c92715a9247e2ec8a70923b15e4813491b925a0caa48cc39907362ffa48bc41105ee0e4a48aca7f14d918c631e863106f1244e5f886551ed92446263865d09fa23aa487c6b9195e19021aec8f510b20d72486c4990711242e5968b2292130c1c2d34723924e2b2a005c40b0e46002c482c87d1c5d002e1e9800a8817378c0b58de4872b102c021839491d742141ef48e78dc61a9433648e58176066c02848e3833a237e292850891bb2fac0628295006603f246bc6651c39234e0cd88b4890b121423047eb97de02ec3f5453d97e20c1429e48d18d8a1b0c08248cd87021aac20f48cb975e2dfa461c315117522f624c8a9f084922ee373864906f104d66e081351b7d222e4458af28197032c0648a6c91730c142468424916f1b8c373831488d30c543d0846880a3014445ac0330aa91d060f2820f0e8122ce3a281d10e7d22c63a88753180122b63a6869f0e9122ae3488592914f322c2a648a38e9a1a7c3a244e38d4a138a450cb331649227e158827e912b0bf4171488f95222fca446c0370aa901fe04b807e91170b5457647598eb21d5c6004887970a2fca3fdcf7f1f2e3ea43fd488390520caa115c23504561d02209c4131f390ebe74988991d290d76352864083730d740dc83ae91033da443fcf3d1ea521f672081fb1c8521ee7d8843f1f650a963cc8af3054a208a43cd007202921d644e832a90e7390441f8e4290df39a4738486d97da1e5c41182970a2121ae5f687970d760a5c411486984620caa433c8530a212156749889d1d2915d67d885751f65214e119822b0d29210e13082390d2920ae0a38316904b1534122859290430504169481d8422084c189481997de0a540c7849e902f390441b8e42902b1e8c1d881e510451fee3b587050eda3f343b784050ff5204e1c0841a902337046df814b828a052c18b480f8d160c52406cf9510173ea47de407f80fe1a3a403cfbd1f99086e0c4818503ce086a402cef90f9e3bea401c0530f290bfe17f82e28ff71dcc7ff87f10fef402c3fad019204d1fc638e8615098e19741f484fd08011fae5f782950ac91f9e1598bfe8fcb39c4743466f97de09ec621866e8fc72fb43cb88890d751f8615382670d751f7e3a48c8f0e851f763a686a10e891f6e28e85088fb31d3c25047d797d61a4446d86b48fab2fb43d186ab177219023e9c8cf117d1f4606180c706251f3e4988bf28f9b29f454584f48f97144c3e4c03f06c91f1e2d685b10ced1f1607a877d0389) (q (ReplayFast.packedGroup 6 0x926208824912312f9e5f985f5199a1a5a1f5c3db07d52f965f98a7f0a992f8e0488696930b2fcc3fd89850b3d2f864bd87a697bf0a844528ad897bb175c5814bdb95e2330457947418c8611ac40f83150d4e1d025ecc16b15952f5e0d0819908951f565f688ff0fa92f565f7828f17de08541d3403b8076011c1b44b058b72116c4fa80430542070a453c4631609201621c8a4d114d0e967af83a51ec1149e1ec8e9d1d65102e5f782150bae2b621eac7a315ed0e563b88527081620141ca83d51f950f663b883d88c2f1dc430b43e58ee20f92396c7710e590ed63b883b497a72ebc5884bd191fe2fb2339c5b10b5a19ca453c8a7062d2f3e47c881e85e30bc417149b797de08541488ad8917b126445e8069137926263b88e770e523a2c1da886f136d01864f3898880bf017c030841a80d31094034841a8fef16b42d884648ebf3cf47ac89130e963e043af8f950eca3ea43b68fbd0ee62a543fb87f092273d644894bcd97ea279c33b4bcb807e24fa5e4c6cf119222fa5e3c21d0796026c03e464f8c9e3e72437cea1135a19444374bc58f422fb25e1c6f508de29b41d94bc18f3220cc4114bbf97da21b4648886a977b2fb4479891d062a1e7428843478b320d1a5d5ca0b14122b2a442c8ff0f4622125d4c7a310452e8637a8a7f0f952e7e37a8364889311245f940dd8c660c5202dc05b01b92e76002832a973721444ac4b9780d604024c7c4f3050511264c78448961719244924a3d97e628f45854b918f5e2e3e49e8af4971305ec0bf87850f3a203a5bec28f00d91b9e4be86e696f72fc41c98c1b06f92de65f8853500ae0e225bbcbeb05222fac096810096eb120c4cc4b6b8f3a1a2a5b4c7a10d152d9e4b4891496cb212c46546e78dce2b925b1c4e716412d865fa83b30ced2d7e5f5891b19021ed2573cae717e91dc676082a11d7d02fe3b880bf16ba38da05fc0bf1c9d2d767208e43189a38ba5adcf771eea27923b0c75b0ec20caa5accbeb052203fa5abc6ab11652d565f788f30bed0bce17982e296a725a45968b2496a306840284a3787020c1c51b849708352d3e0fc81f517fd2d2e342866c9693392c3328b479c3a183c7258e4d10fa38bc1f6469597e62a1434a499d869a26725a2c9e5133a2fca5a1cbb50cf12d065f7828f103a150259ecbbb167316b45764b3782d208040e44b358dda12045354b3391ea1b3c3a24b3191ea2ca636788be962f3ee47dd864f1f3a1bea58acbef052216d42a048839106209a589c24100da024c2084b118f462bb2586c04306f12c2e49687fa8c9b19341c44b098c9a0e32582c46d17fd2c0e5f782910192150249ac93513d1246e48d8bea924b23fc1d8491b8d1a1d342dc4383970a1ebc49283830f16246a577c4ad095e29ca575d02508112ba603d8a7295cf276c56b4ae593ce037e54f8a6a813f027c06f4ae39d26093c74a4ae192f625f425c4ad997de1504619828295af2e144a54ad5811e0c5a567cb2f16351ca63948ac99cfa3a2a561c5d50b5e1612560c2911573085414349ef8022005c1e082fb091a106a4a5cbf50ce232dc33947bb9b5606e61a481b8880f2b6c5f684f50f5e2b7c3dd43ff92d227ba1f7c40707fd0f661ec83ee87a70f4c7274771817e39421ffc94b0ee10fe61fc880507fe3d1a53ac3f91e8525361fc8f408a4f149c4a644059f9e1012539c0d714e520e65f98575107a20e4322497788fe25da49cc01514e91ade49c86b6956f25f458c4ab597ea085c4a941a78d9e069a559c48d09322ab24a0c1871281014605c80508cff19fc5fa4ab1908a2fb23dcc84f0d0e1b82234c18d0f710eae0c18468809f013c1d54aaf8c9217f24d4c9a917dd24de49b8bf291a70314469435d86ba2fb2307c71f0c1d2ab654186d114e1243e4878bec955725f44bd8314954f04645ff4aa3895a12bc1894aa197ea16bc2c34a9b97ea17542c34a959f9a1012548c0530aa92a2628c834685270a4c1448bfe950f0c5453dc79d108e1e1a53ac783112929ce06c83128f0f1e1c34546cd8c921b32533cafd127a2bba52bc88b065527464e8894313d1290e48c836c944b24f4510c8150655287e40a82a50655287610a8a1b852208fa50cc4690629285e249846088d305fc0bd884708d1105e54184168edf033406883128edb1db43b74a1597de23cc4be89f694272fbc4bd891d0c6d0eae05c819111690ea61d483ab17fd24161f985b30a9e2412507ca8314e1018e0318067047d04065f580890201281e4be897b123928167dc8a01929a3f2429349fd919e24824fcc8f513ef24742fb406f80de01dc11f406b80d601c411f49f597d6116c64085b8910720b444149f1919e247445f49ef92fe0db448c8bf0923b216442b831491d7008400f881107b62faa3bbd003200e406c3bb871d098e23ac27e865d123a18524f6cb930d0527ae5f782a11243196c65a86ae900f201c20243ab9ebe0eac7b046b792421ada4f4c9270d6d0ea67b083a91ebd27964ef8bf293c30d2c5f949cd97ea161c636858c93972a0c53b49c9839630640e449c797de17dc64a8674938b1a7c5f646df93660c544bd8a6a826b04d436f8d81037236ac1ed80bb1b2a0faa09acbeb1b2e1bb46c081349387065c0cd831293831e3c5978aca937f3ec443d89bd82060c5a036c23b00da09024ddcbed1cfa19447438e9c9373) (ReplayFast.packedGroup 6 0x29cc225858505c60c1c60f4c2197ea308457f879915e62fb45dd8c3f878a0f5a61dca83187630f62978bf0841f0cf420841d183a2083c40f4c3b97de164c4938bed18731e8c61bcbab1239308658282d70b8d1a26610868908b530d6208837300d10a2e1458bee985f0cec3cf8c2f14e530c67d884351f652f0e5e1831485170a2c1558282985f2bb418382e28877249c21d4c2d8aaa180c1f04485914e12122aac0370aaa0ddc1b44c238852180a079c0f30f952d6e32e84fc931326245f84aa789e60aac5f6884710921e8c4dccb1f0629042e1b2836902162a9a4c4c52b123124164e78a9f15590d261a489b88ebf2d6c611875e90bb2d6c61189888fe321741a48904872b2d6c42e834907291dde61187768def2d6c61186f68ee3308c3f8464b96b6192a2f0c34910ba17823b1cb5b0ec514a65ad852887c70d241f145dd869221742ee43b796b621741a48771076d100e1a484028c130d2442e8608929f0d2442e894e8b670d2442e85b287e70d241f9454f90ba153a393c85d0e4d002e42e800b1cca39ea263cc23098d13f661184fc98572d6c7bf4c2990ba398a613c85d1cc12f965ad8f809003010c40081c2979f0a640fa81c897871e845764bab91f22c7e324881a95bb1e64488caff17b5223e54186dd14d91ee601b802e8d13223c1b245bf97722c421fdc6dd117d052623787ca815f308c296891080f305a44e48093048100ae5f986eb04ea097c13c826f018a2fc40a483fb163e25ec4be84c113b6038401580af12f625f44bf833b02c22aac5f680790d4a1a243dc823a815f09d412f802b0c321bac13c826f018a2fc40a483fb163e276c4bd897d09822e145bf80e112fe16d421489390f9e2b745694087807e03ea016c00717fd00ae375827504be09e413780c9018203140158bf102920fec58f89db12f625f42608b8516fe021c070897f060a05ac0b385b5085224e43e782e51596146c597803f12ba081c2df8a2b005a2cbc37a8a83015e03ea016ca71093201a418b802d0ae116fe3e785bf0a9a1fec04886f501f52cfe321883f179d2c7e4bf8bf5085627342d6833b0b0a25f44bd8aab13ca2fcc03c825382ce05820b9c16b159905be3e7862c80f30c143d2816f02e618a403c8bed123a1a9434485110f72090c2cc85950496094c208881b0ca60e3c1c884890cad2c7674f8e690c250fee0a48bf104f209d41fd8ab1863e144c46f43fb82920314137827904be09d41fd842b156230943fb8886956309bc062827902921bac13a825f019203040158bf107f610ac5678ae50b6a0c1455880eb01d22c6c057c51b165a2574103847506ca196405786c4956300fc5e180fb133e2fca494c51b03890fee0b38619163d052606280c104be09d43c1814907f602c406980c501821e0c5fa81490dd624a45fa800112fa13044b5c0e117e524a60818b1b0a362f0c3e443fb8b6a0cec03d83fb1636186628d8b2f12d50fee5fa897d12f61204072c4c101c71c845f940e197ea276c39040a98c320f62043cc250fed011e63083628057011c07280e30176032406280c104de09e413a86eb0152021c13a80e3015200ac1fd8914810f2fd42d6878308562fcc0438783163225fc5f68bf1060a0cec2d688f901c2256c208867386ce2562070c065028a0384073c499153e1072070c9e10e8a1a94555402b81922fcc4ed8b85015219cc3758bf116ce011c07280e301ce038406280c104be09d42da8475122a00ac49484dd12ba256628d8b2092532e140328bed10b62b9c0308429083d137618b841105ca0daa1fdcb2107eb146c3bc4103965a2c6a054cbf107fa052413c8275063e02862898508810f25a41fd40478206011c0a48914808f24a41fe808707ea2fc418280a9008e022c05084dc815309d4494827907fa02a4087c31f17e102a62848bf1060a021c054813f021e0e4c24a85bc92a323d442287b09253040c48acb2f1641011e03a80471379021e0818b2f010e2c822d8c49507cd021e0818b2f0dd6097c13780e107ea24a403a80e501c605241fe891512fe25a45f883050b62021a48ac1030f4d021e1218a1b0b3a2b2c56887cf06d61044580808709b916c6558895887fb14945f843fb94fe245435e89e50b090fd62d885ad184a17b45f94103820616b417ccbed15ce2fca081c27504be09e4135826f0182031407180e50206058e0228bf2829312bc25685b4808b2e144ed804197da25c2015c041005601140e285e50a362c6c5b1897f1349051e4978be4820701d40878bf50f0616142c6842b07fa0fd44f283fb0b3a04e40b1810317e61c0c4978a7f0a9a0be418b8045038a072c59f816b1755040e0818147008a07140a4851717fe0f9c2998bf082070c5c07c810312a20dac1b1897f0a362c720b1c16f02c60582612c5ad12622fd2611cbed20da2eec837472590ba398c39249ad9d1a26b2283c50717e1308622d8c830885093e129824f062d307e5f68c1b8b5a2eec588485d9cae396410bc21717de21745f647078e861c1c1bc4c178ca6269260aca6514b61532609c9952031304657e8ad28f7f06843df4c0f9506288a606c61d0c2d302e57e897298130bec1c44c07954a19e2602cbf1092e015c5f8852f063e0e22601caab16312ff61a48dab07b60fca1f5c34907d626e25fdc34d0d792fe64a68f5697ef2fb45f4c7a31115)))) (q (q (ReplayFast.packedGroup 6 0x16542cc89b900e6262419e8aa7014a1044121816518462c52607c653076128965dc8a2516212c0e5f782151605262627384f90c5a26225a4c46f06c92d165f780eb042a2d1401d8beb16922fbc14a84f909f613dc26280c917421af44bc816b08822f162a28aaa96932fbc01d8beb09f213ec27b8217098a03245d08b310d792d165a28b8511962fb25a2c7a716632b845f640eb97da2b9a074c0eb01d20d92051c27b0146150247dc8fb0cf121a6445886889c712e42714ab5842a2ad45f64b059556267a519c4c11275287e31c874f0d7d123e1e2846f091d266e42d8b308cc7217c5b542638cc60cac321826292ef0aac144828290cf171c35f484390b2315a306c411067a1eba2ddc8f3117d101e1e28b4481e70cec555408b955628cc5a5403b89ee022c01d8b8517da2b9c07986d3143d03ce4ed899f15c2232a01dc4f717ea00ec50f808b01e627644ee8bf513be2fb401d8a8309e213dc5ea83d7080e16ec2d68bbb09ee2f5427884e709f213ec4be896915562fc448e855506762f1430f86030626222c3458bc7043a266c0b588f30c1a02445828815094116ee3d3834b045e2fc424c85ad177613c427384f909f613dc30f87a311e6222c1d88815054a208c329832b166e083e1078976845f0a3c4f540f397da00ec5fa808b150613c427384f909ee2f5436e888f17e22c3c4be897b0c3e24743d188f3142a208c40a8215139a16744dc80731086219a01dc4f717ea00ec4ef85bb17da13c41eb8bf109ee2d242d68bbb09e2139c27c861f092e1e8c479888b054a13e427884e709ee187c3d186d3150613ec4798b53076220540798653065625dc19e868d082205a41178b0496932fbc5a4422f845e096c35c45bb80762fb4369840797ea277c27884f707ae30f42d68bbb0f4623fc60d8af311160a9460388150656228c52e8a97164a2cac203403b97e22fd427b85bb17de00ec5a4cc33181d00ee04589051f3a13e427884e709ee187c5f688ff07b636ac2dd8eab17de04d438f80bf0e4a30a47178e371692309c73b8729076a416c5fa8215139a16747c38e7d1d1621bc75b83e507f200ea39ac92715a501ce19587af04da17e201dcf4b09f613dc27884f909ce237c2bc861f0f46404c369808b15063f148018a6d161e25a440a83b1104626e479a80f30ca60ebc32a894d1b2a1d747ab8a5f0a523db47398be51d0e3e5474e8fa91d661dac1ec876d11021dcc6158f910e0a3e9454a89952032409c0578409204a40548038a011f723ec47d9887b14a61524402803d00760e7403945bb89ee13c427c84e717da187c3d188f310362fb4045888f12fa25ec48e86d3150629c42dd87351776190252fce2f14bd16ee27d84f709e213e4273808b15061b4c5f8861f111e24ec47c8b0f12d229c431b82a111aa233c46280f3152e2a9413784f50b1a17e42ce816b1372070c0e48043167e246c19586910a6d022e2dd89db011616ec5f684f712e22f545734971970a25c262dc21710b615041478bee91033d2c5f88f350caa22022ddc08b09ee2fd42dd8bd498b32fd42d6879107c2161262bc6a916953156158862a985f0d5c2c745bb97ea0f142dd466b85420a3c33545bb89f613dc27884f909ce2fc446f861f0b762fd4045860316a615545f687a311e620544e383e10b0a2eec4354a5f880630ba510c4450d1a167a2ddc5bb17ea022c27b8a1f8dba2f522ddcbf5078a30f404584f717ea2f545108bf109e213dc10b858509ce13e427d88df091a2fb42308857196a1e8c5dd83b1143e1c4c52f834d15e61a34592867903562cac2be85ba944313c427b82170b0e16742c28c3d01162fd45ea84e709f213ec5f888df17da32d43d18bbb143e2a0c42988430d71022e0458a2118aa0ecc1e2872098ab28841e28bf498a302441214c4f81b22072510c08b14422e1462789db16fd313e5108c45975e2fb261dc87b062e10e67d884391f6530de10c82529443022c27884f717ea0f5c2698c3d144230f427b84f107ae134c0458bed17761e8c47f881510d528865f782150c4213cc5f68bbb0f46222c57986bb0c822bfc1188a2090d721ac306888b10d21902617c54f11ae1fc2610caa90cf1303e5f782150c412bae813901515d602ba4b6cfb11f6621ec4b68574906f1a14271408b88b22fc404583b3042e20dc27b862109e62fbc61e80d901ae0ff40458b8509e213ec301831302ce05843d2881b0c8619245f68cb70972269c493868d0d3e12941308c0e937324b46084449947a112241fc643065520de04589308d2320dc41f832a8117085c27884f7011605de2ce89cc80f30a8446780788117085c27884f70116277c1148177187a1a4461e84f709e2022c4ef8177042e16145f68bbb16221e8c1658c368d232fbc27b84f113be161427c862109e62fb45dd8b110f4630bc16589b88583192418a4177842e30ea045cbf5078a022a0bace93049e3a52045c4f7042e13c42c2814f18421a4461e8c45012213ec5f8808b09ee085c278858518421a3461e8c45143e2fb2045cbef0c420354147860314e6059c0b08243014a022c15d817502ee0b02626c5c71282190c6478748943f2eec65a8bf7143d31265558c47953e29da622cbf5042e13c427b8c43878a30ee5fa85ad0b09308654184f709e2085c61d80d901922fd436984e709f213ec1fe8c2102ce) (q (ReplayFast.packedGroup 6 0x220461590031869317e0f7828298af05a42084c559cfa2fb46ca8beb1b5617741ed894f0c3a19447344c3d97de063c1478d9517d638745fe856503ba1b4c08b89c914da059c4bf876f05c602cc2b4841a8a973904721895f067a1a42161ce731375029e09280a70a7e0aec161854a89fb13f4485c969121513f65f5813909fa223c54186dd14e22fb44bd8beb156e247447983fb118a1e8c4798815156e2474590886b152e1ac258ec217042a2fb44e3cbef11e6271a27ec13917d62a0c35e84fd12b126ee73e89bb1d0e2c7261acf9d1f2e02ba27ec97f17e218ac70e8d9507d62d1c6138e2f07da04e47e28ba117da39f427e465d9d660f6227ecf351c3a0e1405f8725185239dc3948eab076a1ccc7a58bf10caa1d74745886f1d6e0f944a68f571eda2f943b1905b20263e7481784fd18761972616c31708220c62347c01f00462b8c4af8e9d0a9e39cc743465da0063e1c2bc885c8103020434744fda0b63aac8098f9d205e007c0118ae312be153c7398e871d3a3acc1ec888118563e5c7d4876b0e0a2a541f785790ee61c7426383f107be13f432e8615204e406480189949847194c4924c1985f6106a5d0cbed17172ebc5708a57970a2dfa0dbc1b702d230d41b4462b807a0e741b445dd9b2a2fac6d583db0bb902be7d4876b0e0a1db454a8773132a40648138615015d17b65fa8baf15c217b209cca5702721c842eb8beb0dba2c644bd862a96cb01a42b485a505c624645e7816706262d160408097812e1a3a58bc2e30625295e5f781390bae03aa09cc13901d51c865fa8ab7163225ec260872080b3194c02c42e385f60b8a1b6c329012e108a09dc5a50276109209ccbed06da04e458c8beb0dba290e4bd8a14913f16942ca858a8fdb01a420846b199462ed4434444f863a113a14fc29f068d113e4538347148504e609c836d17d61ac45f88bed163225ec4be831d042a0a3c60e8539078a123448e8971106e2aac5b487a1164205ac55f851b179e07245798af105da075c5dd8307050e0f5c1c8844f113d04e61b68beb0dba2c644bd862b06da2c6453086b117e20a3c10a813917d918ae50a8bec83cb2204615413996422fac36e83c5091a2a0c0f287a311e62d0c4b8862b055a208c40d881502b2194c09c436d8d622fbc14782150a82113c22e894902b20f145f8848d1642146c1a387ed0516075c17681c902ce29cc59682fb06da24643e584108fdb1ac42058bf1091a2fac3f6489f882201a42ac85a5151224621b5c36d18320daa434cb2b128a13d45d28af29057165448c47cb8b4a01a2358c82b163225ec4be8beb0f962fc424686b117d9182630486168d631b4447a891d0d620792415cbeb0f962fc42468bef031e1fb65f681e596421b441e287a3124a23fc41181e505ce2c645308b4311fe228c59587af0fd91fd61528a568fdb1e8c5798af117762e94183841b11620e0427647cb83c62c843e58b1917e22fb4530897b12fa2fac36e8a830f4624744798a15104616ec5a182eb056e25c410a83c50f46208c173881504ba1ebc5798af117762e942c58a37128a167443687ec8ee31dcc4ca87f50ee11fb62ff832a8f972fc45f58a8317de035410a818f0cde13cc0ac82ad17da20543d183b11046194c5908b1914d229845a187cb15c22ebc35d8641054a21a23e5c3c5042a04e659582e70f46123418e877b04ba11b43d78af315e22eec18389870b160e4409c89188f632af42a64787851e085462a425d97d61a342cf825d0cc20adc22d46ef97de035444f440b97de0a3c2054675925e2e1441244f985b21532217cf931f4a2c5c7c340a5814a30f214dc29b03890aa63d0878682830b4c0a0882a814b2d4c052423f98460c4a065cb8b16c9029605280eb09e2139c27c84fb17da23cc11f884505521ec42fb8bf104de032a154c7b1014a13e401d8beb09ee13c40758bed11e61e8c411823f0cea05245d087cb090600fc42284e70c5a13ec1548a6d17e225e44ae81c512fa25ec295816b082208140858b69067a169418a8691085e1bba3d8c6e901491bbe34382d68ceb2fb442288f307561ec45f086f0847f02945f688f30762194c3d1882301d600ec5f584f909f608fc10b8215043208742fb86750dda1bbc1508b450fda1fa45928b6915552d164bc88b5185908fe27b84e700762fac0758989014a2fb447987a3104613e431684fb047e2d14052423f807e0a742c7895d040a2fc4295841112320944044823e985b05ac1898b6900021bc2017c035005d2d165f688f30f46208c1d884f109ee1ba43248b4517c224725a2c93b0fda1fa43d3897b16d20c542a287ad139a098c2ce89b8954f0f1423780c908c126261518483068d228653f896914ed08fe2ca823e82ef23e431b8cb10cb502965f780eb042a0292065c21f185a155421440a589ee13ec5f7803b17d6029414a84f9174215044d48b4509e2273407585950b3205dc4b480ca82ef139c27d8989007e029c10341658c8e192a052c0a5168a2fbc07584f109ee08540bb40a5814a30f2074c2d1059e1532052c0a517de03ac01d8beb09f613dc10a8bed0f4626a4279881510462fbc14885410dda2cbc29d87a7137201cc3d68aaa814b00ec5f584e709f2228431684fb09ee085c4d484f317da1e8c4118815168a2fbc07584f10522150406280e90f4e27345f88b0f12f6) (ReplayFast.packedGroup 6 0x26241b4841106e6049428d8bf1065e1ba41bb80c514262fb2092c77906ea10a403485a517da053c4798ba8823304e401f8093029a049413b8b19164225fc28d8b4906ca0da424181190bb6178c2a381e30a7d04960a68139007e2fc4049829d024a148c1fa857b12fe0dec1b8837f1646146c17687790b1e1eac1b1842908ea07d4241847717fe0db42aa813b086e30b22bdc13917e20534049812507ea155e4ac803f0ef2163c1b283690852120c23b8373072e0dd42aac77d0f962d3a1facbf1064204e40498125183a1e5445a86eb065e0fd401f8b210a360d9437a86bd17da25ec4fc43f5807e2fc414e82150b8a09e4590851b05da1de41bb842907ea150e4bf8b1887eb0ddc0a6836906e60dd45b2841086ef0c842aa4125829a00fc14e8b211632146c4bf877912ba163c5a4836506d20494241837306ee10441ba853f0a86177c2ed821504f2234c214806900fe15a458b40938126029e5968b2081272c644bf813917de024c0538b210a3600fc7c38b491f8a2fc431583690336065c21489891c3a0e140c78e2f1c6e2c642bc90030caa3cd47a582151d560a748098f9d017e30a4392902f17da39f45c5905b113e08f40a78e410382392c0b48c27137e217218cc429113d053e1b4837306ea080410284110216053c034423d8f4623fc41140a7827200fc5f88bef0126085426280c1047a2fbc09c8093042a131406289a902b200fc5f880a70a460a2c0eb8bed040e13f428d851902ce2c8c0df84291716227a0dfc9190af5029e09c8093136e1eec70e8e2f07da3cd47558385017e1c946148b47184e39dc39483b50e662c0c7e28bef042a26a42bc9003007e0a748098f9d205e2fb473e80a71d16390410389c910de153c28d816b02d23adc73989bb164617e41f28eb317162bfc4a683d920b625b43af8f868127242c09c803f17de175c5f8868f0272024c3f587bb168e309c5f7818f200600fc2eb8fc50b8a0534755901317da06fc0b581690632416c5c58b230d7a146c5cf43199e6a3aac70e8385017e1c9461487eb0f762d1c6138f4b17e219545f68e7d17de063c2bc9003007e175c7e290131f3a40bc0ee82070a3617e457f831884e7075c0e241bf9cfa2fb45f886551e9615e479a829d1f3a38741c280bf18521c94817861913922c8c0f982031716416c42e8f86812704e401f8bef17e2024c1e583c9138608f404981390afe416c1e58bef0792270c5f885d71f8a3aac14e902f191e155c0b381bf0f7508f64bf847516460fd20dfc0510851024e5f88bef156e04e401f85c5029a085414e8273037e2c64590897f12f6146c315836506d21bd41ba8373072e109403481b7062e070404981fd17da042c2ca843d047a167c3438a868d1f25fc1b88b230d7a146c37a83628af726641b544479092239a101cfb11f6630ec21e8435040506fe5f88139007e2fbc14e8c8d1cfa2fb409c827317e219547a58e1d070a38bc71b803f1e6a2fbc2eb8fc51d560a7405f8c290e4a40bc0df8bed0f462fbc2eb8fc51d5640bc2bd905b0aae1eec1a48aad11fe1cec40d41bf991e05ac0b4844720b616242ce822d046e10b47c38e931cd21cac73a83b51d161ccc750875d1d6e14a41f2894d1eae3db45f28c35185622041ec8eb31d3a3a1c7388c271c962d1c720854b0f7606fc4b282f50d81111e5c58bd316460c1c28d836506d2111c3f645579cfa2fb45f886551e9638bc2bc90031e6a404c7ce8e1d070a02fc6148725168e0fb46138e770e523a2c1da886f0e663adc3ae83e5129a3d5c7b68be50ec630d4615888107b23acc161868f0a9e205c18ccf8712da2172139cbf117de2adc01f8215053a15a42ab8bed063209cc58c8b2112fe25ec28d82e30c560da44e18397066a01fc0418a8715a90c665f8803f17de0a746468bed17761e8c5798b0115fe306c183888b1cfa15b482d8bf10caa3d2c70e83851c5e38dc2bc90031e6a2fbc2eb8fc51d560a748098f9d017e30a4392902f191e05a44b68f8710ba309c7258e410a9606fc4b28318991f18645904c8d92fe0c6c591851b038a1de42da847508ce2f1c0534319872e0c6204dc09b0835322e75983d91e79322642c8836990f146c2fc4c8582ce13f2641c54f1ce532061fb831698ff153c3094c7d8e262c6263dc2c31d3a153c219895e98f33ec47d9887b100930d680990030af230d2039c9b900e531ce5f785d717ea2ebc2c04c71928a2c82635cf3f1ea52016529880498d33da46158f908227044c09281c898cf20543fa4c638f5e2bc2053c159014d13f6147818f13910fde5f882f5072e0e4209ccbeb02720fdc4478a830dba29c45f684fc98bf05d461ec005075d13f64be897b123a1b7447a8aa5152e20dc5558b21117e1e84462886887ef04e45f58a8307ee25a435e43f781d62fbc10a84fd031e0a3c62f8f3509fa2fbc0c7828f1d5639f45f680eb02723f145f58a831b2a0fac5a38c2720263e7470e8385017e30a4392902f17e23d2c60e8ab30caa1af44bf8c3d0afe3e1c82d90030af221747d8887b08720fdc3be839118ae272261ec13901d613f45f69013205e15e45c5905b1b2a0fac5a38c2717da38741c280bf185239dc73e8e8b10de3aac75b83e51e6a253439287290e5a0fe443e8fc517d62a0c5f88f4b156619543ae8f571eda2f943b18c3d0a9e39cc4dd8eb307b2))) (q (q (ReplayFast.packedGroup 6 0x20165dc894316211fb618d82e28f971a9c27647bb945228ac57647b9927a24b42f347a997da2ee435588ff0f46243a3cacbe5101a2a52016cc31005a19123c8c30700d11dde5a38c268e4b1b3c0bb453f8bae14fa223c44708491c8618287ec8e13190c3a443638a9e0d8c7214705892e026a363c97d12f62a1a34dc03f090614640c8468f81a21ee2343c2b1050d18d65a583148c3b2fb447987a310d50d8e70e83628bc72e642ed45df800a1d822edc1cb17b115ee5f789a908ce03141f04557938615022a3cd9517d638746d583db0fe10a6e47a863483eb07d414d453f891a0c745534273831e00fc14a827313510aa642382a882cb3cd45f88f4b0caa059229cc5a508f1148e3dd83eb0fd63652275cbef0b6a13121a2cf530689135e47a86eb019217da264c6eb04f217da21ecfb11f6610d621a843d17fd12ee5fa85ad187d11b63dd83eb00a23652227c1ef1c5d0d8e2a787f10d8e390202ac0551215097675b83e484372fd422c80d701b21e0c1eb41b784061ea461d418b8f0610aa02ac05503161c82049c43f100901560498055027714d45f840858b8611b414f40558436024c4ac818b163225fc5f8825d17da01544be897b027501560428bf1060a25fc2d6819b032e10a43c88054810b2fc418285ad010a12c402acbed12fa25ec4bf88f3123a1b245f8828f042a066c4e18429066a06dc54383150f3a17cc3298bf1083601a41c8838100aa10441c3824284bb0dd4559862d17d5086e0c58bed12b2024c58c825d06c60f142d68bf1060a1484299848d1172106c1c084c317da23cc58c897f09922fac58e83c5051e175c1eb859116422e1442d8b7f0b2a2cac593886d089e001c25d8a8d0bfe1b2c524832b04360744530869286c72fb44be897b123a1b244bd897d123a23cc5f8830512fe16b4147836317d61b7455984d709d624744ab816b19122dac18a44eb88520cec6448aaa89af2fc420d806907022d2c18a879d1036208c3298b370ae109760c58bed0126256458c84d717e2097426144c9807e2d22261c97b098509762d684c9078a123420d838100d222e44bf862b11e6175c12e8aa70f062fac04d8a5b14d229844bd897d1166247440285bb09d6167a26bcbed12fa25ec4bf88f3123a135c3ce868b1036208c0b586530d922fc431584b3099216b4147836312ae2cdc5f58429156601a464044d797e225ec3788aab142a0d8c6448bea898729a450a434986920fb2180c5ad062610a4180444780d2012602489bc8317062c21bc3b917d90ffe7258c26832306441b2418b81262fc429a818b17de16b410a84370336065c2148371066a030403f8bed11fe256458c803f12fe2aac3168b210f3a0dd42088823036e0ffa21bcbef042a2fc40c5809317ba25641b143ff840215821b1c215007e0a3c3bc895d086e10a41b880c100fe1044316897f07fe0d8a21bc0c506ed10be43983ae87ff1bd435e43f5903a094a1dccad717e90dc623a837086ff16542c8409b8796026a1b6c099087e1072134ca951f72265450087768317062c075425d81b20dda11bc5491c85062e04984d309ae130c5f8853517d62acc299830517de0a3c11b819b032e2c64590842912fe146c21281b700d22fb43d1892511fe194c4118391082208040e0818b06ae04fc12383f507fd08de5f782150126135c2658bf1051e094c11b83c50bae0c7444a83b8846f2fac11b8a830d7a2e8211bcbed17d62a0c35e895920b6024c5f88535156e3f145f7821509ae132c12984d317d62acc182828f1d5640bc4bf897b06fe2fc44ac897f0c56024c29a87a320b63f145f7821509ae132c12984d3051e3aac81784f304ba0ddc4ab803701a209a40e2858d046e0db21bfc46700be0dc401b80d1038a0db41bf8e6887eb17141a343b994e615021bfca8706f71a1c2234237846e39a212ec97b12fe2adc5f58a8317e22acc182828f08520dc403483350bf62c843298823155a1b445528b2b164e0fdc12e83170a921c221b8c42912720c4a1b6cbf10caa3cd470e8385017e1c946148d9507d62d1c6138e770e520ed43998f4b0eba39f4745886f1d6e0f944a68f571eda2f943b190031c5e2fac7ce8dab07b6297c16186131d660f644408c2b1f2e3ea43b587050eda2a544ca8777140210bc32586470c2e315430e8e43086621542a443459ed230aa0efc03f040d024e04980ea83230dc41b1414f8d3619ea09cc3b90f5d024e049812592d22c6208cc06700ee107a049c543024a046409c803f17e2024c14e8b191642146c4c4836906ea053c29c81df188206340c881c1085205a40db84110b4a09244108918829f2fc401f851b06d20dd414e814f033625f44bd813b17d9053e1a28bf1007e146c1b4837506e6053a1a2c1c102d2059c2088429067a06dc5f688f30f4620545dd87f4829f25f44bd8bed11e61e8c40a891d104621ac1008bbb082201a41e583c90852270c19d86f1142904ee48e86c8824b046409c803f17e2024c09285390a4604ec4bf837106422c8c28d87790b1e26241b1842908ea07d423b821d17da2ffc4b8889e827704e40498119024a2fc429c8557012604e45f88119024a307429c803f065e1e5446988b50dd62c8428d858f13120d940fa86f5021629b4538834512f62a9454b894517da23c44fb41258a8600fc5f8829d16422c6428d895d0b1e) (ReplayFast.packedGroup 6 0x1e04745872912ae0fc4263837104ba1d744a68f571eda1d8c3828dab11fe06e44a083ed0aea10bc32e8f3d068a3e1c11ed003137e3ea43b4876d0479087e2d6858518b2088410f847487e321bc1f8887307fd2f9601d80a697bf2a74325c9db17e9191e50086471f72192c380442f9cd239f45f689bd0fca10ba1f8cea1187a0fc241ec03f032e1de21a2cbf11e9619541a242978d1a0a5a311c445107a188a54ecbdf17d924064798bc68cf32a745db89010cf12f7e10d8ae697bb2bcc44587e106552f2640e8b14954f2fbc147881d15b10fc6750886f08662a9a1efc3f107bd2f1e46483fa8fc72fb447988450fc52e8e25b84b517452ea6279862097472fbc5398bd4974306ec492455f830e157a202cfb9080928a605d8a28973f02f450b4b8b94ea3d5a01cc0390b1d22267dd84048fc72fb43cb88890fc52e262d7823e8437029410d4b6591e619241d84b6380a202dc1894b4b954a2d0a098c59902612d266488510968f06641294b3d800e3002591cbed13762cf41838641162f0e042114b0397de06745ea8c3305052c062ce8b851399204e183881295af0f8414a828682930c9c0a4460591f22fb430287a3102a2ebc34f87f495ab0f5c4dd8ac397da2c42200c59d170a161a1f4c3e908012a9e4af83fe8d0f0854147876f0d0d1e5673e9003137a39c44378e870e6610bc3ae83e50a5225343b28f570eda3db43ca87b095272cdc20848358d0a164a419cadd153e2f6c2af87dd0f5d1f8e2888c910fc51d866e087611b7d1c264198835180107460e88708951f194c2f94a8989a6132c2c24a6998ea161a515c31d142d28a614a818f0d0d262e0dc83ec87a33db44df43cf97de0f3c1e88a730aad10be1618c7b1d3a153c002842e914316642418a888437242c5f888a1043611bc01f898a84372fc402a821b114200fc42186f5131706444ac41318b2a04c2450c90b1142086c02a8b8513162fb210dc21b17e1228645084cb01152286450808b024a12ea3c9c8570f021e4c3454a25908a2f22227cbef1c5e113c4e8c18f05051e1e0c7878686d70e5c1b5412589ee0492057c9d1015d284e7d58fbc849339041028e42824b092409242699cd239f41344843953e1ba4538424997da2c6412485d70985092658c897f10862fac01f8a1300aa092250ac1bb1239092654f86e914e21bd41b28958848f0924123891890872fb450a85d7143d1b5636a8842943f130c58c4a15920a0152509ca1317e108de11b8e409427086c48545e19386119a2b3ce410d22390a11ecf9104790186570806086d30ddc3c18beb172e17b462b862c852f0cac22286ac8437086c01f8849032201540458535163225fc590836916562c9c1cf8bed0f462ee449288ff0d56241c32188230d720a5c2b385e10472156a271c18102f2138a49ac17d030624d24cdc8cf133527e65f7821517b91cb60c1885f171106be008800f035d0fe639683f8876b0ed41fc47338e5a1cca263c3b50e650fc626383f087d3131c1f4476397ca1d8a4e8cbe51f2d26fe5f28f9487a70f4c61440bf817e30a21f2ceb907c926f67268c2693772eec5f6410997e60cf40848824917b2a7c45e499995862fd2461caab11850b7e15082de8e4b1c945f7498392022d0a14dc29b17dd227e44f8bf49273287c5f5417782ee2fba33ac67517e5200628d880086f7004449c40b993ba0dea042c519010900be05c802e920f241c6034601842e2f7a05bc0b7178d14ee42b87a10a750f3618383cc8437015404584cb0c02260c26988a116322e845f78215051e161410d83d1079e155a300cbf5175a1802347c19b0d1d260e02a8beb17de175c482437783360dda4a7c8f30761185e5f688590d5223cc25e45fb8c861d0a04ac7a1012917b610e80830475177e6e08dbf0bbe2042152cbb90549033e3298c1d0bf502565f686ab1305022e045805517ea268a040c0cf012a0202170ca8f13d909a64a78616847b3ef47d282688117022c01f823d03ba078c2c7895881172c645f585ed0dba0b8404548fb908a22fa478c355185d0b8602a823d17d6078c2f6897b1642298459588f117da28543c382e091e32ecc47d408b80aa08f45f581dd03c617b45908a830dba2124538858f00862fb45f586dd12fa25ec5dc891d01151ee674e80a88bc311143d787b90655157e0c48c4c87b317841ec408b97d62a0c4be897b011623c42af83150f3e243e55f868a91e32a7454988b591aa231427a408b97b62bd43cf808a8c3b2fb4479881518fa187233fcb2d125e2b2a2f6c23d116a23c42f68bed17de03245fa818f18e6316c33f45ed80aa23c45f58bed153e2a0c36885ed14ed23c645a8bef047a063c2eb8b0317d622d45f785d7047a063c02a8bed051e102c141821509e615043698a9f0d562ee4451874511661ebc5ed8af50f3622e649e85c68daf1b5c36d8314916b2fbc11e818f03ba228414a803f038a2562450c055110324145f5428397de0a3c10a828290db2a7c45042a5854a289242ec6a10d591ec680990030af21dc23ccc54f0c21156e542859e85c32ee43d188ff0d56222c170874488a32a7c174c8b714e10b863a885c70ea61e642ad8bda858f2a0c3688c48847b01545f68bb90d5623fc3d18b11180e1ae45ed8a2905d22c8411e82e1058e114455d87b09093146c5b1482192f62742406cba31289)) (q (ReplayFast.packedGroup 6 0x39c460e86551eae3a1c3aa8f6d0ec602bc0c781df0c5a0dd41cc8373072e1552057d003015e0d1479e865d05863a742a38175092e0fda036cbef014a0854147802d10fa3874291860f07fe2fb473e8385017e39dc745886f00161ca4755825d07f2404c0c7844f05062b6414583ed02b2075c801854f043615e416189df13b6273c32e905b1f3a29d444f813d0076139c0368bea827b40bc0538b211e6a146c79e806d0b1e244c7ac808f0e96186c3b1813d0dee3f145f2413d9ebe0ea41ab834682170aa460140cf9eda1d8a052cbf513b6022a047cd9517d636ac2ee83db181a1944134408b814a022a036c27317dd00b65f68a9d00da033c27b802d11e60ec40858b18805b033c54e806d005a38bc4e789df13b6023a085c2cd1429023e5f78bf50bae3f1482d8f9d1d5613dc8178229042e404c70e83851c6e39f45f680bf0016029c2bc837b16323cd44248e6912fe2aac1478e7517e23d2c19d8e8b0e5219541f884c70eba09744a68f571eda1d8c80180af068a3cf432e842f07da06e41f581351b56365c6ca8377092e00fc05b862d03220c4c1b980f705c615a42ae8069011e1042067ca9d00da08a40168bed019e042c42b8c0282272fb447983b10452187458c887710e20b340dd8bbc82172fb454e802d00da033c1148c03153a00b4036821717da033c4ef89db139e3e744238bf11e9638741c28e2f1c6e39f405f8e691cea3a2c1f8800b0e523aac12e83f906762fbc5fa8b210a36227c82d902f2026029c2bc8be51e6a3f1432a894d0eba3d5c7b6876320061bdc7a98f3d0cba10bc1f681b907d604d46ca866f0d3600fc6d5810a819f1e8c01d84f109f62fac067885b13be0f5c5dd870f1871033e10b87a317de1bcc4d480c1018a13cc4ed881b17ea19241a68bf1067608fa04dc5d50c9501b670e8385017e002c5f6809b11e61d7c54e89dd13b200b44ed8bf51632298c2fb87951cd239d43948e7d1d161e8c40a886b176a208c59082e7174a16ec15b82eb18020d0410a8ab7100209b40b5866b14ca3f144248bf10cbe25fc3158aab1e6a19547a5902f13be273c55f8ac5158e2bc418380cf029a171413b8b370392044c1028bff0b2a0904036813d027e30b2067cbed0f4623cc40a886b17762ed44118f9d1c3a0e147178e37019e0fb40dc83eb1b56365c6ca89870e2215ac5f34795953a27743af8bed06f51d7e54e809b17da00ec27d84e717d600fc5b283a31001033e5f687a311e6208c40a905b101e09b42ba8f870f2a136c734409b97da23fc5f7828f17be1d7c01685d510922fb454e85d7156e20040b5895713b2277432f8b1912fe2fc431586551e963cd44ed905b139e3e747e2902f13be3aac8098e1d070a38bc71b8e7d017e002c26480cf1776201c2ea8b1917e205ac555833b12fe2c841478c5317da1e8c24b83f706f62afc5788307146e026c2888313049e0b8c2ae8240900f36ac0dc83ed137a39dc745872907e2131c12e875d129a3d5c7b68763200615e41bd80af085e322c1a2475f97da23fc403802d17be2c8428d8bef042a2a744e789df13b6227c817905b1f3a27744ec8bed0f46404c70e83851c5e38dc73e80bf00160ec440a882309920b9c4dd8bb50b163e1c80180a70af22f945958f351f8a2fc432a891b151e3cd42cc8bef042a0a3c7ce8eab1c3a0e1471b8e7d17da02fc0058ad9032e1d7c5f68649150d1d7e7348e751d161ca41f884c704ba25343af865d085e0fb41f5813512563652547cdab0c9206e47a58a8707da39a473a8e8b0e521e52495c66f007e042e05b8159055a11d4085491b8aea2f04322480797da23fc2898bef153a2fb41d8803b17d62f2c0b5864910032dac1a644c997da1e8c25fc815012f190404b86ba87fb0cc4171427186760d3210fcbed175e1e8c25f892b102a025e1188bdc805b2fb4016809710ae216460183fc812f2f7c10f8a9d17da00b44798bf10a4a1e043ce882316d605ac29287811092197c58c8b210676132462e89df139e3334531866b0bee16b413b827106ee18640e4880106e2246c2a486c5012d1e064ee8c0286f71b1c58c436990aa08f62198236843f2f7c54e89df13b616b426583d6837f15d4403402d89962f7c54e8bef043e175c0df82291f8a17145f885250a66148462e8b73042e3aac71789df139e16b423c8f9d205e2fc432a8f4b20b638741c28e371cfa2fb405f800b16321b1c4b48aab14ba39a479a8b210676165473a8b2716563e1c745872907e2131c12e875d129a14a47ab8f6d06d236ac0dc83ed085e197479e8345047a260c01643698b5a1a3c3828370843f06fc10b8a9d17be2dcc4ef8a88837f2fbc54e8bed0f022fac14a8bdf13be301c4e789dd13b62fc42928c5d0a4214cc34d821f18a606fc25984b10aba2c6442485b512fe1b1c1b441bf97da2fbc2d681bf0b11087e3c08bed17be2a745f88beb17de2a3c265821e837f16b45f5803f052a2c644bf8aab06f62c8419d8b6b0b6a165428d816b11a206fc31681c103fa1042547c32f0642234c547834c980f2fc429280a68f031e0454e803b17c9087e4ef89db043d2f965328b188f032f7c54e89cf0b5a276c82d8bef17ca27747ce8fc5007640bc79a8eab1c3a0e147178e371cfa2fb405f800b16321b1c5558a6314ba2fc47a58e6916420cec5b58c5d0caa0a3c73a851b02d6) (ReplayFast.packedGroup 6 0x2aac19d8a7307850d4e25c88ca82772fc40c7863907320d441a9813a88b7116c3528bec88b7117c53286ed17d6116c5f6866d042e138c621445b97d60354376845f14b62984532866d01ae11645f884c30786270c22d874f0e9a1ebc5398af30f4a30da22dc21708b61d1415088a5131d0f0e26f83c28a1b085c2ce8b6d0b0d137e3e78bf30b26085420044d797ea12e44aa44c3842e26ec5b8858480db1bb44be897b17da135c0648beb14ca296c261806d0dda27d43a7874d17da116422f8bf3165e137c1dcc401042a0ee2036c97b12fa143403680d701b214345328c45122a16bc33b8b3080db2fbc260806c94232fc439083050725268e5c68b93180114365fa850d01b2035c2d789148a1b2fd44d18914898714342618bec93472fbc25b84b50fa22fac467849c80db2fbc37689a300da2faa4f6c4110c712486459832a89af2fbc490891d119e135c5f5463997e20e4460e83928c3b29cc079450d97e6143406480d517d6117c376868d14ca27b45308b2f1642113c5f584df0c3a250431c856b1751282e59784de93db085c10a86708a1b117c22c859d0a1a299455a8587110d14364be86ed08be299453080c901aa245406c80d70b5e2ad45f98bf517d61a345c2897b161e143426f8ba91281268e064863685e30b94178480d896a2fd426087548dcb203457a42afa006401c15745eb833e06245c844658c921b942f542d390a22e1c23242afa02615e45754137855e04dc16941a38346119a438cbf10a6a015c4388b78931b144c0ef493393ce24ca0f8c3130346014c0f849898f0a11022d3cbf10932169c60e8390930f0ffc33287768b0712d425b858309d525c64dd8bb10b09256e43088e6814b2fd442580a492a7218c22042f385ca0bca4a8cfbb140124ae2ea8bef0d9224c248dc0b70c6100e601c83168c6319a431849138f3e203a47dc1dd03b60e2243bc167048e0902438cc61071516265fa85ad0f061622171c47505c5180e25a860290d72a0c542808690cf2aac5fd456397de0a542b14847862611d4403c1a3152120067388bed1d1a21ba099c969026517865f782950bc1021e5f58295010d1f9e3d18bec8fc3194c1de47c5891a1ece182806881ff2fac01f80ff0f891e561f5871f1c6e0ffc161478b91622cca21aca49086a294459e469d8d3a19b23c0cbf1071631941c8475f97ea216c4a9475597ea2eb45e6473f950227b20b7c41102dd153e1f5871f1c6e0ffc1f6854f058639a41ecce7d07b11c3e28988e28def1efc0504125863e049235bc4970779041604181048d5f23e43e946ad82ca1bea34dc9cf188d01b6467806c8c570c1c1c445e791ea23ea2e0c6e912a1113e4968c0a87fb171c4fa4125824a03aa1e1c3c307f90ea61cb85e686332cbc30e412597da049418c8beb0dba14ec47a8beb119e24e459788bf07522164227431997da0c62254c9db12e10d162948764863304945f586dd119e24e4541853b11ea12343d987af0a5e22fc42c8b2f07522aac25442cd96760b82092cbed11ea1ba409285d50b81049637482cd0a5e0d1414684b5096e14ec3d38a5d12e218ac09282ab05660c6402985af066a2aaa315c6e90c5519ae44d86ac868b1ba4335834b0a760d1408c862b8c562aaa335c48f068b1ba41a2853b13ba0dca1a2c3450dd223d429f85c18c5617dc42b8372868b0d2c538897b12fa0d122aac48d078a1552145c5c10515199e3c28aca87cf11bc2258b9e848f0e5c1ce824685730ae41f3462b91ea18aa326c98d048518c65a88312854f0a9c5a487e0859b0854166462b90b217da30ec78b15fe17e230dc2ab0fcd0d1647a853b062a247435288e7141a0d121d4c7b30752137a123c24d048d179e17a8392873f0e7c34944a98bf21e143c58beb119e24e45af84df065632f435b8bed19120c5431985fd09522c243268a0b073e0c1c2f345dd84b61d222d8c95b05ee0c5a26fc7af15a226e426f456b97d6233c433438d919e2ca2026c04d071915a65fa89d3134515563e8846f08c1094654f86e90ccd0936128824d062d14e62d7850889cf0864234421d843a01f2227c8cf111e0fec42b8aaa885f1aac222893d177228e2207caab14ed0ea65f58a83069a280c31984a886ef18c418a437584ce0a9c35c437395561e9a18cc28b063e26940d7831912310d5e2d58bfe868f103c2068388868b1eb437088b314221ebc4b9413995f22bec09c42eb8b5616c2173c65300ae1cfa166c2170f1a17da146c5130c3d0a2e287898884e7183c33283fe827b23d41ee41258352049208cc5d5017604f205ac119011204b404c806f016909b654b8624847f01341ce89a483771234230413d83520ac4560406d8dba1aba016cbed005a01b454e81bb14c62fc4297878110ae2da4424816b027908a674e83e4844722645ce824e83931e845b48abf15ed06ee0168bf10a5e2c620c8c223045a11e20acc5950a71053657a8ca315e102565f68bb9012904fe57f828d0bf104f60f181dd11e619ac0e4413b969e163a092c5b51581042e3d08af2815f2fd442d80a5975e1192036c02d027600b443e8e1d014a148c30783ff17da39f41c280bf1cee3a2c437800b0e523aac12e83f920262fbc0c7806d029a17542eb81250b8a40bc7e289df13b6273c4ee884920b63e743d58b190cbe15e4085897f1e6a39a45f88f4b129a))))) (q (q (q (ReplayFast.packedGroup 6 0x167415f809111322834593864c808f011c25340dd923a16ea026cbf1082214d402688948047008c113409588220bdc1be402384a20254235401f8046007c0b4877d09f9025612f8275109a0254372878d01ae03643c180d50b5e15f4128826f0dd62fcc2af87410f9203743d782970f6a2a345f688f51146224c55482e081bb1e34011801b067e17e40b582410bf21e1419f859d13722b4c5f6856b124e0f0c06e42418482093c3838bed06562ee42f547c98046007c0b4877d13911e3628d8b2f05d91d0646782ed12b1157e2af878c8dcb1b940108bf1012a123417a8a408e0f1a3442e46e597e6035406b80d90f06094404a86eb0dca0c5c5f68741177217ac001832b0f361c1a3a0c6ab11ea213c5dc88a30d1a217444d84991552224c4a282e114820c1c57a42e1916a0b8427a429795fa2bfc3d785c70d420a5a372c6e517722fb2383c8f90abe269a372c7e717da035c06c878314ce0cf448886eb01aa094447a855f06551a9e28d8b2f0f5515f612880c908d724145f9425184ea1bac12f8beb018a0324060846b0b5e094403d8c8e84a309444e78bf284a32fac06280c1062602c401480c90dd611ac2d7825110861bd459084a78a361f22235ca9f17ea279c38c896a88872cac46a8a8b17061a0a055cb27164102561138617015612ac58c8aab17da215c04a422797ea24cc5f640ab8c2e02ac37584a711f202ac3758227019a034405586eb0886047408d80cd04ea097c0bd818306761e7c235876f0052208c5ed8bf10c8602cc40687af07120e44590833d109210445978b36894f2fac06280c1088602ec54f88f901822d4c13a825f02f6060c19d879f0e8216d4014882317b62fc4058880d0f5e2c8419e851b165e2a4c316444395562b9458c85af17e9089e419879f0e0d02ae06a86eb01922fac47c855f01ae036456e88fd0156035437580c917d623e43cf8832815721440bc86a7044e229425385af0156213c3724227830205e447e88f901922fac06b80d915ba1bac45f8a33044e2fd42d78b19164225fc28d8b2f1656110c3a8857c90a3035c06c88510b5e300a428c60517e9213e3a98a990e891b9646288b50dc902ae49e832b0b8e1a24055484d945a21344278851180515f63a985c70afa24f4372c6e5164122a65378cd114d921463758a2d11522134427885117ea12dc25a8a730ede16d45f58707953e1b7c55586490e0e29ba516ca2d17d6032406280c1149a1bac13a8103007e2a7c12f8a510a36186403d80290b6a02c45f98365139e265a528ca2d17d603140608a4d1641040e4b48102949b16bc3aa4a2f91f2157a516cbc70c511a265178a2d0e89110e06482750dd6097c2218689038602c457448fd976623f46104a4197e20c744f6402981a600a4189468988861a2235ac8f317d61f4c42b88f317d62a0c46787d30d6a21643198aab133921763a68a4110b916364dd8bb10b19179e5f588c90bcd292e37589cf1495169e17d85a694972fac5418a9f120a01b453b4a37909e2aaa268c8f909a2208a409cbed06b6204c5e9437992fa0de2512c4ab15612856183830517a527de28981f30b1d27d6412854d14960caa4f9c8f313ed1aee5f785d51605147e2d6851e8c8305ac407432d83420cb444642318d7608c432049ef8a22130c35c498f8f9e0522416c643105a207a4adc4f305622052351c6a3148228e2291c0bf07a61c7c2918e2e806b031401a8778922f2fbc422829a92271aac54f88f50dd21d120b8c17102da195c1754901831e077a470cbed097a1a8c5dc87a3177e205419587af127a2bda30fc6690c3d232e289803f01e922861e28b60913b2fc424b830516f103f634b87fb012203f244ac917062d21b65f789c3098911ee5f78291103a11ea401cbb11005201e5fa8a690b15200e4e98a568fef26ec59c45e9851e2ae225dcbf50956174c25d44438086110a1abc5a506ad129e5fa84a70bd11f665f58a830d0a0ff2119c26104661ae234ac6950f9e0d923b0c19f032a1d823d0c85517d90a5e0cf8185032a0a5a1e9c3d31c8202fc1c28e1d1896390a06dcbeb0da6036a3cac17b12250f9e18e83e68aab0c742aa4687831e1a1a163c9cf058d1a263448bea8b6716cc3ca47798022201a03cc8c900f10f3e63783ce8dab273c43642a7833a2c82133c267054d0ea61d48bf08d6f1adc5f846af8d9e1aba0acc15917e90a3618f828c847f08fc5f842a38546228234ec8fd169519f66218bf48c7331dc5d1462b908a240230ec8f51449180e2898958828f051c5f9458792fe18aa271c3cb0442030403f44df93e6256a252cbed16921aea22fc3c90c05116624c862a886f0cdc40142cd91c20b32111c89d04450ce619c8b508787275436a427384e61dda00ec01d0032257a1dcc023003e257a1a9c03f0ef100c61c9803107110b8e3d7832b171d01b65f9806d14ca10da036cbed00da1bb452140ab8cfa1a72036c06d17d61164532845f08aa25fc06b897d12f62fc41e18bed01561a145f940ab95560b8c06a845908be1154376861d042a310c5f8897f112a1f3c5328bf317da0ee460a8aab015625ec4be8a61097201843fb89ef084a1e741c08a4d17da23fc5b584ed0fb21292171c33b14e61e845f9868d010a0ee417180ab06a608542c28159137616ac09d845b91fe319a1e1cbf108b2296c532845f08b6) (q (ReplayFast.packedGroup 6 0x2fb42c288f90f46228c4dd8941134d05be0e1817d04f209bc3758bf306962fc414682c504f22fcc5a986eb06962fc4146826f02fa27342ce8b0f137225f44bf8bf5015e09d412f80c501820a5c19e816f04e21e14555834d11561eb2138c34b17e225f458785f915962b7c56d8af915f61f3c26a8907171209c431242c597d62a0c0de8a710f3e27942c28bed137623cc38984be82df25e44c6851302d602340b78aca852f23e4131898d0a261a4459f85090a6e0caa0e1c26f04f205f4375802b09ca2faa0becc45052e05f45f8831d091a03540648beb038602bc18386eb058a14bc30242c591f225041c486530b36269c3f34297838605f4577825b17e1070e58c82c5038605f458c8023188a258c5f8848d11420a5c2b98812858b01b40be41c382fa2fc40648beb01aa035c06c86eb05aa070c3c1893116322c845328671058a2fb216ac17d04b50b165628b6a838724c449d88f916322aac22a8bec82fb02bc0e1886302fa070c432885b004617ac5f5802b017623e405786eb09822adc23286490b360f1c35982c505aa2dbc5fb83cc85ab29ac1e682cf05aa2c3c4438ad283872fc40e189890a8a0dca0e1c5eb17d62d4c25386eb0616180c01f83650f9e02bc13a825f038605ac5f98b8506fa2b6c56645eb8dd607260e48bf28b9723a445f417d82fa0b2459a41f783ee00f42f2458d8b3a2b4c5f9851f961e0d2a274c87b087231e43be803d139207140b58c8689cb2fd433e85ad17e6161454189e514e1136e5678a070719115626f86a509d10c2e5f986f513b629c20dfd05b0caa3f1480182c31f0e0f94294894d1eae3db44df8fa90ed61db43d881bf17e50c264ee8c888393276c50741bd86962a0c4be834d14e103ce4f080f3085102be0578bf517da06f40e4830901a203343c18b1086131bac26d845511da0c2409c8bed06161d1434f82e089b706f43f38af688ab11540de86eb120e136c5f587cd14de2fb40578bf508aa136c5f584cf037a072413c826f0dd62c443d1851f096612c43b7858c89b706f40158ac2899f27942724455837a02bc5fa81c901b2035c3c18ac2873f228c0f3c7af029906f60578bf5004606f41e289bb01b2072406b85af08aa2fb45d28bb503ce0e04352841b016629cc19d8c0283cf03245f580d501b202bc5fa81c901ae16bc59987510ea631c20dec1bd17d9069e58c81a709b628da0dec5eb015e2fd40e486eb174a2ed41cf84ab096e12d43b789e111ea2fac451897b12fa053448e88bf15fe2be457e88b50f5e235445885cb14fa079c0de85b914e21a4c4fd8bf2873f328c2f58beb015e0724326897b12fa24742fd897b12fa24745f8897f176a2e9447a86eb13762fd426584cf096612c43b78bf3155a2a0c4f28b21117e2cac59388c50f1622c44a288cd0e8e29241cf838e8bf717ec5f9464d8dd627822fdcbeb155a0d343458b21157e05322f5c0af17ea072437580c50176030401585af17da328c0a689e10b1b25ec4be891d0b1a2aac590890e8b1b2bf457f88f50d4a22cc195853111ce27745f942a981720aa455544e5955a2fca09cc30b0eae04e214bca6512f625f414b437d970a276c38c8b7e86bb12545ff40af8fce072427280d1019a0df41ae878315462fb45908abb015d1396375835d00562fac1be844309ca23e4170857d91462fb21becaf71889094619e859b0822305a0e4c1c904a20d765e98bec84a30724128827904ea09bc3758bf506ba0f141e48bf313ca29c45418beb0b6a15ac1be8bec8ad7180c1a941c984f209bc375802b17d615f45f8802b17d609e413a86eb09ca07245c08b8304b62ac458c80ab16422adc4bd8ac51466254c46284810ad630020e4cbf104f209d45588b210b1a218c0e48bec8b1b2adc24080408afb19f41ae89e517e6283a2b5ca7d14e1157e4be8a32894f25fc18f8b18894b147c5fa406d819201b222ec2b710450d765fa835c86fb23cc3d1882309aa2bb441789bb175e2e945da858517ea2fcc1e289df0c490b863d781390bf50946128816283932ebc0e4425184f22fcc17086eb069609d4137825f04a22fd44f2835d8b0a307a128ca7115062fac06280bb17da1e8c5f689cd0b3a0df442c87ad15062fac5408bed06ba23d435288e7176a1d14506813904a10df65fa8aab067610a42c287f685c32fc413c828d019201b458c42bf93ba20da14bc4c10ced008e0118bec808f00fc28d804684cf00f40fb81c484b709e413a80c900da117458c813f964a146c46f4023953e008a06fcbf105fa2de2011cbf30046037c05d8beb1506273c3758a7081bf2fcc4e780df027e1bac47a86ab153e22cc2228bb9147224f4127888484a32b4c566816b0c31008e09f802304f209bc06480d504b62fac1288bf3160228f212dc0d504de09e40118bf313ae25c447a80c917d604fc375825b17e609e4011826f13a619f212dc5eb1622171c344424f8d5623d412742518b8e244a127c913153e096c49040df97e6215c42c8aab0046037c0648a4a81bf273c37580de84832a0c1e18aab115104fe1208beb17da1aac47a8bb90dd623f45f98905027e0354427413f97da1e6c35c8891112e251409f424197da008c13c826f0dd6097c06480bb153e244c09e8bed0f262fb447a8a9f0c921f8c3cb89b30dbe0d74421818110b216345d38bb701ba099c4d784a517e6) (ReplayFast.packedGroup 6 0x3f147a583eb0eee39dc7398729135a1ccc3ae85e71cd20b0c00f817507ca30ec4a68f571eda1d8c3b2876d0ee63e1c4df8fa91f7a2a544ca9019055e28047dc8fa51f2207940548e7d0c2501065f68b2f0a76058c5fa8915096a12dc2da8beb11ea0e3442c803195562c92015c83b104500a646288d518010096014827904de008c0128027000200ac5f5830500f2126429285210a66110c48a8b190156295452e897d0f8e13042658bf301c22e1402a83c90b222dfc3e784250b320bbc02f4029804a00ac1828079093200a402080d3095a033401883891632298402d40418052010413c826f00460094013802b060a01e424c825b0636005c008801517d61bac018838900b604545f9836513b603944cf405f886a153202dc011002a016a014c041004a0c1402f802904b5017e012801700220054011802b04de09e402f811d013a027c06d409d8046009400b8011002a0c1403c849907920c04034809c80bf009c5f683b30ebd010661285ad12d500a613c826f004e00ac5f58079093209d412f86eb01da034c2568031072622f44ac80f305d9009e00b801117ea12c42154025805209d413c8041004a0c7c09f4025808200a40128023060a01e424c826f12fe0ef4329802711f2017c5f684690761017e189805f14ba1f1a020c025163200a403c826f04f229740f580408053008c18280790932132c266805f11f2044c58c897f122a0e245f68653004e0ec418988fb1909009603c849900462fd401284cb0051009603c849900460c145fa85ad00be00ac5f5826f04d609e4375867d0b0a101c4bf80250a6a08fc47d811b09ce07c2012c2750dd609e4011826f17ea2fcc2d6858513ca00ac5f5840712fe2a0c4e6859d00f2126412f84210a4a0bfc42489150856255c02a80250f9e07140b98825167e1eba210c3050712194c013842b0842094a17fc67d17ea16b42c289e5139a16745f58bf31506101c19d8aab0d0a164c3e7897d05fe1ad45f6445592fe146c2778b1a88431e94314881a83d72c045f9411b921a009c08d81eb00b7016402d80da87bb1ddc48a43cd8966139a1e3c74b1e963d5a1bec52f07110d96189842918310c2e1f583ec825704b404c812a85ff0d3410d41fb83f6209a170c30702990b5610a8bee85a3273c4e542cf9c6e0ffa164c3eb0da2365a162c97d0bf903f65f9854d150a03f2160c9df078a1af2138c19d01aa316c5f6417d97e6273c2a6411d822e0474180416f9d163a82014cbf1060a16b402f802882772cb402340d191fe0f72066c0d1019a1e0c17c40e597ea25ec4be80e480ef019c03b8420805312cc3c18029004e0e22089cbf1095e2a8c3348027077903ce56788cf12f6157a057cbf10722129a03cc11301e62fac37580af00f223e42be40af8dd609bc13c811317d605bc0be80f3015e2adc58c8bf3059201b40de8a830f3e29c44f2858517da26ec479891d0461044e079833d02de02bc13a86eb04be032405d802b16a623e45908ab7163224545f8851b0c3200fc4bf82c903be05ac4ae865904a21bd40ee8bf314e20d344ee8795022503ce0b780af04ea1bac12f80f301922d4c5908ab716322fc430c82c902d604ec03d85b50162011c37a8bf314e20d344ee8795037f215c5f6413b82de03cc12f8275164218640b3826f04f205f44e6859d02de03cc58c897f04be09d4590861916562fc405d88f9018a2fd405786eb0b6a10a417f8bed0f9e260c099c2e102e503ce5f5813300f204cc0b780d517e2125c58c897f122a1bac5f580cd01a205f45fa80af060e09e413789cd09ca2fcc0de817f06761e7c0798313113e16642c282ff17da26ec2d5813b11e6319a03cc25f0dd609bc13a8023015e0c1c0be8bf502de035455b8b1912fe0b245f8849701a203343c181bf17e226ec2b7855917da23cc3d1891d01ba18ac59184c900f201bc4f641bf922a02ac5908bed0f46260c06e88c510d20c345f98625037a279419d841b062604540588170834f10a45f9833b037905c6016838882672fac0be827904de1bac47c894104e22fac375816f02fa2fd4057813309662fb447c89410f5e0cec3d18af3174a2ed447c8b1916420b245958b270f1622c435282c10e8504ce6ca83eb0e3e02fc0058beb07b636ac1f189871cee1ca437588f9128205bc817817d17ea02bc0118f9d04f209bc135825f17da04cc5f68d9507d61c7c05f800b17d60f6c6d583e3130e39dc39486eb11f225040b7902f02fa2fd4057830700463e7413c800101da12c43d787a315e626ec5d28bb50cbe2454590861d1e6a151c5958b271cd222c43c588010e860e0435287330c92106c5f88f4b062a123432a875d0f2606fa099ca7302662c840d38ab70f5e1e8c5f88f4b1632245479a8e690caa0b242a388010e661d740b889bb0b5a2bca0b8c91d01ba2fd4267889f094e04cc79a87a311f22504183858b0b3a16645f981bd02fe1e4c3ca8641065606fc56382d1099605c45f380910dfe090c3a18247071d09c627287af04e2133c5f98585037a2fb44dd810a84e32fd41e28bed0b0a1e8c4dd8af282df05f45fa80af04f209bc375816f095612d425b876f14e616d45f588f91282133c2be8bed0f5e1e8c57989bb0b162fcc2c681bd059e1e4c19541c39c82390c41d8841180105be0be8bf504f209bc37581c302de032406a83c517d6))) (q (ReplayFast.packedGroup 6 0x233c5f7818f17e212343f78e4307fe1ffc1ed8dab03721c7c1f18d95019210dc23e8819168207b40f78331181101265f8848d0775011e5f7818f0ddd00a613983eb1b2a00a40498bf5037236ac02388c901c1011e5f8802901262fd41e2802904e606e46d5838507d636540498bf501da173402380bd043a020c0868114808f011c0198437066e11b47178e3707fe39040d881b51c82390c10583b9163a06e46d583eb1b2a02f437e82a108de2fcc08b808900921b5432c404780520c7413983eb1b2a1c6c37e87170052024c5fa80e50e2203b407985d30c6e044c19d80ad089a046c2ce8bf3069a164c38187cf008e2c8208dc27307d63654014809317ea1c5c15086fd01ca03b42e98b1d01e618dc089803f089a170c2e6887716a619ca08bc23b0262041a08ac46f05bd044e1898001015a03e648e8bec81db00a413981b91b560fac0768d9481e709cc1f58d950052024c5fa81b91b562fc41e28bf50bae03b605e831d08de285a072cbf5037236ac1f58d9501c32fbc4fc85d7032e066c1f38bf081b7207403e40cd8f9e164a05ac18f0509024e049827307d636540148be517da1bf45f88b19148614fc04c40ad92fa22ea04cc97b12fa135a049c27307d6365401483b30e221c6c5f98b850b42263c2c9402984e606e46d5802917ea0fac6ca86fd0e36024a02ac0f900aa2fca049cbed076629c4536873915c20d6a045cbf105f60262014c27307d636540dc8dab016e2fc4045838500520ffc71b8e2f17e609cc1f58d95037236ac15080ad07d6365438b86fd037236ac46780930d9a267458c833b123502b65f780bb0562068a054c2fb0a5e0266199838881270fac6ca81b91b5625fc0278313031a15aa045c08b05f62fc2045c38500520ffc71b8e2f17e609cc1f58d950dfa06e46d5809317e2125c02b8bed0116078c016852f03ba02b41c88b1914860d440ef408b97e2022a049c38500520ffc71b8e2f04e60fac6ca81b91b560a844678bef0176085414281e303c22fc424b808b871631841c4402988d609cc1f58d950dfa1c6c5f8804913ca0f241e58a71154a2a5c04c8bed037236ac54b8739154a0fac6ca87110e361c5c0458e431c82210443982b7003a2fcc3858021013e08dc0148bf30126167a014c0e70246045c2f088d50052198433540999c86390442082b717e61c6c388854b13460b5a024c1b91b56125c1f58d950e221c6c38b808b0cca0ee47208bf30132008404f86c1009203e420d802d02420e2a04fc2f517e1026615081b91b560fac6ca87110e361c5c04582491c863904105895f0a9602645f88497083e106c17d809f11922fbc05d84e31386178415a83290b8a00bc13e409f97e2027c050c217042a1b2204fcbf3125a026405a841f0b3a10fc2fa408b937616b45f6808b00422fa42a5408b8b5a2fb43d188ff137621f41dc8bf3046e08cc05b8aed0b3e0c1c16589dd1186206c5f8833b0ca6125c23a857080f338bc33282ce80bf200412e405b851e155a022c58b18ee11e2020cbaf10960eac305403b90ae1a2a012c7a712c61f4a011cbf3008a2fb40208bf31506016c49387cf04de09e401189cd0b3a009413a80790dd61e8c253805f0076028202fcb2116322adc55e8ac714ba037448e8af3118a2dac35882dd1309016e5f98079004a01041378279004627342ce8a830dd6022c03c8025008209bc13c8023139a167402d8bf5093209d412f86eb051a144c04f8b0f080e161456a8bed13760c1c3d188f30762208c6338653166e0cf402f409f939a167402d8a8318222c945ec8a5d12f625f44e488250b261a4434283150f3e18a4411408b96422c6455b8a5d12f6164c3fd868505ba2aac5f6879f01ba24745b488c5157e1ac4579405f88221e0202dca83165e2c94333837314ba20d2020c08b04de09e4011805f139a16745fa804100f22fac54b8aa501820314012827504be1bac47c8979051a15ac0b585b517122fb400087cf16ca016c565408b84de09e4011805f139a16745fa804117d601e454b8aa50182031413a86eb165e2fcc092844f11f22c941318a5d14aa20943e78b8906760dcc3d68681114a167c39f8a4f09a21e94129405f808201e4375805f0115027652f861281172fcc5c28125089e23e41318bf313b62e143d3897b14aa25f442984c10cf6262418a405f97d603240128041004609d412f82790dd62fcc5c289db063e2d9c4bc898d051a144c01f816b011a1424216808b052e1f3c19e8825150a165a020cbeb004a2c845978b1912fe09d44ac81df04be186403c8a97154a1264375804111f60bec0b385b480832c8458c897b156e23e45f6805a8047009403c86eb02c62fd4011804117d6031406085af11f22a9454b8b2116322fb44bd897d00b71e8c06e845d10d101065f686eb11e6010429d87d310b20dca020c0790046009447983b10ca61e8c4118815094e09d412f86eb0c062cdc02d84f108b22694306814c804701e402f80410046126413a825f164225642538619120201ec47d80b30b69000e7d88fb310f630ec4b7800309d1017e5f5802317da009403c86eb00b71e8c5908aa5152e2c6455b886912f6231406e402397da01045a986551e6a38741c280bf0016058c82d8bf5004a15e4809900300f212640118f9d04be1bac29784b5096e07dc18f85b50ede29cc1d48d950a8e) (q (ReplayFast.packedGroup 6 0x3d2c7a94363806a0c4a1adc97d16190d463dc887e84f713cc47c827a866f2fc41cc8489072504165f58291020909fe5f78949189e09fa199c7490fbe2c5a198cbf3069a167a109c21307fe26f45ae830a865330344af8c7e86371e64138c29904e10c066d583db08050bfe43e83fe85df21f463f408d931a02344bc42ed80ae206a16fc5ad060a1c1216eca3f0e12188a169c023050d098611c826117cd0b2e2e9834a853339f463f4137853204da0dcc1b907fe26f45ae898a859300c471b89bd00f238744c5404f8e4e013a02fc25f04d61ca40e4805e84a309445f842c380620f8a157cf6f137d0a5e7b78762850b29d41e3427994ea3d6213ac94d078d09ce74f83e484e33a7c32e426f87a639d2005c3d3001502fe05f8e7484d702fc73b425f817e002a12dc7f10c21094e3f8861284831fc4739421387d6183a108c3eb0e3d06e60dc860e80b7016c5f7420393ea2fca0fec9f317dd07de37187d883e316cc1ec40cb93b6032a076c19901d902d605a8bee83d7176413841df85a62fd201ac321006906d642f8b68822f278c08b4045808a2fd2079c6a510b21b82024cbf1063a0122027c729009d017e12e83b4809f017c1da403183721c7a012c0251d52131c018800b17da1ca473a8e69122d00c65f780bf070a1c7c70e83eb1b2e23e436788cf0cb500960128385017e077c5f68031004a0e1405f800b009e39a473a87290e66200413983eb0592365c07981eb017e39a473a81b5059224ec02041eb97ea216c49d41df9b5606e413981df1cee1ccc0f2c8011cd207265f68e7d0ca205ba0dac1191c5e38dc1f88ac883671aac5dc8884809f00c40128385017e013c1f581b4809f09cc0ef87331cfa06ca018c025070a00c2012cbf11c3a00944bf831f159d009670e80250e3e02fc005804f03922fc40278e1d0382078e0928bf2839301e473b87290e662fb44008e69108a38740e441e1817e077e0058e770e51070670e8914836739dc745886e83471b74120404f804a1c7c018c0bf03bd0096012804f1c3a00941f58d9711f21abc0188e1d037236ac08c891480632fb43d1885710b2208c3f98030809f148c0ef404190ae2164601402597ea0b241f58d971c3a07040128e1d17ea0b245f881b307d6365c0dc8dab00822e6c75584c703460f4c44e8e2e808339a4393804113362fb2020c0bb17e2013c75584c71cfa068c39583d308662b8c7178411056214d45bd82fd08f500960208e1d11f20092020ceab098e2fb473e88ff00821e8c5d78e6917d21c9c3958855075e190c44141b3809e063c71783d303be065c70e81b91b5602ec13b81b308de0f0450b41b387d6365c46788f907f606cc5f941df9d56068c26341c187d6365c32482c4836722ac1f58d9715062fb442b8aab155e219a027c04f0366013c38f80bf00160c840068eab1d5200d43478e2f1b5638dc4c38e770e521ccc40089ad17da39a473981c1108a072637488c70b75070670e83ed06c606d63158d968367131c38f80bf0345013e19083eb1b2e06e46d588e5009e3aa471784c70e4a0f4c734800b1cea1ca20d1ce7d17da002c39587290ca239a473a419b840607f40ff843c831b16941bf412d828a04b43e54139827213d20bcc7cf125e052209fcb990e4504d642288c10b9504c65f688ff0f3a11ca091c18102f205fc5f786f113e5048614785e4823b2a7c068411b862600dc423411790c220da08acbef123a0a6a089c3270ba61422086c023037503b625b825281cb2fbc36e89fc81c3169c5f840cd918a31c2064c89917d902f67d88a491f6502b67a58bf10caa1d72054c87b0872012a049c9191349014639d873d1035011e0d981c080672fcc066821a80532fb40148e1d006601e438f83eb1b2a1c6c38881b91b56233c5f781350da21ffc3fc87ef11fe011c26f80510152067404940a997de084c00a800d098a11ec091807d0766115c538873b103d01465f787ff0ff21fbc3fe80511386000405684b916d6230a028c0c9012623fc40f80510c921cec42f80a8812702f404940c991fe2fbc3008050808f00a470e803300f21c7c0dc8dab119e1ffc02340bd95c22c6a054c481123d014640f873706b5011e5fa86bb164100ce0148e1d119e236c3ff87f90ffa0a84023805101520f6c15080291c3a1ff43fc87ff11b6233c02380511b561fbc72183ff03721c7c1f18d9517de063c5f880bd07b60a840148e1d0ffa1fe43ff88db119e011c0288dab0fde390c1ff81b90e3e0f8c6ca8bef031e2fc401983db054200a470e87fd0ff21ffc46d88cf008e01446d587ef1c860ffc0dc871f07c636543888bed09be000439688c280672fb401980c909fe160c1418b1503d22d1a064c8870766252a05ecbf5042a13fc2a080c1018a16bc14640a99b5606e41ee409396362dac5554033842608442da83130cd200cc3bc405197de063c5f880570562125c054805112fe2fc418f8b1a80a301446ca83eb01262fd435d83dc81532b6424f82110ede02a4590409380a22fc424b805717de2c8427f85d10b9214bc283808b017a085c40e844117da0cbc04940bd8da22fbc05a876f02ce02f45418bf2817b02f40488247048502f62dc87310391024e240895480a32fc424b8bef0562015c0c780bb00a211ec17d837d1641011e0148e1d119e2fbc3ff809308fa011a049c0291c3a) (ReplayFast.packedGroup 6 0x387211ec3f30432072c11e822886d308a41b481ca858f23d426d417b97de0f0c163817b030604520d2c189034a10ba14dc29b17dd0d8e00b819706c50bfe10882ff00f100c6164803105fd0f068148408877f409c1ff43a7a04e117213ccf3f04f10e56817841a852f0a5c21a43798a5210d2067c0cf0ec90d0e0678766863b0a5c3b342ad855a2fba17bc937077d01ee63b807a85df24741e042b58baa0e5204ec2ef01390ab634789c3154d07fe5458b2b0d05037e4bd897d11e61b744f8403b8f3a00ea042c6db06f102061d38bea80b72fbc06a821517e20c74042840b0cde1a3c0cb82ad056a112c515880708c6165448c88a70cae2dec28b82fd05ee016c040862709c207fc1a140b5851e273c5418bf1079a094c05a842714da1dbc4bf80de826f091c1cc813712310de6317863f06f1105e4bd8bf306621b5c513841688bf12e4401433192fa2fcc5418aab0d0a0cc20eac1d517e50e56255839488772fcc5cc89d90875113616f868f06e1104e36c8634875b3904721824907590fee1618f4a82e30d3c0b840d18c92034219bc31d17de1764289833715de238a1dfc6950d2d0e9e31987d680932fc41828049015e0d3c0164221844201e21cac31f0e1d0e3605e864511de208a129c6d30dba1592047c253011d0d7e5f688f30991094e6ca8beb1b560f6c129433797de1764059424184823a1a175c2b305d505863dc87a102c1032606488748653049470e431b9146269a052ce1d048239a40524301953e1f7216eca35146229c216aca73094506d63c281b4826f2d3c09b42c192ee2fba05ac0b517dd02565f88095062d04c60988bec8537216c14d40199f4a006463442a9872a3e1a05ac28f01690a664e88bee84bf02fc12f429592862bd2140c6a109d909f613481648263217c09841c99c5e365470e830b039109ce6ca830117d507ce5218b1883e315d405e83be8037006c5f941df9cd221ec21c801b0651075e73480791ce238bc70e830b0149006e00d8ae312d90756510832a839f0b740be41c998fe235c0e4414f869a053a0e5c29904e5034e365832a811f034c717808e839336545f58c7f102e094c1c6819f0c0d023e047823d181905867348e2f0f7208f40f840d38f423032059cbef051e0e9a052ce7d1d0e2fb42938369063501e6108807880bf2fb402f8bf5170e029202fc05f17e62fb40e4405f83be2fbc0e7805f03be2fbc0c782d503b226a203dc4b5096e058202fcbf303be11345f7818f17da017c5f8803501962e6401f8295038a072c1d285190a2e01ec3e7842902c200b406980b3066e077c5f7818f05aa26a444f861a80bf017c5f98bed0551017e02f81df17de073e2ea8b1880bf2fb45f9805f039302e4363405f97da2fcc065805e82c3117c5f7405f83be11345f78161031e2fc401a827d1352017c0e7842880bf077c2268bef031e09f44d486551d56119470e87eb1b5606e402f826b0392097479a82751e962fe40678bf31732073c2c285ad20262fbc14a82810182063c4d485790a7e3f14146902f0caa400c01f84eb08ea0bec3f68f870f9e0f441d281f303aa075c001838908260fea0e7c017031e0d8c0e78c8484fb077c16a416197e22fcc53f82c103be2fbc01a8bf3089a0a540c7803f04fa2e644978b2d1596178c0b5877f06be1fb42bd85b507c2058213ec1df17de00d4226803f17e60a540c7827d0fda1f3c1af8b99165a1dfc5ec4161839e058221fcc13205e10fa22fc5b504f911365f68bf303be2fbc3c78b99165e1c8c4e087cf01722864197844d035217545f8852f063e117c1f08b150a2612dc284444d97da02e41d5844c88d72a7c5ab442f953e273c2174415882a3e72234c9031695119601887eb1b550fae34f83ea88bb40bc30a437795560dda22bd02708110dde45b8376864711bc1918460889b2aac56744439f4a0df4634422190fa08821fdc76510161db41fd443f8836409c1f4861507e90ede803843e872b0edc7dd8394888326543ba443f932a406a21ecfab1f7d10d67d4876888673ea47df425f84be1ca2005c00b0e51106e82d871c87ff416c29643f5a0b62d6a16dca6b05b629b21ecc0910cd90d8e00783f486b71b6c1ad42dd94760b7212dc8f716850866120825a81db08640764035801a00d2161c3d917e10906109824080ff01fc189422185860ffa0efc16317da17045fa843317e205dc20d81a9052a023401f898d03be12d425b85b518ee14bc18f836315220f2c110807f15ae10440ea89a488672fac47a8845178d077e0ef841b08470a345f841df883605dc2ea8bf517da24ac0ef42b989360ae2210c9b90655107624c848d0695106e5f98bed05522c6205ec5f1017a1c2441c43a59252176a00dce9501923a4a00cc01900360e920efcbf5175e077a1fdca9520b61dc21f8c3b90bbd0fb634f89ee8227064c08943eb8eb21d1217fce3705fd0f665c583d8855f3cf415743e799061e62157c279055d0d4663f8350864b0c9428443e597e20c1424b887087c73aac0118ea887bb12ac63143d98caa0f421e9c5a90b462ffa0bbcbef0dd205da176c65305d90f1e20e8c6d08450f0618a8b688777277c4ed8584875f2a7c374839391ea2d5a1c6c25318fe23ac11b438b8326144c3d541138a26044a1bfc5ad0f650df632a8bf080f3084c03c8e1c859338bc16442af855e)))) (q (q (ReplayFast.packedGroup 6 0x5fc5e1419797da2fac5d789db170a2dfc570899e8153400c8098f9d1f0e2adc081819f1e6a2fe41e8837908c5015602d8beb17e624146ca8211086a39a405f8e1d04262004755825d009e061c5f8805b015a3d2c24b8f9d17da2fcc32a8beb15063e1c4858ab71e6a2fe41e88379032e07bc0cb8f9d1b2a084421a8e69017e387410988011d560974027818717e2016c0568f870caa3d2c4858f3517f20f441bc84971f8a2fb45f98ae70af202a44058a9507de07c42d6849713b615fc1bf89931422015402541f1a0060edc5028fa518d2075c43f41ef833e2fc432a8f871b2a084421a8e69017e3874109880104ba242c79a8bf907a23f145f98bed20263e743d181f115e62bfc4b681ee83e32c8459580ab20263e743d18bb5071a07be405849a833f1e8c5f98ae7175e276c5c2857f0ada28545798b7f084a01a44b789670971065e7ce8d95042210d473480bf1c3a084c4008eab04ba013c0c38bf100b602b47c386551e96242c79a8bf907a20de455b8fc517da2fcc5738b1912f6075c0cb9013093e2ebc4ed8b8509722dfa0cbcbef0d1e0a3c10a8ad9032e10a424b82df06fe113415682e50095016e58c8bed17e6061c5f88ae717de1e1c3d1840b042a03542eb866f12b623fc1478197079e285c02489cf11c22ee45f58ae1033e016c3fa4049886a2fb45f98ae717de1e1c20580a71e6a175c10a88ff0f460bb406a866f12b60a9c6ca8e1d0426084473480bf1d56013c400825d03ae0a147c383fb092619547ce83791e9621fc6348fa5087a2cac5f688ff16322adc024897b14c2404c4c181f1080a0fbc22e84b9043d07264dd8790830f2fb40c381c917ea1d5423941c997e6061c5f88beb17da24140bd80610bae0aca0c3c91505f22fac5f686d103e607240c3901305c20c6c5f88535047e30ec6ca8211086a39a405f8dab17d60f6c110880104be387410c8bfd10fa072c1fc80ad1e960c1432a8fc51f3a2fb410a828f031e400c5f98f87068a1db40f780230f462c6455b8959008225ec15f880f02d613f42048bcf03b2076c24a85e90a7a17144158b1283df10d46d58d9517d60f6c70e8bfd1d5602947348219042202fc110880110fa072c7e285791f0e0b0c4058a95076e28147d2847d18d10726170831b17e23d2c7e28d9517d60f6c6d584351cd2387410c8211017e0884400825f0cbe07bc79a83f904ea2fe40b0cbed11fe205421a865f1e6a2c8459590031e9619545f584691b2a0f6c7348e1d04323e742bc8bf31f0e07c41e880cf10161db454a83b7140a3e94634887f02c239f40e4427d9f3a28144a8887b08721bec4af827c86372fac1708bed175e2fcc08bc117170a276c42f8b7e85c3061c80985ad078a2fc4182848d0f8a10445208bed11fe0e446074187830e0c6a0d9cbed075e2fac36888f506021ebc355884f122611a45dc8b21008206cc1ea80ab1656154c45c404d809a0b84520431b97e62fb418d8ae68567085424683c505650c6e18d8bf317e22fac4828bed078a12344e7817b156a175c159ca9f17d61b445f68bb9023a0acc329830515120e2218dcbeb17da2fcc030cb8500c107be21a8d95042239a405f8dab17d60f6c110880103de2fb2159cbed17d61e8c47f89410635061e48a8beb08f63e1c5f98bf10caa365421a8e691b560f6c70e82191e96061c15980cd030d0ace7e281031e6a365410884351cd202fc6d58beb07b60884400825f0e661d743688bed08d23e7458c8b21156e02ac4bd8b2b01ba23148018645068a1db422e8a9510160f445fc81ef87e61e8411441c1842a2df2066cbed11ea2fac5f98a830da211a458c8b21156e1e8c4bd8a6114ca010406e894111463224407840f158a2b1c3c98c150656080c52280cc81272fbc10a818f05320b0415981ef03da024a0c3cf9d1b2a084421a8e69017e36ac5f583db04422004755825d04be0ed45f88f8708f602b47a58e1d17fa029416183790caa12b47ce8d95042210d473480bf1b562fac1ed822110023aac12e825f076a2fc47c3847b015a3d2c70e8bfd014a0b0c1bc8655038231a47d2843d1d56040c0c38480895b3f14081849f9e963e7479a887f18d23e9421e849b952a12061f7845c830f3e1c5f98f9d17d60f6c6d584351b2a1014444887b0872061c37d895f1c5e09f20c3c48d17da3ec47d9887b12da294c0268a41030e0c1c0f341c19d5610d46d58d9517d60f6c0e080a508fb21fc0818f3488f72fb45f9847993b62e145d78b7f08e72b8458c41c19b2a2fac5fe81c086a3202c2198fb11f6621ec7d28a53046e0d44634446d86760cc20efcf9d140a25440ef86ac883739f43f243fd940a0eda040cbeb11b6106c3c78b2f08d21b445418b99017202045af87bd12450ede22083b707f911963a7863d0e8d0ffe80983fe88971dcc54a844a88c71db44058a9508bb400c2bc84410897304c1fec395074e0eae1fa83de85031d34140431d97d61b441fe4297863a193c14b408187562fac54186d70102286221fcbf505be1e0c27241fb83f6206a21acbf317da0dee05c837a841b083441343ffa00615e41ff442f89e62502213ca3f147631c220dcb9503fd045e36881171609102647d84fc80c31b4454180610d350f0681283c0833f2fcc0cac195033e2a0c0ea43ff8ee610fa1f9cbeb07b636ac6ca825d1d5618ac734823d058e) (q (ReplayFast.packedGroup 6 0x2a0c3688b5f11fe1e8c02a8beb17da00cc54186d116be23fc3d18b011036190c505405580920c7c40d8a7109e220b40b8404b97da00cc5f58a830da223fc3d18b5f00922cbc02a882d089e0e0c2ce84a5008a26ec025403397d62fb447f86d1009200cc1e28c6d07960f244ef810f011e2fc403985af016a0592047cbef00922fb40198bf1056a404c32a8d9517d60f6c6d58221042209ac0f281e11d5609741fc810f1f0e0f241e587bf078a3f142898e1d1cfa38bc2bc90031f3a010c7a580ad1cd2075c04783fb18d60de4634876d1f4a1dcc21e8a951826040c04b83bf16021bdc4e683e9005a14ac2cc83f508ae409443c827d140a19fc1b0819b038d040e5f5810280672fac0ba8bed022e01240198bf1063e2a0c3d186d1175623fc09184f114861b2408a881b10ae27644f4865308b2103a0bacbed022e01240198bf1004606741478174830f31a43048c6a82eb012418f851311fe1e8c0b0882310360e741cb8b370ca60c5c4468b450b5d045e0248bed00662fbc7558639012e2fac0248bed006618e4081cbaf022d025e5f68d9517d60f6c6d58221042209ac0f281e104ba0fe473e80ad1b2a36ac5f583db1c3a090402484ab17e20c7c081839d072e05d42938f4b1f8a0a3c0ce90130af2400c7ce8f8700860b0c7348379011e1db43b98fc500920c7c32a85131c3a38bc5f583db0af2400c7ce8d951e96040c635839d18d23e9421e8a9518260efc1f483f508ae409443c827d140a0d644ae8c3a80672fac54188ff0f461b440248b0100662c04024851311fe1e8c0ce8187094a16144dd8bf1063e142401687cf08b61a7c13086b880672fbc5f884a9063e12942c289bb17562b5440a881b060e025c4d3865310ae228c346834d006624320c3c049033a144c5f58a8311fe1e8c5d789db021e14245f8802d0a4a1f3c22d868d0466288a0b8c65308b20f720b2ca43111d02d60248023065a308a039c0490f7e144c5f58a830f462c0405a888f104620543468b0f00e505862788c171035042e208845900c1040e02484f1134a308a021cbf301722fac21d80490a261e8c53d88ff11862a1c02181ab01a707ec2c740b597e602d428440cd81722c2c54340b5877600ca054cbeb0e9e190c10686be801709bc0054061867a079a027c171015d012e44580548093150c17c804b17da2fac5f98a8300c2012436e804f122a0332027cbeb0dba2fb421a87a3164207cc4ac8b1d11e608bc1d88823008205a4100856100861cbc39b85b9070e3142024c04b17de02a4025833f00922fcc4e78beb15062fb447f81a503aa2052024c04b17e602d47c3804f122a2fc45f780610bae0f14024877a809f3f1402740b597da11e2027cf9d1d56365410884351cd202fc03c804f100209741dc8e2f122a38741858051050a3d2c161837917e219542bc81031e6a21fc6348fa5087a2a541f78eab20060edc73e81de80c3012c5f68beb0da2018405a82c7019b007c0f940b580c2012c5f780a9922a007a030c04b17e62fc46ca8211086a39a405f8dab17d60f6c110880107722fb412f8e2f122a09cc70e83e70a9e072c1fc828500c2033425481b31e963f145c5816080c33e1c0258bf317e219545f78f4b086a38bc6ca8dab07722fac1ed89151c3a153c755826918d631a47348273042202fc110880107ce072c12f83f9050a09e416182970da215e448581650e0210f403085d71f8a24140cb8a9504fa0fbc80183b680c3012c5f78bed17e62fc45f580a9120a018415940a99f0e2fcc5f886551e9610d47178d951b560ee45f583db122a38742a78eab04d231ac6348e6904e6084405f822110020f9c0e582c312160594380843d04be0fe41428279052e3e7437d888907de11ec7ce86551e9610d47178d9507722fac1ed89151c3a153c755826918d631a40b287011e6a2b8c2bc8e6920060edc73e82a880ab2d7c131404b922a012a028c3e704e1012e5f58bf31506015402589cf10860142025cbeb00aa1b745f681f3030e2fc432a8d95042210d473480bf1c3a084c400825f00aa01440818f350e663d2c3ae804b00ae125c1fb8fc503e210d45f68bf315ce2fc4011828f056208540c782870b9e171424b8beb0caa36541088e69017e3874109880115062c844ac86a7036e02a40ba805b8452106a028cbf3030e01540258beb0dba2fb4573878703e5012e02a8beb17e62a0c5f68b21163223cc55b897b102a012c1e189cf15560bbc3c98ac50891012e0c38bf100aa2fb45f586dd16321e8c47982ed03e61a3c5f9849707ee012c5f68beb0dba2adc58c897b01ba1e8c4798823056e01041d8881503e61a3c5908bf315ce2c742548a830bae2994530825b087e21a45f98bed17d61cdc41b841305de1e4c56285ff01a5012e0288187092e0fdc5f68bf315ce2fac23f85ad060a012c390836d08da10a2028cbed156e01043d188f310462c644bd8beb0dba07cc147895916422b9c02882bf037a016c1e281a680b70bbc0b58abf0bde042c57881c9062d01560c38beb17e62fb45738bef042a0a3c02d805504a607bc05a819e83df2fcc02d8beb030e10d45f7828f17da2b9c02a818f05620a645f88fc51b2a084473480bf1c3a084c4008eab04ba013c32a8a8303de07c60c383e483df125c7a580ad000602a20cfcbeb17e62a0c454897d13622fb45dc82dd082e) (ReplayFast.packedGroup 6 0x161a007cbf10092142c08a85d301a625fc28e87db001e12ac25a8a7301aa045402485d301a6085409a80b90a81028e06b81150092174c0198bed0faa03640198bed1772035408687d501ae2fc408d81150092174c069821512fe12ac08b88a70145045e23080b9090e0a4c2a040d998b6043406b8bf1023601242e9897f07ae06ec02485d3022a2fc40198bed17721f54069821504f6229c08b80a38e26028a06bc04901a601b606c80d70b5e01b208bc97f09a6136446f83b106aa0e3a086c11b022a0124069821512fe045c09b811b022a01242e980d3042a25fc25a84b714e604344bf80490ba6034c25a84b714e6046c09f410d8a820a1c15588a7021a2fc209bca9b0b3201b402485d301a6085409f82870556121430d4117823604545f980490ba6034c4bf8137096a12dc5398bed022e04fe1448293090904de02485d30845046e08a8bf30092174c069821517da046c09ac28f01a5046e08d81170319046e02485d301a6085444f41178092174c0698215096a12dc53984a90a81035608b80490ba6034c06a81150bd2256c5f641178092034c5f880cb0f5e00cc15a8bed17721e8c57940cb830a032a08ac049033a034a007c1ad001e004c2ea8538821f144c1a940478a362cb4597803f008d042e79a8655004a1d7203fc81d00fd040e05d8b7681cb29145238566808f0d9c208816912ba011c12140df92561bca065cbf30066273c5f58194817300cc5f68bb90faa2fac36780b9153e032c06887af052a2472069cbeb17e600cc0bd8bec819b1ea401940ad982602b2065c03317d623e418040b980662fac3678a2e816b0b8c01940ad877e21e41e083aa815300ac0bb409d8386152c53c85fe80c33e74030402b97e2027429f802a813b2fd45f6884b12d5025e3d28550805700ac5f680cb17e5021e21483650d8a1b0c5598086812718b4047c7cf104902062ea89b7016e251a02fc691103e14dc41f402b97da2fcc1bd8bed17e600ac5fa86e9017204d43638bf106960ad45528a970f4621a4592402b97da00ac5f9837a80333e747c38fc5058621fc1bc80190eda112a00ccf9d1f0e2fcc4058433003231e2015cbf517e602045f6819d0baa144c01f893f02d6081c02f8b9914f600ac02f807307c20004066402b8de61bb405c8469019a2aac4ec8723124e2cac0b982db005502065f98bed0f1e2cbc09f805f019901ce61181ae80c33e1c157887f1f0e10cc221402b8f4613d4477802a80a7014c5f6405597da047409888b680a723fc1f6404d880636ac63f83f10139012e147819d05a61882019cbf3006603aa021c80b086621ec21c8fa512be061a019cbf3009200cc2ea8beb17da03940218049006617540c98bed0ba62fbc47a80490a262fac36e87a302ca271c4ec891d0c920d6c069404397e62fac02480330baa010c0728bec808700cc5f680490baa2fac5f8831f0f462fbc47985130dba141427b8a430762205441182cb083a27ac3298b37182e0ef4085403397d62c745f9804300662fb45f580df0f4d00ce01986bb0091010e5f6804900661aec2548beb0dba2fc424b831f00863014283828d060e0bec17a84b70d0e290c203889f00920e2c2978513183608bc2c582b90b6e166409b831680872fb4019804b008500f601e82090b1d012e5f880490a4a1aec47987a309522fac36e8513092e0c7c27884fb045e0bb44118b37009626ec1eb83bb078a0f2c1e4807280971e8c0248bf1063e083c63340438086012401986bb17da23cc3d184a9009a12ac025404d8092144c5f88497063e142417681a103321adc1c48429060e2b52025c04917e20c7c24b83a911e61e8c5f586dd0a26140c117816105da208c59b839d07120c5c183806080872fb401980490d7623cc40a4037923a053c18a403397e600dc5f6803317e201245f58a830da22d7c18c831f0a5e03940d48043096e12ac025804d14161ebc195859d00aa0f144ef842914e2014c22c814c80ab012402289bb17d1010e0248beb01ca06a45f8812505820b3454186d116be0c6429782eb063e11a45978b010a12282c4dc850f12720c740fb88d9008627342ca85bd12320d044d284f50ca617e456982c50f0a27fc5048984809b012425b84b517d60b340408319150611a459780e50da2062449c831d03ee0a8446c84a3012229cc0268a9709ea17e40b5878504760ddc2ce8734809b2fac541831903120c7459786d108ca29c41a689ff1406199a025c049096e12d45978beb0706040c16a8938808701245f8852f17d603940d4831f0a12143c09282c115060bac36881b513b60ddc555840714ee24d40c68919121100de5f98bed0066012c5f8804909e2140402a84b7096a064c289838b17d61b440218037045e16dc02683c50796277c0b280230235013647f87a317e20124278850109562fac368804d1376156460d8af317d20c1c57f85c7011e126422c89090ca610440378332811f2fac4a082510f5d013647f87a308d22fac3688049008a16740268499152e0ea418b833d00d20c1c0a681e7116a02a2026c8ff00922fac4a08251073e1ebc183808f17e21234034804c811f06f41a58793161e108201bcbf10092064c289862103b207b42c789a5006e23c4214829f113e024a02acbf3009212a431c8102809700cc024842280672fcc02583c513be2fb40198bf117d6))) (q (q (ReplayFast.packedGroup 6 0xcf400cc95f08220062032c23706560224496802305ae1a5c43582d900e1008e04480d7042a00ac147859d172e01ac376886b01e229c200cc6030c5a0b9405185f317d900467a58bf10096035c047896902163cd44be897f2006195401f8fc516ba00ac734826f10e6205c5f985751c863904555834d0032035c4be8bf3069a2aac4bd896912fe2fc4124881710e6004454186850dae29c424c8023017211141984023860a16b41988577004611dc24180f700ca16742ca82d70cae0ea42a54065938625f45f9834d155625fc01f8bf1042a00ac1478e431c82018c4b0854913422d8c3298bd10135008e5f98bf101ca2a0c7218e411076210406a80ee802325f45f9834d155625a44bf803f17e20ee400e8093004601b454284dd01122fc417e8017002200fc10a802b17e60a3c1248e431c82082c1dc801d09ba26d40358065028601d42cc83d301ce04b4043406d97e2035c5f9834d14e2126454f80b88047024c4bd897d17e22fcc7218e4101e6008c0368b770a9200dc5f6406d97e2008c4e1809312fa2fcc1a68aab12f625fc01f821500560a3c439801d1c8623e408f8653101226840b38bed0d4a2474036411f92fa2fcc1a68aab007e0854015828f102e21cc04d823706562e5c0808b59125a16740a28a850b2608943a440f39f0e19944e18093005639a45ae826f1b2e0bfc4008e1d0616035c025897d17e60d345558f4b17e225a40858f3512fe15e432a8fc5042a21cc40b8575051e0ee400e8eab04ba2fe41e883430eda177c07989c317e208541dc801d01761a3c5bb85e10f060c4c2088127025216c41c840f39b56029443f8c69014603cc06285b50f06059c61b87a517da317c47f86a500da09bc17f880104ba2fe41e88a13152a2fb473e8861009a0edc606864681e725f45f9834d155600fc10a802b051e09247218e41041621b42f085cf09e6026c11b8b9716b216545ba4019a026006406b897d17e60d34555868512f61b5c5418a71023e25a44bf8bf11c86390441d88410662035407280ee8033365c17f88011f0e006401085490f421a040798bf907a20d0c3b6813712d225fc01f8fc50aea2e1422e8a9510163e74222855b029904de09b8a85029b03d43014019805639a45ae826f1b2e0bfc40086651c3a0c2c7a58bf102163cd4801857901ae08540258bf3051e21cc1dc895f1022152c044892d15fa01c4080886b01760f8c3768a711b5609740528a9f0a8a0062079c22904ba1f9475580f31cfd04de4be834d026e25ec174413792fe126452a810680e301c403582430b3a05ca08fc49917e62a0c4bf8e431c8220ec420855b01ca03bc083c6650b260b5c3e7854b04360ea206ac59305ae1f3c1b5854a8173005c008837108520b941bf895e80db14441ec806c81371a64340809a8147270c01f86530ad6268204dc59b0e9229543e0409392f622da047c04b163101ce3c1821517e609247218e410416276c4ef89cf05e6257c2c4815906fe166408d404b97e22fcc025821517ea276c55a404b81262fcc04d80d70baa1994147819d022a0c7c025881710e600fc05c832b0a960bd41cb871512ea086c047404b81361754332828f033a21cc7218e41108220ec5f98073144a028c08a810f009613cc58084b509d62fb45c68b930f461a7406a89a68147175419c80a281e32a5c077caa51345028e05b85af1601026e5f980730b02024e5f9809b00e6276c4e78ccd13b2279425280f117da1e8c0838bf517da1e8c02584f300e62fcc1248e431c82082c439801d004200142a4823101de16644e68093014604d2077c04b09e62fd4118823305ea2fb42d5889f02360d5c21883a1078e0e0435c82230472024c20085f50f9e144c01f831f01dd041e2a58afd15e503c65fa889f009613cc0ce82491c86390410583b907ae011425a84b70b3213ac08d8bed0f46041c01082f501e21524223838104621e0435c88af0ca6047c2ee410792be152c0348afd130103be5ba836e81272fd40ce802b096a12dc2ac84eb14362474041832f154101ce332819d051e00fc0158bf310e600740838477090604dc083887d0cca067408789bb17e609247218e41041600842a480930b3a2e145fa82150baa162c5f6842900e5024e1cb8483150a0674289803f07460c7c0498bf5042a175433f862d12ca1f3c0778825139e277c44f811b084904de4af854b067a022409b8bf5042a175415a804b01721674037806314362fb41268bb903ce0eb4183815b078d04fe49684f91599024e4ed86750125041e4dd831f020e232c5a941078cca0674147810f007e00ac5f9895f0a96022409b8bf50baa02e410a859d0b1601ac08383c90b6904de5c280b8826b2fb43d188ff0d3e1ae2098c6ed0dd2119a08dc48906b901560198bad17d61b4454f8281016a190c02a4117801a00545e441158dda1ba42a0410d9f0e2fcc405801b06a103661e6818a809b36ac02640d7801e14fc5f840d593462a5c1f5405384c2014a069c0830bda090c2ca80a304ad032601f80b9937210b428a83a2814703245f6400f80662a7c5f586d1001e0b445f9406d8446090a007c3c50092174c06982150066003c051806d095616a42c28131178901b600780a3009200cc05c804901a601b400780a302ba057c02485d301a605b430d81150bd102e65f884910a562fb449285bf0ca6) (ReplayFast.packedGroup 6 0xae50e802b0199003e00780d880d7003c0564069801e0ffa033c00f076d018e007845c808b003c0224027801e009a02fc00f09490176007858880b3003c0c84055801e0562026c00f1331012e00789cc8087003c1eb4039801e10aa005c0d700162fba014c0791b2e00a424e40318b8a0a8a007c00f08f500b623a89c313410046187826c801f058c5f78bf313b600440198bed175e003c5c281b516fe21841b9401197de00445f94023800a3aa200ec4111349006605480cc801f0854495800f0c41004606b86e71042117c5f6400f8522058c279892b042a037c0ce85830a2600fc060810f131a02341928bf10c3e2fcc44389db0192086c3e7810900bd002e00580190ebe2fb2005cbf1003a24c400584b7003a085c2e98011001e19f4011400b803a002c01680c3018e1f44008800f0ba616bc10b8931004e008a016c00b0ba600441c083c5091a0874191402391f20f141eb8bed13762714010c7a318cd00661d9801917ea007606b86c8803306fc00c800f11f219245f683b080330d345f9401180222fd4498801117ea0ecc07180118dd200645eb819917da002c2e980d716aa007426184b50021007600585d3064e123c007800b003a12ec5f687a30032035c3748b5517ae068447985d317e605e4010800b17e200640cc85d3002a1552010c5af0a1a014c0e889a6803b2fb406b829a80330f145f6800b053a174c06b8327001e1ba45f887a3091612ec5a981490a2611bc01f828b0f9e0d9c0dd83990736030c06385af07ae26ec1ab855106be290c3d382050a1a0e92007c16317ea174c005800f00260054008c55517e1003e0b18bf500162fc421b852f0b5e044a006c29d032616dc01c400b8066003c5fa89e717e2002c0078033044d002e5f78755156a07ac19b8add00662fbc06b8bf5175a17640ce828f17d601543688a9f00020a0413f842f016900260e78bf2800b2fcc0028beb006615a400c400597e603ac01f8bf10772390c7208009018202dc271895f0a9210445f6809f11fe001436888a3115a126401140058f1211dc004804b10fa00147218e4109c615240098015001a02dc4af809f0772030421480db07022fc4208803f04920074082875b02a2055c02e8059015e2c6424c8a6309d900167a58bf10caa390c72086650012004427185490f422d740158e6904de39f40b7800b016e36ac01887e504520fe43ae895f000a035c025809f102e0ee42ef8bed08223e740608335200615e401f8fc5042a21cc5f98575051e092470e801d004223fc5f886d1115a2acc011c653015d00866cb8789020a01347c38a8508ee1d6c3dc83450d7a054416180430eda25a45558155152a3cd412c887f01a631a40b58fa50cc60ff2008c00917e621cc7218e41139e00442a481951c86390443e8009002215240158bf301ae273c4398817088a030401f828f049220ec420801d0f12041454284770ab608d4010859d17262e342f68453036229c410a81150262173c08881510576054c15e402197e6035c4e78873102e111400480c1007e1e245428e431c8200442a4804b028e05f43e786bd12fe01b2008cbf3139e21cc40b8445018200fc1478e431c8220ec42080210a9624b4008801981ae2412008c02301f9002606b8bf3011e25fc4b48011001200640048011011e25fc5f8821500562fcc14782491c863904105887313be273c5318a5d00c62fcc4e789df06762fc4332887307721a3c24b831300e60bec3cf802d00cb0cf403489bb134d00b64af84110059018e0318021067a02242a5892d00ca1674017837f00ce1ebc03b81730485018e7218e410a921d344e284ec803324145f980d710fa2fc4332828f10e60ee4559801917e22acc5418e431c8220ec420881710e61674083868d0e221be419581ff141e24b42ff8203154a300200cc019042a00ac19e806300de0f1c5f68307060a079a033c9bb17ed0196010854b00c601bc5f6841f137616b45f4402f8b32165408d4009809600447a58bf101ae023c4b4810b1e6a25fc80185790caa199401f8fc516ba00ac734826f10e6205c5f98575051e38746cb82ff06163e1c400800913b6277c4e78f9d068a1db401780d71f8a3d2c5f8810b10fa21cc40b8bf30aea273c7ce83450eda276c0158e6916ba09bc17f88010cca3874185833b1e6a195402583b9067a1d843d0895f082200b46d5821904522fe41e8880b152a0edc5028fa518d221fc0528eab0f3e23e44ac881b0c5a0b94051402f846e00bc0818daa805f23ac7ce8d971cd2387411e8bf907a2202c54a8441076e0e5450283df1f4a0fd463483a710fe304c052901307c60c142d688d0801319941478bf1011e25fc02580d712d2004419d803f17e6390c720883b108201940488009067a09144af806d0f9e0b944e180a3062616d401788dd01fa2a140788a71045613cc098400980ca0244147802b042a2fc4008833b17e609247218e411076082c420881710e608dc1958023125a019c5f9892d00420854015828f150221ac035814300e216642ca8b07075a002404e406781d204fc2a6816b088a0b640e0824300e22fb42cc859500ce046c60d8101018a0d92016cbf105ea1a3c5bd831305ca00b2036c3b917e20cf4208862d12b10196147802b042a2fcc7218e411076210440b887300ca21f43328bf1011e25fc4b480110772)) (q (ReplayFast.packedGroup 6 0x1e8c479852f032627dc0e283a303b607ec3748643003a0cf40f387af08b2147c2fc4007803239a470e8385017e2fb4000803317e22fcc0038005002236ac08c8ea904ba200410980131b2d001e003801596a63cd2008c001032600647348e1d070a02fc008880104ba3aa400f81d91319001600c8e691c3a0e1405f80011c5e005471780191cd238741c280bf002e006401980b700020ce42d78e691c3a0e1405f829d000a08542ea819d059e012c73e88010fca08a4749822d12f1005e754825d100200a200acdab0022262c400808704ba008c1f340079e963e1c5fc802517e238741c280171d520014167802b069200cc000819d17da1e8c00a8655007e01b409083d1000e0824001401797e2005c6cb801517f238741c28f9d003239a432a83d11016018473e801b0a4e00a43f2401797e2006400b81d700c100ae0028bf900323e7473483e706fa0f4473e810c804b2fc400b8e2e803f3aa41f185d50bd1005e00081930066195401f89f70716001c5a98f351e962fe4012401597e600cc5f6801380160c24541800103261e8c4798513007e0e8c2c7803b03f61924433401185920ca40dc400b80160002007cbed0d56201447c8bed097a30e2004c01700260a74289803f0f7e07345a38831012d001e7ce8c3b101500065f68001000e026458c40078c962fca001c8f3104500060008bef0dd207ca000c0030002060c60140018092001c0608001122a063c01f80030c06081c1d181d90ac62adc1774007800224540c78049007e000c58c897f15562c8428d82070746076401d82990b9e00fc0c7820703b607740fc81f50062007c5f88015134a00bc1238411011200aa001c90b00222fc419a80070246245400480191f3a3d2c000804902163cd480186551cd238741c280bf01ae3f1410a829117e600d4514801f001e063c6d580030372200412e8bf9019e1db40348a95101600961e88f868023002448a812317e201241f18959000224040c781d91581002648a812301ae01241488bf313ba0cd45f885c5121600fc00486e32006004475583e312b209dc64480010ad603fc0fa802d132d00464858f351e962fcc00c8e69122a38741c280bf002236ac0dc880104ba2fe45f886550092042c091857901ae3f1400280071f3a009401c8049007e063c0fa8958807338bc7c3898b07a201441bc806110fe1db454a8c6900ce3e9473e8072804b1b8c5f883350246245400485c501ae0854024829117e600644ee8039006a00942148313005a29c437a8b210276180c0588901002a01540fc811a8073048c000402d97e200d4189801f093200b4070812f002900b65f8842906260bec0708399073a0d5c45e40258b9e171410a8bf1190a074c0ee81db06c626942ae8876802b2fc401a883d12020c4c17d88fa8023048c5f88497009202ec48a82910002180c25382b1003e015c0c7826707ee04ac18b4009809211d422a883c800f185c0248123011a001c3f58000800f2fc419a80a70092048c48a8b210a3620f423a803f05222fcc33c86a913aa06040bf87a3001223fc00386e3153e11445ed818f0f1a1eac173853509da1bd404a80f5011201da004cbf313aa06040bf86e3153e11442768a8114f204e2000cbf10a86012449280091e9601247c38477000a38bc48a8e1d070a0b3c5f98ae700622c8428d883d007e035c10a82910f4624942a88653005a10a40128015000200442d6878306e2009c02a82f1069e269432b8205040e1584132816900b20502008d00317e61e8c5908b2b015611a41c688ff102a15445858049014e042c32a8e2f003239a413788011f8a3cd428d891515ce404c0478f9d068a1db40318a9510160f445fc825d1d561ba402085bb056e21a4186801113ba0bbc0b585ef18be016a012c9250ca62fcc3d18b21165602ac234838d00922454053851b107a2b9c10a80191c5e0092004c653005a1e8c47f8bf100922c8409d87cf08d22fcc4118b2b017a2454053851b107a00fc57380a10762194c40a8e2f003210a458c897f06ce03d47c3802501620154004803900862c044dd804780a6269a016c32111a500261cc839b00620a442e7824717fe0814103856104ca05a40a04007803238bc5f98ae7122a028459087a311fe0ec432980490c0620f458c897f08d220544118b2b17e23e1c05e8025002a234c2148031007e0a4454f808f0f060dc4013805d00aa1f3c2e7859d00121bd452c83671232091c0038427010100264e780090a9a2f0422240258092234c2148f35004a2fc432a8f4b0eba00c4734826f000a38741c282cf1002035c7e2900305222fcc01685b500e2020c05b807d008e36ac73e847713161f9463f81cb17f20f441a1876d01223e7420a8419009d02465f886551e9615e4801880b152a018c0339013140a3e94634887f0f723a4c74a825515c6092c20886571349023e5f98049139e0a945ed87bb067a2af455d8be3008e1bd40be408d81ae287a043ce6906d22fb2040c9cf17c61fec5f3817d048618ec2988a81026500a67178029000a0b3a01bc8f31052205401b832a80ff31a443f85270f723aa40028c7e803b2fc418f801c80f30a740b3899080ef052c38680fa80230c0c188801080eb004c08b8bee80e700640ef402d807e00b2038c5b500fd01be0408bee806f1bc401b406d85220232026c2150099) (ReplayFast.packedGroup 5 0xc2f917e6002c2d68bf10002149400280070dd223e418f8003153e00245f687d50f4604f448983930d562ee40d280d1123a194c35c8927068e093c250804506ea1674566400b800e000c0028a9f139e1ba45f6839301a20032003c00b000622045f78291000a00045f8831f00062a7c5f687a30d5623fc0038bb90d72003c0008bef0baa085437680b2801f11ac3db89a6800f00042ea8215000a000c02f8027081a0f2c3f08947022a0472002c001000a000c1f28c05060e0042002c0050006001c56e8013127a33044a1800f0656032a009c003002316fc5f6400f800200145f580850d7603e41af400797e2000415a8bef0c5200145f5800b17de1b7400185f717da215c0d18bf2800b00040028bef0baa02ec4db84710252049c0038001002d001e002806f000100165f98001000e000c00589cf0dd22a7c5f882b5000a2fb2006cbed0faa2ee448e894315ea1a8c3d740098006085c3ea4007801e000a002ca4314d5000e0018bef0002175410a8033033a2f54141807517e20314279807b00961674002800300022fbc2ea819d050600cc5ea80c5085203b40f4807b042a00240018bef000217540ce803317aa03142148167052225e2002c05f009a26ec5f6831f0a2600fc146800517da2c2c3d18bf3069a0cec6338b890f9e014a002c02117da1e8c09a823304720bda001c033000a0a74001800117e22fb43d188f3063e0ad4289803f0dd22fcc00387e114861072003c81b03f6064c0e2400580022fc45f687a30dd22fcc092800509321074005869d0a7623cc41184d5174220bc1a68625171a2bec4b9844f124e00da002cbed17e200040018bf31356194c0008125129d000e5f88bed000a001c4798bf30dd21e8c597800d00062f8458f87e901b9003629d87a311e62f8458f85f915fa00da003c00103c60016801800b1f8a001c3b68bf11f0e2fcc00880010caa144c0198f9d06f20d141e8887b087200340028f4b17f20052008c03316a6042c7a5400d8efa0032003cbf117e6000418f803300f200fc289829d17da1e8c4798011129e20540018007016e125c19c86310b5e10a417d82f10026000424b8653002f13ec045401392ba00f418b8064800f2fb44798011102a00cc00080790f461ba40508b65000e140c0ce81a10a0a1f0c0fe84291602130c4938046800f00cc005800117da3f140038a9516a600447a58e2f1c3a36ac4c5838500521e8c00188f3102a195401f85131e6a404c2bc8773200601ac00c829d1f3a39a44ae803d1876317c5028fa51cfa3e1c3f2807e8023002c000831f006600fc289829d17da))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1446] = [0x40048a408004000000084008000000000000010009020000060200000000000, 0x888000000000000080000000000000000000000000000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40048a408004000000084008000000000000010009020000060200000000000, 0x888000000000000080000000000000000000000000000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1446
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40048a408004000000084008000000000000010009020000060200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40048a408004000000084008000000000000010009020000060200000000000 (by simp)
  refine peel_all [45, 53, 54, 77, 84, 87, 100, 159, 170, 175, 206, 219, 226, 229, 231, 235, 238, 250] 0x40048a408004000000084008000000000000010009020000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j8.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x888000000000000080000000000000000000000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x888000000000000080000000000000000000000000000000000000000000 (by simp)
  refine peel_all [175, 231, 235, 239] 0x888000000000000080000000000000000000000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 119 ≠ false
    have hv : Q7.OrbitH7.ext p d 119 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
