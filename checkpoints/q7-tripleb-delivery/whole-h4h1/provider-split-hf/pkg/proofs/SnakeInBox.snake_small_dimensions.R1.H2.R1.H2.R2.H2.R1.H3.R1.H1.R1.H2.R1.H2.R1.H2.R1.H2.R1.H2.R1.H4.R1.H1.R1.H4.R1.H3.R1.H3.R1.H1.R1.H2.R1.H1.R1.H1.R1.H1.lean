import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1558fa)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x10f18d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde19c31847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xd619c31843) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1111d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b9)) (leaf 0x1822e45b899)) (.fork (leaf 0x1021842e851) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437831) (leaf 0x12789e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1422744a88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba35462855)) (.fork (leaf 0xf21d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x4f01e)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10d1cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15787e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d81b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xea1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x17a2744681d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19626c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc598a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15687c)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce19c31827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45288d) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe61ac31843) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235469895)) (.fork (leaf 0x1e61ec39833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023f4768dd)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b232463889)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c6785f)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x63e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x10218428821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x10e1d1)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6704e)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1da1b43284d) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(finish h)⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f859) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x123896))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x202384688a1)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1a433847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc53897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xce18c23827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x12222408809)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619c31843) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b2354698c5)) (.fork (leaf 0xf61cc29833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bd)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1111a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1121ed)) (.fork (leaf 0x1422744a81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11b806))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1b43284d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18bf102ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4780f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10116f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c23827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd219431825) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8a1)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c53867)) (.fork (leaf 0x1a224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635469853)) (.fork (leaf 0xf61dc39863) (leaf 0x128820))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d639c71863)) (.fork (leaf 0x13a2444688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45282d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec5989b)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa213425845) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c63867)) (.fork (leaf 0x16224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61d439833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2844e81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2d452835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b5)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842f821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e42c839) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca19431825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7)) (.fork (leaf 0x1762b45582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x10e1dd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc598a7) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x184f022aa)) (leaf 0x17e2dc53897)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x18620c21803)) (.fork (leaf 0x1622b44682d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd619c31823) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bb)) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e821) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234467851)) (.fork (leaf 0x1021c436851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x17a2844e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239454869)) (.fork (leaf 0x16e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5602c)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x10f1cb)) (.fork (leaf 0xe21b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219431845) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc7e881)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1141df)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722d454839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xee1bc34867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1d239434865)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1568fc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc33847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x19222424809)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762cc5589b)) (.fork (leaf 0xe61ac31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec35863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224447889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6a054)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b3)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021c43786d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434839) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca19431845) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x85)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xe619431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xee1cc31833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x121892))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678af)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee1a433827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45282d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x185703604)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1a232463889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bf)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c6588f)) (.fork (leaf 0xda1942682d) (leaf 0x124818))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2e45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18c7112ae)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10aa13) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da39452865)) (.fork (leaf 0x19e27c4780f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10616f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac3284d) (leaf 0x123816))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xd619431843) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102169) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x111197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1be17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13e23c4580f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1762744d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f45688d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc778df)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x79072)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b7)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842e859) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437851) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1d432825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x87)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xda1ac2682d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x10f1d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1bc33863) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1722844c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1942a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12620c09803)) (.fork (leaf 0x17a2c45682d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da39471865)) (.fork (leaf 0x10e18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc53897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15cc2ac43c396520f0a1e6cff703c23fe21e4cbe707b10f0e39b880687772f8c1e943b98eb62a3209bc137034107360e68b6487470cc41ec437786ee2daa1cfcb6906222f44186431186222da21c5c1e10b3d0e2638e8b6c870f155c5b7438585660ab40ce4383836e1c3c3ab870687030e941d081a286ff071c5b2437d96d22374557890a86eb26541ba437b87d60f4c1aac35306aa06721bbc18112da0dd64cc81ac86e3042408581a286df24ac49781a086bf0d441a7819c86bb24445b4418196d625a40c0896c86770cfc19d819c868b0d141a1819c86b70c5c18e81a286834064814425584aa39ba19bc2551cd90cae12a8e6a864f0954734432384aa399a0f4c1e91b050c860f48d8085fb07a46bf42f983d235f2179c1e91af508061008d7485cb08046b942d5840235c2169c2011add0b0e1008d6c840f081c6ab42bf840e355215bc2071aa50aa61038d50854f081c6a742a58016351a151c24519e10a861228cee853f0914676429d848a33aa14dc209199d08961128cbe8533089465e4227844e32c2126c227195d080e650824d0406324a14ac24d191d0a4e5af88c284ff2d7c30f427b96b617f213ccb5d0529026e5ae809a84eb22ac5b64273917e28e2138c40d01f909b61f183d284d72d943d68c030f55099e1a5819c84c31cb43d5425f85220c2212ec7b10e2a1e62080c10116c1096e7408e8304b323041498b6884ab398c0008e6484a7070c5b2425195622abc5b2805716d108ee5b1879917fa1e5a10dcaaf148508466638cc9011f197c0478b6a840f352c0db8d4c840335a439c8d6a83ff35645da8d5a83d335dc0e78d7883cb1a445b3410d9a6e34d45d68d0a8017002c6988d2080170944086824519e6090c672823b19aa089466281ff03d20804103821103ca002c813902518a9002e0058c6283cb07946384211842231ea103c207191108061008c9883d307a465441ff843632da086c2450486082411282271a0e342467a8cf719e233846718cd719a232fc6588253040607fc6488c93191a32040868c7e84a7328464d80f116c1094612282430412346c68e8d0b049e340c6788ce3199e331c5ce8cc8849f342c67a8ba719ed09361268c7d035e31fa126c1ff1901091667381bb19d1090e104823b19a5082612182450412080c0ff8ca3194a32746488c93191a320407d8c7e848b089c6594243844a330211dc23b044e086c65a423b844a330a113ccab000632b2112ccb9036632ea10dc1e90412329a0f4c20103d2325a100c2070402321a103c211040e31e2108c211043640948118c528437002c630421183ca31ba104c1e9040632520f4c20103d23212100c207040231da103c2070412408c8108c508413002c62f420783ca31b2101c1e903fe320a0f4c20103d231d2100c2010406408480f8c4e8407002c62e420183ca31aa0ffc1e918e607fc100901d2036312a100c00b18b107fe0f28c6683d307a40ff901f203a31320ffc00b18b507a663481e596ba3192005cb5918ad00260048bfb0015078e0048bf9001507860048bf7001507760048bf50015076e0048be90015001e0048bc7001500160028b8b000d073e0028b89000d06ee0028b87000d000e0028b85000d00060008b83000506de0008b81000506ce0008b7f000506be0008b7d000506b65af8b5b16ed068e5ae8b5916e906865ad8b5f16e506765ac8b5d16e1063e5a4800a831b2d14005418b959e002a0c4cacb0015061e563800a8307275c0054181919e001a0bfc8cb000d05ae44f800282d3227400141679136000a0b2c8990005058e44b800282c3224c001415f911e002a0aec74d000d056e3a5800682ab1d2400341518e86001a0a7c741000d052e39e800682931c0c00141478d02001a0a1c67f000d050633e8006827b19ec003413b8c92000a09bc647000504d63228002826718fc00141318c7a000a097c639000d04b631b8006825718cc00341298c62001a093c62f000d04963168006824718ac00341218c52001a08fc5f1000504762f78002823717b400141138bd6000a088c5e9000504362f3800281f7179400140f9800e178c00240f7800e178400240f5800e177c00240ef800e177400240ed800e176c00240eb800e176400240e38006175c00040e18006175400040df8006174c00040dd8006174400040d98006173c00040d38006173400040cf8012172c00540cd8012171400540cb8012170c00540c98b7e0022063c5bb001103162db8008817716cc00440b38b3a0022058c599001102be2ca8008815b148400440ab8a3e0022054c51b0011029e2128008814b108400440a388360022050c2a50009027e1518004810f0a840024083853a001203fc29b000901de14c800480eb0984000407384be0002038c25d000101be12c800080db059c002406982c60012033c15d0009019609b800080c704d400040618262000202fc0af000901760568004809302a40024047814e001201cc0a5000900d6051800480630284002402f813e0012016c077000100ae0388000805301a4002402780ce0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb4c26c8e5285a7132473042a9866e0aa426c8e508553132472f429d86560a7426c8e4e853b132472e4299864e0a6426c8e4c8533132472d4295852a0bf41138d6105a90a562568d8c849b093417c82d30552357a126c4ad1b15084614e84a704220a641268295099d104e2098b6088ab26c422a44d79e4e3ca41a384d68b070d34200838880f306cc0408078893f0f8c1de443787d610da22ecb630f66127a213c1b7084d116e5238a4908ba116a220c1db1352276a147c68d0881086e1468287051e086c5b4425d84ba2d8a2adc39717a60e621cac39b17420e520cbc6b7180a1af20cacb63032a2ec40cb455796de156c5f385568b031e9c5b2457f8ab62dba2a9c55316dd15762ae8b6e8af71eac5b245798f362d8a1b1c36316d515de00088a083bb07745684575943e2db20f0c1e1166915c600288d68adf242c5b441e383c616d22b6c85516cd159e4288b668ac306ec341455f92de2daa2acc96b16d5026e04c809a84c70004131455581322d7c33a455192da2daa2a7c1db13b5153648a8b688a97243c5b44139836e04e21b2c36516d50d9e1b38b6a86d70dac5b5436986d22daa2a4c1b300f1151e0d78032839307245b242ab800a0aaa0b6c1cf02d907160e28b648337066c5b1406b800601aa0c8c19116c5150e0cb8b62833306645b1453f836e1c1a12bc00704ad0c2e1858b688a7b288c5b6453b8f322d8a29cc79316c514de5128b6c8a67078c5a5431386262da2298c30916d100260048b508a5f215c5b340ff81fe2d8207ec0fd16c114b62aa8b6e8a4f06cc325452590b22d9a291c85316cd0ade4278b66853f00242e04227856e0a7c69f810d1a8234846928d0f044e33d40f28cf6853f0a7c690443b9e4e10ec794452196ce214461088548327064c5b1451f818603040ce451d90c6197435c451b9b761edc6de450586620e041b6410382062d82281c9a9135e2dea186cb6906120c3414080270345133e2678c9e853f0a7c69444b189623fb227ec4b11fd508461088cca894f129c66d44f9954e2a32277cfc715663f2219fced5063e3b5a0e1c1b3067e070a274ce0b103a3832273cf2713363ca2272ce0b10463832043c2e9010e0baa270c7c303ee06b426dc00503451366724824b1c8d135e4d58b7a89ab0f445d283da89a32a6424e41cb83962d92204c24b10f62d945b0850900ae094a1dec33107ad0e261eb8bd707a101365b482af080a0132187cab900b62a12152c99713262dea150c50102e6134a14dc7570ebe0682125cb6716c2092c4428b64849f10245b7424596ca1cdc2294243877a266c5b54209861e2da2103c76f0ee20682100c1af0be507fe3b58763034105360a6838916c501960328075033907a639788171015041e5b081011742041a005c1ff09a207a410082251ace081c150829b0016082412182451a8e352412782a519ee34dc34b8cc8854b333c67182a519ea34d466b80e716c10a966788cdf19de341468b8d211a590a6e14d8cff054a043468942a1854a04341508d171a5e002c6a444d1895a36420ffcda51b4613446c981ff1b2913461128d6305ca0c8415fc4ad1b1d089615f84d1053e34bc11282a11a3113466a2829f1a52348214fc2251a2a344c1278227840633ea112c20305363402101c29f09a213541128227099e080a26ac211199913462538cdc899f2d8464d80591939132672a80071cad12fe74780051d2112f674e82bd1d3d12e65b08f5908263d5a259c4b316da3ef454f8fbe89672d8c7de84ed1f7d12c67f4846f1fcd12be80481e320150a8e808800920250a8614d8d050546129c1218ce085370a842578211053512be2538cde895b36145b387731b0d12ae39b887b101d12a60ab81d1039508de70582371c19129e66b809919b1129669a8d370df21bcc0d641c79d9e3b8c7728ed51dae3b245ee8ebe8387021403c406796ca070c03381c6894306b40dd81a2893f17e43cd44999232126224eca8d186e2a1a24dc6570fdd10de1f683e3086e1ae224cc91f0359124e54c8a8a891323741e9447f96da28846178a2288fb259c5b5447b865e0c940d143479e4e3ca41d389b116d5099e1a3826688f300bc01a821e88eb15645b7404d96d20d6c0d1804d073d020e1c88083072d09c65b08aaf04a209c45b4447393ce27a40d044718f2a2d8a237c57516dd11b6434824116c511ae1f583ed0d7511a65b1817308cf2d8c0a281d1033100fe1b881a3007e039202dc8d911b6068202cc05b00b22d92232c44b08920672231cb6b12da30bc4b7446192d22daa22fca1d16d9117637a86f716f5116e5268a49148e292c0d686ef0de22dea22ccf9d149e3e7a22bc9ad136606b222ac9ad135626cc0d687bf16f5114e3d18b6480b7016c30c8b6888a31bec37e8b7a8883194c35a443d90ce214221dc9a7134206b221cc9f313e2068221bc65916d510d61868b68886737046eb4105820a2d82218cb670e9e2162217c97116d510b645e81a088572d940e68bb906fd10a651e8c331481109e3888706884b3f440ee8fd2874f3c9c1d38f2888473e747cf8a5d14be06b2210c86716cd107e19a8556813302645b0441d9df23c3a20dcf6303b63d92207cff3081d10661a483d0882b2da4280830c879b0f347fe440f879a3fea205ca49148e2dea204c55d1786154a201c81710210ffe3e8870687f3) (ReplayFast.packedGroup 6 0x3d341f98f4a8d9f401c15146cd844e0892365c51b1b291b265b2872b0f7a15ea363c2850d8b0e841ca417f82fe2902333c66716c91b0e0d084390e6a0e0a14dcb6303420a6c387866a885f301421746c189f6134a358c8bf14891abe144826287e70fcc4dc8b6a80f7024c03d417f82fe28e2356c2c50d570ff426a46a79dea19967868f1f0cc91a963d881ac8d47228c2bb41e79b76079c6de469f9c16209c706424d9b8a371c0ec8d93097d080e7838f1b1e5d0436101810d04991a6e76f86999d663b2234bcdbb0f8a36f20eccdbb03b236f234acf27076e3ca2349c12d08e1193e3278b688d232d943968a4102b615ea345cf811f2119ee33d8b648d130afc190467996ca091439b86788d0f36ec3e18dbc8d0b378c6f5415596ca1cac40781550af51a0e09e81ac8d03382c4158e0c88af3c9c22b8f288a1b14345b2467f858e0b040ce454b96d2152c618835c8cfb36ec3de8dbc8cf71cdc55882450cf304942bd467788022d82332c5d70bd217647a185db0656199233ac81510362dea339cf0b0ce33c7c799407b80f61522336ce7104ea39ca02ac055006d0a2e14582628cd714e4095853a8ccf2ac412246658bbe3ddc32586619f0a197e7ca8fa68c9f22fc557854c8487090c0d1464b8bce12e41e685af057e103c1904649903206b2323c3d717b20f4a322cdeb1bfd190e32a85268c832064334880c8c7f1944293463d82ba053c407463b8ae614b231cc65d10da1ad213bc92312422dea05fc0bd017e067213ac27504ee2daa31bcaa915262a3a31ac4df00860ba2319c1a10c560802318cab500110b260fd81f9059118be5b28abb048918b6236856c8c571d943b081a08c53116c30685f9032d189e20080b907b9188e09f861f82b204e230ec13f02de04e230cc76715722a1230bc755084d100e39784028c2b1c640d6461393c2278c0d0460f90223064406460d949629340d6460b96c60754303c041032918161348262806f00dc05f81710a8d17fe14682628bfb2dbc2b987dd08e917ce5b7857303f611d22f8c447088a06722f7c1911776064a2f6c1d103aa068a268c75b09a10b2e5b1823d027e064a164c2c9059606722f5c8b90aed05a60b18169147105ae0b58165147117a67998f35074e3c6c77e8f068b6f3dfc7c943279ee63d3c19345b39e563cf22d8c3231e3916967818f1c8b433c0c78b459f9db63bc22ceceaf1d8913267578eca897b132425e459b9c22389a2ccce111c59165e1538dfa8b2b379c6fd45919bce38020d7c1af1bad00ce0198db28b1f36646d944d9806636b225fcd991b5912b625685a51e5912b619185a11e310c8e191859f1e090c8e169859d1de50b4e14c84d91db90a6612d84bf1d8d096e12d829905a60c8c73c425b84b63ac214cc4a10532166c71f44a185e6166471442f38586165c70942c3854e16546fe42a7854e16446f442a7835e163c6ec41af80a612b46e1405380660bcc6d7403385860a9c6cd400f801e00340d78053070a00ca197c32f123a249419284a089c31ef40f784e087ff1d844f181b70e661c4c1ff45a9965e25022c9cb2f0ced12de5a188c489672d0c3114417968226f214bc417052d027620b809c889f164c22744af8b6212da101c2030b6d09361018d25049a12cc69e42c384060b0c2578d26896316a42584425884a16ca2f3c5a90b6517967cd8fac8bc73e647d645e19f363eaa2efcf991f5517767bc8f8a8bb73de47c445d99e8e0cda2ebcf251e7117567918f388ba73c9479b45d19e463cda2e7cef91e21173677d8f0e8b973b4477345c99da63b9a2e3ced31dd1171617e8eba84ab38cc12a45c39c6a09522e0ce071c3916fe7048e1e8b7b377c6f945bb9bc237d2005c00b1b9d16e60058dcc8b6f349416142038b6e080c67e45b799f23442151d00105450c867ff82a285cb400480242bf9ffe4012112c2251b6d0a561128db4801708940058db8844f0a546ce42258b6e0afc19082e5044e08946b245b7852a36822dac2951b3d0a8e80182a2879b3fd41e644b19fca12c22d9cfe3096113f67f084fc8b5f3f7c27e44259f7610922d4cfb90849133e7db84ce89733ed426744a79f62129a19bcf55066d0cae7a9832a88373d4420d84b91eb9106e20d8f688b4b3c542d0cf010b3f3bbc2ceced909b33b0c25fc25b1d590bf673f82fc85f339f417c42d59cf60b5225ece7705a5096e19184bd097e39d412d8e84897f12fc74944bd897a3a8212ace4504a90aa672182a8853b390414e44c99c7a0a62191c59b0646132471d84d91c9513262648e588b3738942ccce0f0b2f37e42cacde50b2337542c7cdbf095b36ac179c2a71b2d0b0e69d824c854f12cc25682f30586357469c82a6895b12b46c444b39a4612be67c8d0c84233234108434199160842151c341054612bc80742a38546405a1a0c341096612bc80644b385464052212c4251f9e12cc7e24425884a3f62267c4cf1f9a12cc7e144cf884a3f5a253c4a71f9612cc7e044a7884a3f5219bc33709723d8219bc41b1ed90cae19584b91ebd0cae20d8f6a864f0c9c25c8f5a864f106c7b342fd85fa0c9c12d8e8c864f12fc74d42fd897a3aa217cc2f905fa096c74542fd897e3a6217cc4bd1d4d0b5616a82f904b63a2217cc4bf1d2d0b5625e8ea485a70b4c16a825b1d0d0b5625f8e9485a712f4751425584aa))) (q (q (ReplayFast.packedGroup 6 0x1eac3a047eb86620ff43e047e99b2a163c5b18dc51b8e07646d384be8f830abc3e047e5964a00220ffcb6503fe114a3f1c41b0fc33cbc79884e71e261682092cb630bf204923efc2df08691ec655886a50ea61eba29dcb630f621c5c29d405980b22d823edc737156228e23eac25104a50876046821c8f9f22a42174125824a15e23a4c05b0e911f161f48b788f830f8c1ed47bf9f46133a35bce0b046238321b5cb6b06d22e7c1b545bf8b7e37dc70141418d6e050435a45dd8a4616b45b745db83ca159a19bc3370bb90b5619b85da853b0a7416a4295852a3722381c2251b95177638185dc85fb1c0c7c342f985f219b417e8ebc8f6f0be475c47a785f23ada195cf45065514461d38b6b08ae1f043df84d68a1b2ac42888b648a17142c5b48ac10a190906120887116c50c262148b69148228f455f8259061115d607685748f4b11cc3d34779802a1e92070c0e10ef1062e0ad818a8f2f03843cb462387fa0abc1ec40e382de188a06fc0e301bd0ab622282ac8c3f247423d89250da1110e221861e8dd31ba45b2464d8f9a193433185268f6b16b423784748b1f16d42c747ad81562de23d5cf4306551ea602d8b688aeb15d45b647a7834207fc39887cb0f351e962f886ae8f4717ec17445758c1a1c642ba479f96c617dc38a479b8e2614fa3ccc17f03591e5e06e892b117a1de23cac6db05e114ce58885328f2722dc33d81ac8f1f19e434881ac8d87037c0d043dd8bea0802082c40507b9037e06f80d90f961b0a081cb6102062e5408245d98bb2176a3c6ceab1d651e26194832d16f11df602981af086607646d340359ef63c247908f331e861df2017c02f006a0882382cf2f08371c1479f841a8efb0cac3818f850dbe1c1420d877d1e7d043e0878b6080bb011c02e82208f0f1ae45fe86ba8d4b1ecc35247858fb21f5c0d047839a6e34d40878b608dbf2db47bd8f811f2e17942f383cd0d9e103c2d786df09711dce02387728f032c3c299446d96ce11b43bfc5231852159a3becf2f0b4a0cd477e432d9daa0cb476b477988e6229c2bb43299dae0ca476a47759daa2f7476b45b38b660c9a3b9c05d043d15fe5b7852d17ca15fa126c5b51b5236c41268b648ed72d9c439885f0ad91da63b789f315090df65b488bf06f91d965b1819b172606623b0cb67056e303c297463f8f9a19bc31f4273955e09ca3aec0a10345012610e804904451d5e6fb84e90eab37fc70a47518b8a38bc2e582a9083a0be42e88eb70bb23b342ed8ee30bbe3bdc2f38f0b079a3c7c3678f33081e3d0c2d7832b0e9b12e4330c7030cc112a60e386d6868712a45b242ad868609a415686ae8e97386c6fb8dfe84132da41048bcf08691d2630887510e8f17dc10046fb8d3e1a040d642eb9c161bec70641f585da2f2417541f183e207d45bc4745812e152205bc0b5016e06723a1cf331f4e3d0c7ca832b0e831c0c7c2473f97920d9a39ec6590359187e0bd861e8e7710345b4472b80ae1052392c72516d91c9e431865d0d691c7e5b184df0e3d1c962ba8c130a6d1c8e4d9860d0e43000c1d881a28e3f010c0c941cb917a15da0e4cb6503922e540e5471d827e08f410e4137820200c407e411f823e059c09b46059d7e3b84271ceab0b390cce02184e305d107de6dd8dbd03de07dc0d14069843a01a4110428d86660a34302471596c61c6c54c85388e1f2dbc38a844b0e1e119238acb6f0ae615fc2ae81f906891c3e1a285f28da715cc1b146d1839e06b2325c5ad0a5d15660f28524885f2dac217855889df2db42778f970bca1b7c32546a789de1b443698ee51dee3b7c3534227868236a45b28b631b2a07641138db11b89199627786d10da61992386c4ef0c9512c627784b08bb31b442ec43278da61b4419344a789de129a20dc6d1083516d61a085b4897b19b425e425b868219b4108825b1d950b5633682d485e70d0410882f31c590be633682f88b8b19b42e2429586820a52384c341044d00ce1088341006508961a0822486470844336834106463c5a14cc3410cda084414c4597868208442cb42c38682084416142d384220d0433682d31de11366108834109b112861a0821109411c1e108834105e6389a0d7c341042206ba029c3410422014a086c34104220432153c34104220a9c70045bd801616f22ddc00b0b7516c61a0866d042216c22f3c4ef0bcd10962778424899f13bc26744b989de12e22eec6d30bb9176e36985da86571b4419543378da23d2419b47058da63dd2381c6d31eed1c06346868f03411bfe0ce82670dfb0a341c846eb95262a5c5bd445d96c611742fc87b30dd51bee41a883303591bde0d6860d116a28fa37ac7d70fb22d9443d873702d20684315811d04891bb64db85328af32d8c2bc86eb982611c2374c1c5177a0732197ced5065e3b5a373ca7714f6159a372ce0b046a38321d5c3ab07662de2371cab115191b8615a82bb03390ef61f383bc84072dac77f83a704051b7e22c8fa68dbb08441a08053086606bc28d8da88db70c6418d8b788db30d6c14183128daf2da419f8ee287470f9c1d146cd867e3b7a2dcc3cd0b5e103c36744558b5a2dba0c5c18b08a90eee1dd83d480170d042dc86d71b4e1b54366800a8daf0a5400546d583b2364a369cf6f13ea3dc21a0cd59029a356a108c6d3042217ec1a046d396c60d0402282108da3) (ReplayFast.packedGroup 6 0x67c09c851f06aa1f643eb82630aa6016c12c8b2b11350f165b283c5027e147c1aa855304c6096424589dd16561f6a336cb2904e50f165b28767098613043ee863b0aa20604262863503ca12ec263850d1082051c1e2824110ce20dc0cc88f50d9206b21e2c1e50976131431a84c70fba130426186b50bf60ba41f483c5047219b42fb878491eb048c096858091e31be412b48d183ca223c35a81471085226e5488a051485210e5b685fb0252226c0d6860d0f22210a462c72f0851226e174819507d2074c1e2cb6f05d20f1429685530aca031c052463b96de0cf431d488f832e17ec46286b888d7223c1ed4045808a11aa449c4f109fe0fda440cf27075a3ca243cc1230d65219646881a0902f24740d642118b6608443d6c3a71df9086e12c8a3f1832086a3bec819102e19d448d81ac8e3f3c6c3d58f2f0e82106c7ca8f811f4e3e442128fa3079a133c34487038b5e103a367c0a30f8a0bc2051c0ab0145029617482ed014a1eb2051c7c516f2028c1ed466d83261c7c44045cd8482159a2a3c89310f10d361a6889b0b9912b644d86ce805b0d3444d802c8683226c2a34327912621943be4035913600d2108c34d10ca224c38183270cda08441a084ad1e7909561a6889b04a91b7e44d86de89df226c27746a7869a226c35346dd9126219436e466591361992386c89b0e19167e1a6859e84b7224c432870304b50bce432889305e5173e1a685ce883b0d3420e403390ca00ca191c34d10ca224c38183228b2f219444985968587219444982c285a721941a6889305a5136643284d88943219444984a08e0f21944498706835f219444981ae80a72194029410d90ca0432219c89308650a9e4498865054d16f644985bc8017224c0058ddf1be916c61a6889310ca1c0c2d843cd91360f32207c89b081d23be1a68ef491db224c6ee48e19126376a46ec34d1ded0fde3e28b7907ee0f6a46bc8bb01c1235611c81d30331232646482f0918f218c28e88c7032d234e2928a810ad9234621c87351471233e59489dd117e290a466cb61080a0f42465c3d317520f6a464c3f311011cb63968a4d108d1e563e287948c93205c32448c78bf623161f982e891872ca43ed400f8076030c0074051807601445b048c18076014245cc51f07a122ce20084188c6b0fac31a429991260d3443282990b3e227416945b9913610942dc48af912621946f18df705e501b65b181450eca01b411147e391363dec2d28f350f561d043f186de915b001c5bc48ab9c2e378c2ca48a595321d6c54348a39126219426c84330daa06ba450c22d16f1227e2cc829c804f017c013875c913b3afc3ba8ec091373fbc5958ff08b77224c6ee85ba8e5738143a542358e562da2118c2350462068a44cc2bd03ca0f442008b60912f163459587da912b16b42b3476d8eda05d45b248939ba2374c3eec7dd16cd224676a831f1dad216e5b583db07da216a3f8cf911e5e1fc2427c865109d21d61f58874911f0bec178488d80820c740fa488b88022d823a6cf330e9922263a08f94910f2db45258536910b166c25e45fb8bf601145b14881808a1ad243ecb6d14961c9243cc8650a362d8c0fb87830ef91d566f5875490ef101405c83d490eb10143d4c0b907b1152e3d4854a90e321940738d211a6a014a434c84f10cb33d40f28cf690bb1e9c766485b8cba11f23a6c7ab0e9921661f3885781720f5a42ac7d10fa60682429c737156205fa115c35b04561b6a428c5ab0fd5213e0868d2090972ac44ee8a8a8a7f1dbc29f4847947e30d45204179829a117a0bbc17902ee0d52421c71708fd210635d86b90f0e011412081928f8b0f843e245e5876226b42f2452196ce218c29048359daa11ec76b41c79dc6071c76a8ed710463acc48e82eb10670a7470a8e2a90633b54417c61f1dad1b1e19a86c68fe3106c7c046c787021b1c1cb809503450aa639b8a44853b1c0c14e42558e0616fc70282551c32171471785cb055210743d385d11d9a176477185df1dee1fc438644bd8e0612f23a8c7030551170e38185c28da31c0c12a42998e060a62169c70305a50da65b581a3070209bc1b445e58da2068a2b4c27d04c5151e7c682fd1f2a13bc2f28f810e1a3df422c8fa689130cf41f1848880a3030c02885468ac7158c2b481d68cc304e41af8386805b1c0c6f885bf1c0609543428750805700ac016839080730e6c01c83908b9b3acc76784a90b8e3bdc2e68f0b0ba23c7c2ec8f330bbe1eac330870c89533b3c254482d93d21e6a03cc1fb06a2025c03c46cf9e0e3c842eb85d90bbe179c1e686cf081e16bc25c8fa71f2a1d043d5882b9e6617a4414c4e71e251a1670c874b09d21a122aec5ad06921572412cb650e5a1ee42bd47c79b761f1c6de48239daa249476b41e38ad6078a40fca39187e28ea1bbc37716d520762fb81a08e7b00140d643778e7a0dda3e7cb6b132a1f3a40dc60d116e290a40acb690a12015c298480d8e6a14fa405c50d09762a32276c4ed16da2a645b147039c72090471b42258e0608942be8db0844b08946e4457d9b7636f46d48bc11b4d0d36776834d1dd514362868aaf16d1137643d8b6687cb15f41f284dd03c520063b387608fff2d8c43087148ffb2da402b84050a61075e0eb81d316f1149e32985268ff70af41e947f9951e307c54247f19e163e9c78f8f951e66)) (q (ReplayFast.packedGroup 6 0x18a446a820d1c1511a65b08e2103b236a414a85bb11da3484086824d11c237c42df86d1098613046fb8e030d0a38bc3a882f90172342c2868b6d13ba093c246850116d22cac30183e5094a228c6f68dff16ce030c060827d1d7e3e347ee8b6f08b202bc0f28f7b097613142e6856710c6219c6f18d9508d2165438386e91c2e12f4715829d0f6e3ad476684a91d92171c46e86050b9e23bc78685d3091607e40ce8263071a3c4c78f8f3305aa177c79d88cb07be0f8c77e448b9d6a12a446e8ebf1d9218144778f0d16da27745b4824f1656180c3748f8d1fba11647bd863b1dfa3c1c7908f3305aa177c79d83df1e2609ce139838d0e72098c24543e581de03dc3644193852a16ec4768df10b7e170c75f81e51c421494717824110c6219c3a88de31b2a11a417c8deb097e1ba46ff84330b2a385c715829d0f6e3b342e3841d0ba217642ef83df097a166c3838e0b1a160834068819287bf3afc75a84a91d9223743028f0b0c6909f60ec8da9052a23b42dd850116d213c426184c1049e12347c680c71fba2dbc5b6845913ba02bc0f28f7b09761314263850d15022a0c5358b611a4202e45d48b67021a3884685875b049a365447084bf1be210cc2df8ded0da21cac717875105f21e3c78985871bee2cac3018dff04fa3cec1ed87bd03f2147c0008263040e086c1bc865314963c9c25285971c2e0f7c41c887f0f7e223c587845a87bf36540ec862d0e423bf44aa895107ca0f7c41b47bd96da2da41278b2b0c0607943b58df716de161c6ca80b91a162d9c0ec8f8d1fba11647bd852d0c7604e4237856b1dfa292c25285971c2e1ef441c887f0f7e1bb4205894f03b620da3decd9503b218b43e1872084fb14345b689dd09861304127848d0a022da426281e5015e2dbc5418b670f1e2cac3018a811bee3c4c3ad8d950172342c0ec8f8d1fba11647bd84bb06ee081c29386630d9203bc00184a50b2e385c4208bc303f2147c131827d04b20de451c8f27100618b43de84691dfa068c04583e30a0921062868b6d13ba130c260824f091a14045b484c503ca02bc5418b670f1e2cac3018377040e149c33186c901de12943298a811bee3c4c3ad8d95017229ac0ec8f8d1fba11647bd84bb098e14b431d846f1dfa04e43df862d0f861ef241bc17911aa2de23e1c4690dd11efe41c887f0dda116c44747bd8172342c0f28f3b0e4104e623f8a411486053439c8259027221023c7c76f0ee21e5c1b782070cde149a390cebf1c4215b47158863053a378c3db87071d9a12f42e38eb5083a12a476485d111ba18142ec8f0b11de177c78f8f070bd23c6c3d58f2f0e82106c7ca8f811f4e3e443df85b88dd33c9c79486950e42115a301c0ed01ea1b2225bcb6d1152221a1bbc8a7117615da149c59503ee10ca118c72d02931f3c1bb4131914e1182097c7bd0f8606b2057c7dd0982130c057846f0afd01b6120886700d902be5b380af16ca1d9c5b684c309822dbc0988357046227743ee855302922cac61487db025e18ba0a4c0af16ca2db426184c116de04c41ab823113ba1f742a9813b16561f6c42982591306059414984b7127e24ea097c8bb106d02be5b38b6d098613045b7813106ae08c409787dd0982130c5b783570a5a15ac2808b6913ba154c057813b098a143432c8b2b0fae1b2402d878f00b218243018b610f0a224c0b581d3048e1ba2097ce21098613043ee863b0a022db42628b6f02620d5c118855302923c4c09783f311962d82097cb6916de0d5c3ee8553165637dc3e48de30c763bf40ec8b6d13ba3e347ee850d108604ec5b487d700b60794097878f02422d8405c86ba90871b2407a80f70d02129422b8b611a4202e4685883d037a1f6c30e825910811ba639c86e89083098c28f483d821a16f475f8b6d08b23dec6d4829511da37bc2df8e030da23864717875105f2093445188e11bda16442ca8e150b3638ac25e829d1d6a1edc2548ecf1d9223742e386050b9e3c2c47785d11e3e3c1c2f48f1b05aa3cbc2ef832b0e823e547d38425079a1a2420785af099e3e8c7c88f811e76106a3c7c7d702761f740f283dd000205ac39c8b610917187428f41498a022da44ee813b06ae079425d84c5098614344958c39165a22fc13982071486052402d8b610172232c1f9847d140a2a4459d8b37107e116c44742318fba154c2c68b6e82632dbc1a481308303382c1188e0c82632d9c26187dd0982154c5b681810cb204c424589dd16ca14343b38b65165630a4429878e89172dbc3ee84c109860d2424548378c221e12098c4c30982060432c813116de07945b684bb098a131c28686c10a022da41a48b6713ba1f742a987d71656016c364835d01ba1c7a1aec8d70f0904be5b4805b025e048c1ee88bb06b91c7e30183dd840e0f740d046c98c1a290c21488b50e5e06b231acf1f11de3ccc783871e89172dbc2c68552878b04fc09c419f8692093a0c0c4c516ce2dbc2618b61175206041f9834907b5060606184c309821f7431d84c516de2db423088a7078a130c26087dd0c76154423081810186131431a8b6f16da12ec263850d0d8214045b489dd033e04fc28f835504c6154c12c88d1107e20f43ec87d71656016c44d419f96da12ec26084c5098e130c36089dd0a022da4061863516de1f740f2850d1082051c42186b50482219c41f883d0332) (ReplayFast.packedGroup 6 0x1d9c12280591bee3cec7898faf1d560cfc15787a70b96221c7668ee311ba173c3f984550fd63f7477e8f0b1e3e175c7c68f1316da3dec22c86a70bb2177c764870d1d663e9c14e8f951c561d043d688388fe71b9c7108b6510f61d9c7d78a850ec21f2437a87f31bc63f747068deb1bfe3854715829d0d0623bc27e48ab9e4e3ca434a85e48f5b1eac2198f330d2a07da27ecf8d16da3dec22c87ac894f129c27e840e91471674418859e91373ad476445e593661792449cf1b111f3b7c4778f0681a30344477488796d20a0418b83108f6710cc3d948538302210e00286fa90831c1c2cd84e91bc504be6dd8dbd03ee06ec097483d9e26380c3428e2f0ea21e9c6ff8e150b923b347158ee3053a237475985cf1d921a9a41ccded0f6120de3a1870c90031f743e1cb670f7f21ec40047bd800a12920ccc19916c91ece14e8ded1c561ec66fb87571bfe22aa3d6cf131e1a1e523d1ce2b05390aae0d1835b05551e6e2198ded1bfd01f603e85488f33010418e82ec8f2b3c7c2eb85e90bb21e4e3d585df0f1f1d047ca8fa7097216e208cc11916f1029e17b839b0162029a3b1c1fb0a8206741d5c28704c5029e0538b7881270eac04983988163161c058839a85df0abc3e286db05dd1d262c3856508e91cce15787948e5300e41ad472193ba3064592870a847f096418841e3847e078a388c68311dd0bc61788b9305dd1c2e54b86eb08162c6452046f18b0e00e2377c6910f311b9e4ee8b6c8d73030404b80fc8cbf177c3a0865f0e19051e32c8463028e140c0af86b88d8309641c846bf9f3a293c7cf46a39e123c6c3f087ad1e5d19de39a879a8c4f0254081453f8e161ca429f460183f218722bfc4b30c01157658b8a428a7716742cf44c796522d943c987da898b0fac17444c19152289a012c4c5098600940f28b6f11662d821c1c733070512ee0a6866a891b04b4359437780b60dda13bced504ee3b5a210c8b10d4504e61a483eb0c4d00960128b63084204e211dc8cb16c1086e069874882732dbc0128b63098212ec26284c70986143409c87dd178607e446986e716ce21fc3ad887b16c2159c5b28a7f14ce1b042808b6916da2cdc5b1875b0692157445988cb165602e428f83f30c060f9400082630e421d8c10d413996de00945b184c1098a130c286863b0afe0d242378b6d0aa62a644ee8b2b0b1a12dc11d853b09862dbc1a484c50f4614045b48b6f098613041a485530b1a2cac5b689dd004a2d8c262850d0cee143426184c116da2dbc1a489dd0aa61634595802516c62a642bf846f0c7612ec26284c70cb22d9c3ad848d0d7e03540a0888f0bee1bbc378814716c211f409c88a7148e29243c285590ace21fc59b8b7a8d7f232c5b046778d9217e433b875b16cd19de2bc812d032e19dc26a453b96ca1d4c39b853b08ba05ac0d68b611166232c05c84dd16ce10c43c285f70f6108ee0128b63153212ec26284c30f66131426187a30a022da40128b63153212ec262850d0d7e1b243c7866b04761c44329805b06ee1c823d9cb650ea614ec22e81ad0d7e0fcc4658b608f630fcc0a047a387e6232c5b0478f8eb62d9a35fc65908c6051c35f84370f4512ae3ec84aa8d2706ec306423b8d262d8a0a5cb63149a1c5c423814b04751a4e2fc86930d7d1d8e0d6845b0cb2223a390cb63024a17e433582010af21c4409681a10ca61afa238cb630f6617e423846cd98320f92365ce211109064e6d3819316c91a6e09486b8885f281421743ff8cba2c4c1ff8461114e1c02341cec116d23aac19f869a8c671a3c31987008c6b22cc5b0463386de09ca316c7630e6220b22f5c8bf118515ae02d827c895719bc2934025804a2dbc26284c3091b22cc5b0448b85be0652234c2410a49064e26c819287bf0dd432c8462878b1f5c3ec805b0f0a11cc139437987e60f5213ec8a713ce17aa139c8a70bd50096012834916dd0116178804505d9093634a81a303b73c9c1d88f28815f07e41e2402596ce00945b284c30982093c2468b6d13ba02bc286876716561cdc26e867903330554255817f0d06201a0c9c4330d960c9a068cec116d23ad476486cc804b130c260824f091a2db44ee80af03ca12ec26284c70a1a14045b4819303522cac3ed873709ba0f9412c88bb101e201c131813d0d9218243d8819501a22d9c26384bb032a009428687670f5e04ac0968197048206640a6813f0a7e067415b81b314fe18ca0c9c5011d7e2da40ec84c30982093c2468f8d1fba2dbc5b689dd03ca12ec262850d1b520a542dd88ed16c2348406080b901862d9c0868e211a1609344708df10b7e1b446fb8b2b0c060f9470184a50d0a228c7178ded0ea237fc17c846916762cdc79d88cb07e6064c0fc819d0002098c12c838d04360de4789845b1e4e14746f185951c2e38ac14e87b71d9a171c0ed8b6d08b23dec4338d950e0e12f475a84a911ba173c2e885d90bbe0f7c1f18efc83b7223c0cb86530cb221942fa86c88327130c2628b6116ce11a446583f31e76299c59b8b3b09823484086824d11c207646d4829511da37c46fb8e030d0a14345b689dd049e12342808b691656180c1f284a516de161c05c8d0b1c4209f42788f8d018e3f7422c80af03ca3dec25d84c70a5a18ec09c856b1dfa291c22d851d1bc609cc789819310e620ec20584d7111e076c32c8b79107a)))) (q (q (ReplayFast.packedGroup 6 0x38342cd40079f5e3e3479d835d1d560d247bd8b6d08b21fac77e8b671b2a1c2411285bb11da342c43487e911c237c42df8df71c061a142e185c5014e0c1c1fe806316c61b9c182841907b611a41cd81d9072219942198ded0f6238c43a887a702b600e428784f70a1a001c053830707fa0d246858f3b16ce018c1ae8b630dce0c1420c83db0fd63bf42348391013200ac1cd803916da0fcc0f282ff0a1e13dc755850d016613b43cc82ed007609540a68145027e068c0ce83b10002118c3298377150a236c02d8785101909564688749075e1f740d1852708ce0ddc2e6415b9fba3c4c1da8f291c42056a003cb3b18462cdc5b68fdd07e63bf422c8f7b16c61b9c7558f8d1e263ebc3e288d1000e05340a282551526135c1a6829d1c4238aa12acb6d151611fc47488fb0816116c12a46659a1621c45b044699d56365438482250b7623b443487e911c237c42df8df71c061a142e185c516da3f743ba84591ef62d8c0ec8f8d1e2614347d78b2b0d9e06e47108da91c5e12fc3a884330f4e37b43d885c91c56107414e8eb3069a12a47938f2911ba26cc33288ef1a4211a2367c50d16da2cac30183e5094a2d8c27b850f0b0e3aac6ca8709044a16ec47688690fd223846f885bf1bee380c34285c30b8a3f7422c8f7b1f1a3c4c7d788d1028a1ba47108e2f0ea21e9c1a6829d1c5620e41938d2084ab1c8c2a740b386922d8c0ec88690fd223846ca850d151a388433140a79fba0d245b482af06ba0ff41ed83e900c62e6444387eb1dfa106419f850f09ee3b045b186e71d563cec6ca8709044a16ec47688690fd223846f885bf1bee380c34285c30b8a172c20e80a716d20cfc7608eab1b2a1c2411285bb11da1fa44708df10b7e37dc70186850b8617142e5841d16da11647bd83e107d20ff45cc82af110e143c27b8b6303b23e347898faf0b0e1f140eb823901661fa44708d950e1208944768df11bee380c342833f16c6076412c88971b5212fc219884081670c4418e82dd05be06040ca8191037205147108da9049a1eb412a40a791ae0a1c01c839b062217b41ad82dd05be05140ca8191035608e436780a70165235e5b181d910d21fa44708d9511ae0d243a481f90a3e2d8246bc8d7086612fc5b08da90a3e06e409f88d091af3654384822511da37c46fb8e030d0a2102059c0b302d923461f083e916c61f140eb82390ec921066f68b6d08b23dec7558f8d1e263ebc3d88e311fba1d443d38ecd0d4e3b24759829d1c4238aa3d6c4bf09fb10cc6f6435d86ba2dba13cc25904f10d765b186e700c607645b38d0b06ba3aac71088690fd223846ca8709044a23b46f88df71c061a1471787510f4e16ec2df86d10b8a0d2422a8f3b1f1a3c4c5b1850d1f5e2db47bd84591fba198c5468a85152e2a4c15e88d911b61e1446987611b5221cc43f84bf16c2135c21984011bda1ec4715829d1d6612a476788dd0b8e173c27e85d111de17642ef85e7079a0b94151840f0b5e12e47d38f950e821eac7998f1f1e163bf41f182f107b20bfc0f28ebf112a3b244318edf0c0a378c76b8823097a165448e86fb0b35198e5b68fdd0e1208944768df11bee380c3428e2f0ea21e9c2dd85bf0da21714434850d1f5e1d9c6d484bf086637b43d88e2b053a3acc2548ecf11ba171c2e784fd11de0ddc34687d90a4e198c5b08d21013210042348b2b18320e4412c8307147e3afc3068ec910463b7a234c3e50c061294364859710463b7c264884109790dde3b78377040d0d767558e2110d21fa44708d950e1208944768df11bee380c3428e2f0ea21e9c2dd85bf0da217145b1845500c607645b38f3b16d23b0419f8ecd0b963b8c46e85cf06ba365438482250b7623b46f885bf1c421b4475585c51d822da419f85cb1bee380c3428e2f0ea21e9c7668ee311ba173c1fe82af1732221c37384551f5e06e43b386e310f613b43b0860b0f9206046f18fdd1bd637fc70a8e2b053a1a0c47784fc86bb36a425f84331bda1ec4715829d0d0623bc187cfaf09fa3f720c4c41b0681056e3d1834c828f10cc2ca406390d236546d384bf16ce1c2411285bb11da1fa44708df10b7e2d8c2868df71c061a142e1815b1c4238bc3a882f9061e115459b8b3b06ba14345b2876716c221ec12286111fba23ac5b783490e6e15ec33c8df71e763aac373838903ca03045b681891d7e018c46b8f7a80c70d241c481e50e6e225c51f824f00c61b841ed83f3028d0d7628687ac82b72d9c5b2850d11a221ec3b382450c22234c7ee8b3b166e11545b084011a422dbc1a487370af619e46fb8f3b1a162d8c75586e7071207945b681891d7e3dec22c8d950e1208942dd88ed10d21fa44708df10b7e380c34285c31c4238bc3a882f91f1a2d8c7d788d7147e056c52584a50df60c9c6f6883d1dae0cbc473814503de0d74234414787c6051a187cb6510f61d9c3b087d70fb21eb4373830e91d710045b0446988d21d9246bc4591c423e347d788f7116a23ac37d8ed7107a0d746f5852510c6378a0a3ca47028d062628682ff060a23fc48187eb05e22a2c51f83f30312051e0a3860c91a721ec3b387610fae1f6421c830e91a3365438482250b7623b443487e911c237c42df8df71c061a142e18e211c5e1d4417c850d1b4e12fc3d68b628fe720e470a84330dca07da3d6cb6907fa3b047108b6510f6) (q (ReplayFast.packedGroup 6 0x434690407b80f6001c5b482af16d20d24355407b96c61b9c00380430a1a16b403d876d150a2a3415e84ed098901ee0628b630dce001c0218b6916ce08f428680a709ee02cc03d82bd06020bd4181807309da119c16581950c160b9c1af838503a60fd41f78b790126031c05883af055501ee0598b69017a001c5b380a701662da45cc80c516c6010c11e834907d60ff42d182f1110e0bdc18c80c70336051409f835b00f602b2064cdf7005902f60fc85450ec501ee05e807a818f17b437881d681672da4159800716ce029c5cc803716c502b64438b6916c606741af83ab050e14d418880390bda0d6c0a2819a814f16b45b186e7008614345b287670dc62a1427682bd098902962b98efc813b3c9c794824d076a0eb40f8409b812e0e42042ce2b053a3aca039ca8b18462a3a003c00716dd0196200851f0711018e3d58f2f0311001e0038ebf16da11647bd80a716c61b9c1a48eab06ba018c0ec8f3b1b2a1c2411285bb11da21a43f488e11be216fc7c68faf1bee380c7ee86850b86171403982b500ca05bc0dc8e210dc236a471781fb097e1d4421987a71bda1ec4715829d07623bf4042866316c1019615d82b51d56365438482250b7623b468588690fd223846f885bf1bee380c34285c30b8a2db47ee84591ef60d2479d8f8d16c63ebc05987510f4e026c15d83490ae601947558d950e1208942dd88ed1a1621a43f488e11be216fc6fb8e030d0a170c2e280b30ea21e9c76685c7056a3f7422c834916c63cec7c68f130a1a3ebc59583e50c0612945b084010712388428f813f059e3b8c46e85cf0d4e3b24759829d1c5620e41938d2080cb093c2f9806508e9026e77e83b1053a026c7d78f8d1e763dec5b684591fba3aac6ca8709044a16ec47688690fd223846f885bf1bee380c34285c30b8a02cc3a887a707620a745b1850d16560f9430184a51c4238ac41c83271a41026e1278b6108020e2471080c10a3e18d47158065027e11d43b2820b04260b42039ceab1b2a1c2411285bb11da21a43f488e11be216fc6fb8e030d0a170c2e28b6d1fba001c75f84591ef6029c1a4835d16c6018c0ec8f3b1f1a3ebc03981b91c4236a471784bf0ea210cc3d38ded0f6238ac14e83b11dfa0f8c4658b6080e714345b3835d014e2db412b8eab1b2a1c2411285bb11da21a43f488e11be216fc6fb8e030d0a170c2e28fdd000e3afc22c8f7b16c61b9c1a4806303b23cec7c68faf01661d443d38ecd0b8e01cc06480c708320f6c1f983e31dfa10741d8829d013605340a281fd043e382c076872f149a28fc23f825909da0e4401c839b0c1619942f2843308c637b43d8865d08d1026e7d78f8d1ef62db422c8fdd1d56365438482250b7623b468588690fd223846f885bf1bee380c34285c30b8a02cc3a887a707620a7476685c7083a0d245b181d90a1a388431a8765044209046118e2b107210cc25f86651b520e440de887b0e6e09642ac8a3f0fba29345278475043e082c0b640739d56365438482250b7623b443487e911c237c42df8df71c061a142e185c500c602cc3a887a7000e3afc76685c706ba029c5b682571fba11647bd8f3b1f1a3c4c5b18faf00e6032c06680cf065a02a405680ab014a3b8c30582f111ba0f8c2e78efd01363c2c0a28f1f049a173204dceab1b2a1c2411285bb11da21a43f488e11be216fc70186850b8617142e5841d16c61d941208e21119238bc32e87511bc61e9c6f58ecd04aa20f2039c35d06921b3c5b68fdd000e3afc7bd80a70dce0d740318f3b0a1a3ebc03983e31dfa3aac6ca8709044a16ec4768d0b10d21fa44708df10b7e37dc70186850b86171422c8f8d16c6161c59583e50c06129405987510f4e3b342e3841d043e051435b88d1065a388441e8ded1a420c9a039cb6d0692093c1f18efd1d56365443487e911c211647bd8b6303b23e342868faf0a26146428b809d089e026c3a481f9089a01cc0ad840116c1026e1a4824f07c20fa45b181d70f8a234411c813f089a005403981fd013610045b0409b869210641c880390136091c10646cf91962d82331c51f0e890b467058de30ea90b3e5b18ed5065e0b3c16881d10a850ec676685c7083a3aac7898eb3069a3b247938f290d4e26cc1d88ed48c6b365438482250b7623b43f488e11be216fc6fb8e030d0a170c2e28b6303b23c4c0ea81a903a236a412684bf0f660d322e6c5d71e6617643d5865e88d3378c2ca859887633b342e3841d1d563c4c759834d1d921a5441786a684af079431a42558d6e1a7c10f42219d562d8c0ec88690fd223846ca876508da3884331415b8e1208944768df11bee380c34283491c4238bc3a887a70b7616fc2e185c51e7610641c8839b0cca056c2198838841b039c12b41fd83fa083423a421f9e260cbc3748ee30ba223742ec8f0b0bbe3c7c41b40b390d21fa44708d950e1208944768df11bee380c3428e211c5d00ae10f8bb10441001e1a480a7060a0d741fe83db07c20fa43f58efd08321dd418380630a1e13dc5b684591ef62d8c3738eab03b23cec6ca8709044a16ec4768d0b10d21fa44708df10b7e3e347898faf1bee380c7ee86850b8617142348391073619942198ded0f6238c43a887a70b9210740ad87c503ae08e400381b1037238846d48e2b053a3acc76786a7099212f45b080e71a6a095c690822d0b2e) (ReplayFast.packedGroup 6 0xdd4306865912e504a6393851d025208c233bc2af0ced15c61ba860d0ae206b2118cb13046109b619e826c8d232c4c3e742f385e60a72234cb67000e1434373846888f71f2423d446996ca1d9c43d867b0cce17cc39b8b2908d21bbc3eb86f50f0a19a432c8701150a03ec404883f02861af2174c50d150a181415e82e88cef0cf41f1846a8a2b3c8428a8f068ce71a4426346359f1a2db47bd84590cbd157e4cc855e8c3f10cc2c846159f1a11642ef8f7b0f1d181e19e87c08c0b13b4405860193ba2db22f9cb29117a27c43ed45e592ee25e440f4571916e22a42b845cd91ba19cc3d5459f910222b426b459b844e23822adc25900711526264807a8a8f3b84477452f90c614ba2a2c24b0a5d14d64da851c805300a41cd45278662145e1f183d88a2b1fac77e4505850a0e52270c2910e51131669b81151a6912d65b48f1311221a9a169c2d30b3e34dc69a87831daa3b5c379861e817b103405e411990c61c0444a406b83aa01aa08bcd35022e046223ac4750ad912be32487f70fea05fa23dc863055611d6611852488d32d943b3887b0e6e0662089c1a1022607fa1d6c3ad0979066e0cd8b1316d9066e0cd814d08bd113e52588b51485113630a847e883f10043d443f581f203bc07b86f687df100442b43e585fa3e521dbc1e511160e2213fc05904fd0ece76a89211dad04be48e8325097a04bc1d6c1470b350e463e586768193342c6ca80c9086600142a3438b9d562da4760833f0a750e1676a8ed71046205a1bbc69b0d690d766ca8b6316ca36a40ec80b286a323bc3ba860486673b2403d432b819e2db2187c0b916c1026e200809a86071b442e2883c86033c9c79482d1875a0ed45bc419f96de16340cf4051839e068a003c00700a22dbc2c685ad0692120c12742b38802088210fc51f1165084e717875083632d8c04e8607049906266f6883c80a301445b740e19f3a293c7cf4051843e2d9c2868b63000e2db402880cf0ee21db40c48bb90b1a2d84109800101c2096405e81b111820884300819c84271dbc3b68bb9040e1c040d981b104250aae3e488630ad9095e1db85e4843f10045b041b197720aec37082210c010146028840116c10146003818916c60af4028816f02e206c40da834916c21ae411082aa80a3087c5b182bd000e06242848b6916ce236c46c8b6d06922ee428687850ec221cc43f8b61118208842ff80a7118218740ce851f00a2025c2a481c307b207f42ad808f07da095c23141e38b460fa40f142ab8bfe067212bc9ab13621baa110c58d090202f42f8421f96c60af400381890a122da45b388d917721db43b782070e02084e0d9858d0fb22d8429388c1013217c430086fe83132db45b3850d16ca1d9c067821f1b2a2d8c0c4850d000e2db45b38b650ece033c15e88690fd223846d384bf05220cfc1fe87991ef60d242c680391d56365438482250b7623b46f885bf1c421b442e28b65057a1d9c7898b631f5e37dc43d8e030ec23cec34287c90fae1f647178de300b63f743a88deb1d82199c3d38dff0b96016476688871dc606040fb87f311ba10cc71585cf0b2a0a742cd8683097a23bc2ce8f0d0b3e3c7c35185d70bd2106c19585d90425087e5b488d911b608345b2421385fa1b7a106c87b0f0a1d820f8c043098906265b7850d16c606243b684ed0dce2a320c4c4ed16ce1434106834903122d8c5b684ed16ce001c28688d911b60af40fe81f103f220045b28051088a17fa0f8c50d16ce2d8c0c488d911b60af41a48007090617fc0f8420d8dce01ca105c40107b107c62768b6d03fa1e140f88b6501c601420fec20708e62a32028c1b300a206720f8c76710f61d820dec58d033a0d7c37e4189800e13b45b3850d16d214245b287670dce2a32014c03900521d720adcdc511c100b601682e8819f2a246208a84819b1a1c37d40cb8dc217fa064cd0b1b2a2d8c21983270cfa129205ec351013502c62b9841e815b13846de4093857a131203dcedf11dd001e0038b6e805b0bd41734007800e00b41a483eb00f602e45b0407b91d60f5a016cb630dce001c021850d0b5a00b43b68a85019a2a32016c5ad16c61b9c003804300f62d9c28680cb0b5a2d8c3738007008601ec5b3823d0a1a0af41f582e905e213b417f8a8d16da3afc3b38b651b52089c47080931d5601ec7108d950e1208942dd88ed16ce14342d68b630dce0af4003804307d60ba42768a8d0ece089c4708df10b7e1b442e28b6d1b522d940ec80bd1c5e1d443d382f105fe3afc76685c7066603142898515095e11647bd85a31e763e347898faf03aa07440e9824d005a15cc2b28efd0f123f74064402d849a2db422c8f7b1c42168c2d68eab1f1a3c4c7d780ad1dfa02c42d68f1311da16ec2c38fdd005902c620e80b10ba23b8c2ec88dd0bbe3c2c78f8f330f561d047ca8fa7097216e47ee4093833605340a2847f149a0cbc7558e211b2a2d8c0ec8f3b0b5a1c2411285bb11da37c42df86d10b8a02f471787510f4e3b342e38ee311ba173c187809311de12fc76f84331d9237b4759829d0f6238aa065c073150a13b406540cd857a13b426240cb85962db41bb81b30dc2131205ec709044a23b46f8872b1bda024c059c4bf086502c65b68ed7065e1e2423d8325149a08cc1d984b5071500b66fb8789005902b60468504814f07e40fd819c8127))) (q (q (ReplayFast.packedGroup 6 0x21ec594867285bf0cf41f38646859702e45b042a79e3e0b7a0b4c45b0a9e102a016c02d0dcd0586380812307b900b60168b6e805f0aec0b4402d82c22d9c003802d005e16b4165829d0c662db2017c16116ce1a34003850d054e00bc5b642e986920192165cb6103ca0af445942a7800e00b45b381610d1a016c14ec7350cd9082e1a4820a84632d8c0b782ca844f19bc321416182c22db2048c0c100fb024403e416196ce001c016850d044e2d9c003802d117e143446d88d902c1089e118850d00e62cec1134231895600ba113ca9715261e5c45f8b290cda233c25581610c061cd45248a03140a116c38f86c904620dd432c86690ac207064da882116f506fe4db878082c32ca40df412982e205bc0ce405d8e0e12f2016c02d16d22d8401bc2af07d621d45f38876805f2a143cb8206805b2db402e8b69055e00b45b3800716c614343cb802f03ca1c045b081b70ed210142d6838902d20d52017c50d16ce0174039800709da3b045b4833f1d56365438482250b7623b4017822711c237c42df886906ba37b439585c30b8a172c01684f70a1e2d8c7d781611bc6078c2c8822d1c2a38c43a887a71d9a3b8c46e85cf006e16b433b8efd1fba11647c684e702523dea01bc50d00ba001c3cb8037150905a60b888c082c3001c5b38fdd0a1a017403984ed16d20abc4638863152e1e5c22c8ec1067e3aac6ca8709044a16ec476802f044e23846f885bf1a1621a41ae8ded0e56170c2e285cb1b522d8c01681d91f1a139c7d787c909d218fc1038895150a2cec33b845b1dfa1a44423841d0e5e129469082a71c2a04a47bd405d96da11645b3805d1a423b045b4833f1d56365438482250b7623b4017822711c237c42df8d0b10d20d746f6872b0b8617142e581611bc620e471887510f4e3b3477188dd0b9e00b427b850f1b522d8c0ec8f8d000e139c2868faf1fba05a45268a4b094a0de416184550b46070411682e882d32ca44238a430e6a22f4380405d96da3b045b4833f1d56365438482250b7623b4017822711c237c42df8d0b10d20d746f6872b0b8617142e58161107238c43a887a71d9a3b8c46e85cf005a36a45b181d916ce001c273850d1f5e2ca402e8b37167616b469083791a6e116c4238a430e5e0dea02ec50d000e2d9c016802f1b522da428784f71a1621a41ae8161044e23846f68de310720cfc7608eab1b2a1c2411288ed1be21cac71887510f4e3b3477188dd0b7616fc2e185c50b96173c0b48f3b1fba2ca422c8b6303b23e342738faf0c0a078c1168d2105d2211c521872f116e129445782c3053a1a0c4778f0d0476174c79987ab066e177c2f383cd00ba103c2d784b91f4e3e5417e841b1e5e37dc177437b916e12921bccf3b1fba2da4457829d0d0623bc78685150ba63ccc3d583370c690bbe5b4833f1d823aac25084bd07163c2471085b085d311647c68a4d14963dec25282c305d105a67ee84ab165211646f18b691a162d8c0ec8f8d09ce36547d78c23040e22f40b48a430e5e292c2528d21058607040f1822d05d23dea11fc86b10be102a116ce0b1c1a08dc116873283832da42758b931ef60ba47058e0d046e08b4177416196ce05840e0823f16d90bde1258760847f2da415781e516c21014234869b0cba2c4c23088a707221c020e0c1c116d904a679d8b69067e3b047558e310ea21e9c7668ee311ba3c2c2e985d90bbe1c347d38f950e821eac799851511de04a434141c182c22da40038b6710c60abc28687c9072222545b0840503822cdc59d823f16d2101443187c9112a0abc088872707da0d241ed423f847e116c28e89b506f2102c439855883831f24431856682c32da45b3865d055e1dbc0e081e50e022d840b084050d3611a42308b1316d907065b68a6916ce1dc43b78c23000e14344318b130dda2ca431f81a1117a05845218a4714921f24431865d0ada1dac43f81c116f50ba679d8599053a1a0c4778f0d0ba608ec16fc5d91e661e4a152c9b70a6508fe594863f085a290a11dcf211e121b2c1c541c1854a26d44b941bf8956219201bcb67000e12ac103402f805a2d9c5b1850d0ece06e40e081a9005e010c1f582e90b5a08f40ca876509da04fc03982bd006e0dec05c8b60805f001c2f58b67005e14343b38a85151600b40d481c10372001c2d684ed032a2da4157823f07fe0b7c0df402f800e00bc2f58b68837f0d241ed41299c421e8a02ec689200e1154151402f800e17ac5b6802d057a06a40e081b9000e00bc0f28b61080a0f24245831104b2230a017c02f005a0af40d481c10372001c245823e805f2d8c15e82f102520bec0168b67005e16b41a483da805f2d8c15e82f105f60bdc0d481bf038206e43b3860510020ba4236803b0eca119c09f835b06aa08ec1ec8b610a3e098c295802f00ba03fa1e4c3c907a908fe46183ff047d122e16e848a87ff10145b04129857a2d9c09481e516c2101434d83ff08d30fb41e483788253001c5b38b630a1a04a417882fb08d216b41a483da88d314340038b6710c61d9c01686050dc6231c54b852311061e7422d884682530fb41f18128805b2dbc016846907d616b45b0809386920fba016cb6316ce2d943b3860508d2010c0498b6316ce2d943b3860508d2010c1f5802c81272da404986e70c311aae5b28767165221ec33d86f503311a6e19e85168463) (ReplayFast.packedGroup 6 0x2c9458c84591f5e3f7439b857b0cf63cec7c687091b4e36c46fb822500162da475f83f516c234847558e2108ea0adc37d8583021a057c59b85c11bc612fc1e68def0b7637ac7bd827710790f0e39b8b290786260440f43ab88ae209426b417f96ca1cdc33c880702fe203a160c2c1075505fe09e817e86571bbc5b2850b16ce21ec5b7871f0b5a1ccc3b385ab0656059c3c2811d0ccd1cce5b7871f0b5a2d943df8b668e531a0437280ac85eb0abc17a83eb05e11c7e3778b6f16c20d5c0cf8447088a0192386c9190ef91bde20286f707111bf61f588ca8b071bf42c14707857204e237fc70108f51bf60f2847a8def218c2ac459f9e520ed42cf46f181d6115a376c3eb0c450216764883901091a1e34286ed0d0e056a377cb6f005903366f18df70b76191406646ed9c32210c34446e384ce1d12199cb691d820cfc19946d18cb2170a367c33b0aad0d4e160835282ff29040bf863d03591a2670c86850dca1a22172c6fb00060602151c2e505451b360528884822f045c69b46cb89d2227a016c02500591ae634f84a48c571edc766435f86be1d121bcc6b916c906665b2887b0e6e0de4594862b048a03ec0cc42938c360a4a2afcc0b102112d632c855e85273dec7898f1f0bae176431a82930f561a7c35b86e91e65114669b84511a690a4e7bd8f8d1d8212d431a8ec90f563ad479988850d2a076c14946b98c560684308887b04891abe21081ac8397229c0e546a38f9219243f74613849e2cac39b881e8333184c3c2819886431eac19b8062857f0afc19046918e6e0f021fac6cd07e90ec65b387c910f6149212acecd0b8e10741d887a304aa3852097ceab00f6151c76a8ed7025e1672344c1f702b50fe619a83f88b9b37dc7bd85bb1bd61a146ff85c5019a172c30b841d0f4e174476685d91dc6173431a46838eae1e8a33ec7b90f762dea2b0c65b0cd2158233bc63b17de14a2339c2af020909ce4f382728c7f043425f46319dc6186a2b5c33d0aaf0f8c465402d805a120c01a802d033d0f161a483c48a530cf41fc40cd90721fcc70a8433000a03321e3c2af0c0e0f8c31f41ff96ca236402d88ff03fd0f162c6855285d701ec2a388230b3a0bac4424035898600d21e0cb29117e207a17dc62d0f290b4e7908f3283e736ec0f98dbc80bb378c6fb805c82931f243df40c9964e18c2055c11d0f0900d65b3802d000e052401a80ab0ece2d942848b69095609f45b640ab90c607942d687c90acd00d65b38007005a2db401a876716ca14245b484ab04f900d65f3850d0b5a00b419582bd16ce052400384ab006a016c0db8b610a3e11142ff40358b5a2d8c0a481e508da001c286802d06560af41e382f101562f9c2d18de31f5e03146ca8b690a1212f4427831916ca369c2c784bf014a20042dd8deb1bee3b047558e211b2a1c24112800b1bc637bc2df83cd16d20cfc2e58e050e96084c3d38ecd1dc6173c7bd8f3b09ce37fc70a87a31d663b2403d862d0ba617645b48f3b0b46378c71085ad16c62d84690851f0172111c09f80c90b2a22141c580350a521614111822b845608a436d427d8ede15ac103414996ce001c286802d0b5a05243e487bf16ca14242ab8b6882932d9c003850d005a3ebc06285ad1bc62db40a483c116ca142427a8ebf04fa37dc7bd8d950e1236a46d88b6316ca07640ad8deb1d5638841128def1c0a1d2c10987a7001616fc1e68ecd0b8e3cec5f385a309ce16b415e8b611a4204341ae88390b2a1e8c75984a91d92173c7ee84010d360f6477e83eb07c2186c68580a50ba622142ec859d0a8e0b4c1e2414996c616b4003802d1d5638846ca8709044a002c6f18def0b7e0f345b68faf16d23b04284833f16ca369c2e5884f100236c425f85bb1bd638143a582130f4e3b3477185cf05f637dc0a445578f92197443184ab16da2c4c13e88d900b6081c389882d0ec213ce3fa87ee89571a34255427d86561dbc13e82070e0212aa1e2cf071e421f8a1e0c76710f60cac3b088db078905266ff8f7b1fba2da42848b65055e0cfc2798ec11e7638845f385a31d56139c06285ad0d3611a41ec8efd07c2186c05285d31c2a17643d18eb31d9201ec7838f210fc60e2c4428595086636ec6de867d0d0e07cc0a487c508de1614241855685f70abc17d83c105e102967058e0d046e228201acfdd1e1200d479080a5070d02b60568dba8cc31fc47d141ff8e6207fa323cf9d149e3e7a20cc3fd0831190e1aa83888c7f0bec178435386a61aba2e1c1ad06ea1582069c68f01a61c7a29fc9f30fa214fa17cc5c305f118ce36882f88b8b170c2e243cd8da21712172c3cd05c90afe1e682be8b9f23742e7462d91ba3c3230dc8dd1e150a5614a88ec844b089447646179c621d422ddcdc711c116be3308b6e8b330d241db420d841a2d9a2bac1e511990f263b883c885570aac5b3456d8d722d82295c74916dd02c60588b6e88f711ec5b34273925609ca10dc0d90435148e46a8b628a2b03d42ba44bd80221de2250c2bd11bd0a9643782a48723278c1c841e389d6078a23ac47516cd02d63e5862c80f302d403c440f89da202a1ffc7d713c61cd430b43dd80b22d7c30d42038d46080a1eac7410dbd029605287e287932d94308887b0ccd018e7838f211e661694031437b867a21621bcc7d90cde21ec1e142f585ea0bec26a42ef96ca)) (q (ReplayFast.packedGroup 6 0x163c0ad8df11c0616fc34283cd04261e9c0b58dff03123e3422c825483130acc0cf416b9bd637b46f1835d10f611ea066c0250a1a01142768b6700e627745b6408591b6062a022c50d16ce0844022892b004a24bc1038f3b1fba30e42738b6d16c602ac0ec8d95052621a42c7815b1bee1c241128df11c061a1400585bf16de0d5c7d78985130625fc4ee80850a1213dc2878865118628e4521868f06ba1cbc41c8eab078e185c0f1833f055e171477e87a7045a1724235841d07e6033446d81111d821c9c7668e211bc63b8c3d185950c363acc44285d306660e2c11d816a819b292c3478073019e2a5c5018a05167611f422d8659035a17d41008197024e153c11f4085804a2dbc1088b6d008a0a4c2868b6716d2021446d818b0906067a042c9dd16d216644bf8983130a24ac497820700e6033c2a6856f152e2cec0938085033e111c22282e916c102160cc88cf0d9203ec22d8659032e1aec4da823e808b01147608b63015607646ca88690b1e056c6fb8709044a37c47018685001616fc75585c5010a0cfc27b850f16de078c1168b670b323f745b6850908b23e340128faf1e7638840668de308f621ec1ae8188819b38845b181d91b2a21a42c7815b0e1208946f88e030d0a002c2df85c5067e3f742848f8d1bd620f47bd404596da02ac042850908b23e3428784f7004a2dbc10883571e262d8c0ec8d95052621a42c7815b1bee1c241128df11c061a1400585bf1f5e2d9c18282ff0aea1e6423582ed1e763aac1e383f307c20fa42fd85c51dfa02943938de31bd637fc70a86170f4e3f747108b610f4601141a68f7a808b3c9c794869503b609344a4825705a217b402282390452091c4784085810a120c0cf40859bee2d8c05581d91b2a21a42c7815b05de378c6f58dff0e1208946f88e030d0a002c2df802516da2dbc5b48eab0b8a3cec75f8faf1f1a116404282bd1fba388410987a716c215ac77e82551ef502166fb8b63015607646ca829310d2163c0ad82ef1bc637ac6ff8709044a37c47018685001616fc5b3802516da2dbc1088b691d56171475f8faf060e14347ee89dd00e611647c68b6303b23654434858f02b637ac38482251be2380c342800b0b7e3aac2e28f3b1e263ebc066824110be3884042869f0c061c841d9883d1ef502165b181d91b2a163c0ad8709044a37c4701868504261e9c00585bf0b8a3b342e382b51fba11647c68f3b16c20ba40b7813f059e1d947bd8ee30352173c1ae8084819b0ad47ee84590a1a0c8c7c68b6303b23654434858f02b637ac6ff8709044a37c47018685001616fc75585c51e76277471082130f4e0de43018b2b16c20ba40fc852901990de67558b6303b23654434858f02b61c241128df11c061a1471082130f4e0ad47ee8f8d1bfe002c2df85c50b323cec5b082e902de04fc1678f7b107a095437d8efd12ae25341bb43079c42084c3d38b611fba11647c68f3b0ad63bf47bd825485df2dbc183819f088e111417743078a1a2d9c5b780251fba2db4149865d10c62c4c5b180ab03b2365468588690b1e056c6fb8709044a37c47018685001616fc5b48eab0b8a3cec75f8faf1f1a0c8c22c832b094a0de458988630cba1434191832b08b23e347ee8b63056a0c1c43187c909d207646ca88690b1e056c38482251be2380c342800b0b7e17142cc8f3b1c4211d4177887b027e0d74167818886f32d84690856b064e388477e8ded042637fc3d38f7b04a90cae07687190d4506267bd8188864727741fa432196521a3c380884d1092219439a8981100d018e1c58062860f05bc177c2e916c10ade2528596809301240d1429396de08441ab83eb07de2d82108cb6f005906661e0873506dd021604286a6831724ac4978b29117e21920b5cf33064105a677185ce82cb2214274805c82bf0c8c10841439d6a12a476485cf02860bea09dc05d0b2e04ea0a1c4e30a8d04ee27488848227074419740cd9ef63bf412a40ab96ca1bbc55f815f019a130c5b3887b0ece2dbc12285ad0156033c5b640ab82ce02aa066cb6d16c62d941958abf0dde057c09d802516ce1f5c3b38b6f06ae21ec33c873713ba03344958b290cda066417786ab118626040898b69019e202417a883f0286065a066cb6506562afc0af8b670ece27745b186ef004a3aac6ca87091b4e36c43e48df7044a378c6f78e030d0e388410987a7001616fc2e2845916de3cec1ab887b0cf23f747d787371f1a3c4c0b4816702ca05ac4258897164a2a4c54b85fd1ef60eac77e834d0f46033425f886882d33c4c5b2832b157e057c5b387d70ece2d8c377802502763aac5b787c91e76365438482250016378c6f785bf1bee380c43d8679048a3f747d78da71b621e141bc811d16d23b04690884b019e0f1c19f810d15262a5c59d8efd097e0eac2e6415f96ca2d9c5b7815f0b5a1efa0afcb6d16ce2d943b3832b157e1bbc43d83c311d627740bf8b2b164a11645b180251f5e2dbc1ab8fdd0cce1cdc2bd8f3b1b2a1c246d38db11bee0894005838903ca0adc3f5833f055e3bf41ed884f07da12fc2dd8df11c0616fc342815f06ae2d94475838903ca21ec23d415f9bc6033430b82f91c4211d43d1815f10d61edc2e4841d05262afc183890311e6241c1cd8a3f031605a2149cec11d9a1b5c14942b796ca1d9c43d83c311d60e240f289dd02fe) (ReplayFast.packedGroup 6 0x1efc1ae859503b236542c7815b10721e8c7558709044a37bc701868504261e9c00585bf079a3afc76685c716da3dec0998bb916c200bc3b0824b06ae0acc09a80af019600a40d98473081d00a62868b67000e031401a803b02263cec2d685a30b5638846f18df716c6059c5b488db0f0a21a43df835d0b2a02ac0ec8d950b1e056c41c87a31d561c241128def1c061a1410987a7001616fc1e68ebf1d9a171c5b68f7b02660d5c5b0802f05661d8412581350051050e39a880d140e291209acb61080200bc0da816f0ada032a099cb691d563acc25485cf1d7e3b247d78f8d010a11647898fdd02d60bec196807a822700ec15e803502ce001c5b38b63015607646fb8d950e12089400584e90f9217045b785ad0b5638840668f3b1f5e163c0ad8df11c06386410982f91d561e9c0898509067e3e342e481330ece1dbc3b88a7914d2081c1ae811f06de04d441c8fdd1e261e8c75984a90b9e2db47bd8b1308b2066429b82fb08be0ccc17f82f107d60fb40bc87ed0a3a14cc43f845a8267001c5b7803500762d9c3e4816702320e445b6411796261c4c279882c82272dbc0038b67006a00ec3e4811302ce04641c88b6c82272d8c0558b6f000e16b40898b611a4216ac01d80350a1a2d9c3b788631a1638842748df71b2a1c2411281d9019a163c0ad8df11c0638641098eab0f4e002c2e082f91d7e3b342e38b690ece0d7441c87a311b60dbc7898fdd02ce081c0998da902ea3ebc79d8357022e2db47c683231626116419584a50b2e22140a18f7a82272d8c5b4803b000e2dbc2d58e2109d237dc6ca8709044a02ac0ec85ad019a163c0ad8df11c0638641098eab0f4e3afc7668b670ece0d746f68dff038e20e43d18eb31d9200d446d876f06de3c4c7ee8a6914f205d47d78f3b06ae044c7c6811716c1044e5b6845916263dec5b1804309d237dc6ca8709044a07642c7815b1be2380c70c800b0b82084c17c8ebf1d9a171c2e7817516d2066417d823d0a2a01ec089819a807700d400380c50a1a2d9c5b180ab03b237dc6ca8709044a002c5b785ad0076140428484f71f5e3e347ee87690316378c6f78e030b7e3cec2d18e211d560cfc06386e7079a08b4542884f1c321d9c3b8858f06ba084c1b7815b107216543d38f130f4622142e48eb3099212a403d85cf16da3dec22c82fa833325144a88f291dfa174430d82a6831714345b3800716de16b4055803b0a0214243b480351fba3e347d784f7018a2d8c0ec8df71b2a1c24112800b09d21704755833f018e1b9c5428f3b0ece1dc42d182af1b520dbc71080cd03e236c478983cd06ba342c0ad88391bda218c32e8df10f4638143a58b611a423acc10987a70b9212a42e78b6d1ef6116458982fb066601ec19184c906560adc054417988ea1f9c30740c789da1804039403b806a2dbc00385ad0a1a2d9c5b180ab09862db406781750ede1dc41b780c7007613b44ee80728077120c014c0ab006a0d5c014840116c100a65dc8b63015e163424780290b1a026c5b040298dc2032c01d819505da0744014416b8b9e050c0b582fa822f16345dc8401005e08840578117019607ec06086e3043216ba065c0cb0339031e7558b6f000e14345b384c3006a2da45b68e2116c602ac0ec8d950e1216b406787671b5236c40ad8df7044a37c4701868504261e9c00585bf079a3afc76685c70ede1dc41b78f131e763f747d78f8d13ba1164039817909da11642868b6906463e34755800716ce130c01a8e2116c602ac0ec8d950e121d9c6d48db102b637dc1128df11c061a1410987a7001616fc1e68ebf1d9a171c3b7877106de3c4c0ba8f3b1f5e0d5c2d680c509d22c4c066835d107237b43d18dff1d66071c76485cf1ef6050c17d888500f63b5476b8329065a0c942898519052e062c2d18b63008607c40ca83cb056a031a0c5cd0b10c619741958d21056d05e66f18f7b10d20d7441c85950f463acc0a184a91d9222142e782fb0d3e1a041c2807a82d7221403d83290149031e13c80c6822f085c1028386819b043469040a9910a045c0b2406384b201165218c19147d00d6003803516dd001e2868b6716c602ac0ec8df71b2a1c24112800b16de00947d780450152001c27380cd057a00b41ab892b125e3f7479d820702d614245cc850f010a2ca47608eab078e0cfc275884f05ea181477e8f7b0b1e29d40ad83211be22d8470185bf080a232c34283f305ba0f842e283110b96388412c841d0426230c43287a706ba044476688390e4e3b8c3d18de30c363acc05285950ba60ccc44285d900c505ae0038b6f019a00b4497850d16d2021402d81b716c2067c22282e8819b1434012804509da2d9c03989dd16d902ee2bf827e800f00940228b6f16ce2d8c05581d91bee3654384822500163c4c0038357019a14242878f8d03160af444c83fd07b621a42c7815b1be2380c2df868516c238840b582131bfe0be45b18e2101763cec5b6845913ba3dec27680a91f5e15ac1f08efd014a3aac7ee8e150f4e1e8c1a68f271e521a540ed8945128e0ed416885ed02f214dc4688a4f0e4606ac0cc4117846e045a0ccc22902d9062e012804509da14345b3807313ba2db2066cb6f004a001c1ab8faf16ce2d8c05581d91bee3654384822500162da475f80cd057a3cec44c8eab16da3dec7ee8b61005e15ac7108efd10d2))))) (q (q (q (ReplayFast.packedGroup 6 0x236413943d7955e2da21eacb2b0b1a207a1e9c87b08610f465b7843f0b56067a1e5c88b05d904ce2c38132816721a405943278dba0c9c5b1426784ce01921e3c0f701d603d43684295852a36ec11287091b2a364c5df8dbc878b2dac1f189ba86732dac19c893c84f717ec13d41178f96045a195cc410e1507de0fb822a815f02bc5b1412d825a2d8a0c4c18916dd032e13380ca846f234c5b341af835e08da036c86300d90a4e0d782928337066c5b342dd8dfe2d9a07cc0f9065507fe47e81fe81a70374069427985ba2daa0aecaaf04f1053e0a7815c81570ac405540c789be031a054c0a916d1089e4978226878714a45b743b38cee2dba1d5c3f916dd0e9625a8b6a87430f145b7414982922d9a163c77f16cd01561638054872f00d42ed4379925e12aa121c2431e4d022e045825686d716ac15c856a803b007400c819886cb008c00f819886c71d4c249435396d609bc1d0836a869b17bc5b142ff85fe2daa196c86706ed0c960e7843a8327143454640b3832602ca190c35b06272da41888b99062509961328568862f2dbc053863a84873ca434a8242860f03dc0778ab110350c160b98b6285ff09a41b142f596d20b1417a42fb96c621b438a42f58a021ff2179cb61080a015c09b417d880a05f2177cbbb03890bb60f283d885bb022c1d2836685a32a640218b6280bf2da4284805700be2052160cb6310ce1d3c22e42b786b6071c045802a856719d43e4860e854f3c842eb85d90bbe179c151870309723e9c7ca87410f560e9c79940b39b4e2d945b18d930a3602ca150c13b0d72221214bcabb103d0a4e11b87a285073cc420d421d847a08720d4cb650bda068c0ab81c8815f182c0578522834f06a40d3853084f32da428682510a62017e5ea830a8063017c018839684af2dac39f836484ab37ac702868484832aec348423f83ca0f4211dc41307ad08e61488038846f21a42da8db102b620e2119cfa703cf12e40f3422f94563e32116c59f1e4d07de16186ca82132d84084862683cf10942dc8703006a0afa0cccdbb1b7a07dc5b1851b16ca079c0cc422b90d216d46d8815b097e10cc41c8de31bee0bca01dc2c5007508861f988ca84330e2c2d04217833a029c05b807c82032d8402b8545020108461aa8084807700ec5b7420596da22a443e420196da2a644ee81ca80770804433803b0eb61dfa101c41d0ba108060f285ab0831071e18b831d038d07f6124829e83e30a0c18b831482bb05742af863c83bf02fc1e941cb96da1c5c526847e838f05e411541ab8cb61a8a037c6a50f5d018e4f081ca80772dbc5b0840500ae0b1401a806f0a020d2435684191196079406080c310ce119416081ab00762cdc53b8a6f1676134c5b683f302ce0b740318314836b096445f87fc83572d8401a8867058a10141e880c103ca1d6c0378353010a00ec53b8a67036e056420485250fba1f6430e852d08862db4237814d08be14e4453881c80df01bc5b7419b90ce1c042b3419983be068a0c5c04f086905f628f83d881fb151407e417b83460d6c0278314807705f401d4179846608bc0d1406f869201ba071c1f901c501be2d5806e82d716140ab84a3092d01c619686cc80df0b14037844b00e202145b0412d8bf2065c096857882cf18a422d86590f0d01be1628b6100ae1404465840505c20b5c1e8831509a6030c060806f0075050e2fb8196826b1f7429241338b162de2089cf091ef6080c78d841b1e6a1eac16a83d4818b21542b340ab89be0a82054c04f063a0822042c405117100ee0bd819c806b16b45b74007800e2dba014ce150c2d001e0558029000e16ac7d78e210b4600d42d6803b0226378c6fb80c516ce02143b3876f0ee20dbc7ee8f1316da3dec22c8d950e1208946f78e0316c607646d48db102b61a1400585bf04260be42848f8d09ee3cec15e884f067e0d742ca88390f461edc2e4833f1d563acc25485cf05f60ccc03d82ff099202a417840af828a068a054c88507c20292042c02907fa02ac28484f71732001c2d58faf1c42168c01a85ad00763cec6ca8709044a002c0898de31bde16fc6fb8e03057a03142868b6303b202a4273808513063f747608eab109e0cfc3738605110e0f342c785cb118608b4344815b06ba084c2ca88390f4e22143d18ecd1d6a3b8c19985cf0c5a08ec2e98f330f560cdc30a8b6c815300a405585091f1a13dc00385ab1f5e38842d185ad00763cec6ca8709044a002c0898de31bde16fc6fb8e03057a03145b38b6303b23c4c5b68f7b13ba1164207822d03e23aac70c8d0b109e0cfc1e682130b1e1e9c0ad85c91bd637fc70a87a31d6612a42e780af1d5611647c68faf1c42365446d88d31b520d747ee8b611a42165417d80a90a9102be19982fb1fb900a65b38b63015600d41ab803b16d200a40ba88db0ede0dbc0b38207036604cc5b08bb9005e0acc05780ca826714345b380070b5600a43b3803b006a21a41ae8eab1c4237dc6ca8709044a044c6f18def1c062d8c05581d91b5236c40ad868504261e9c00585bf079a3afc76685c70b4616b479d80c516da3dec2ca88390f4604ca014cb6d000e16ac01d8b690a1a2d9c01a816711b61e142d68029125e0dbc4c2898308e6050c0fe4029815614345b38007018a00d401d81131e7616b42d185ab1c42378c6fb8b6302ce2da446d878510d2) (q (ReplayFast.packedGroup 6 0x125205dc0bb04f5017e5b48291081a017a24ac7f70c9222d440f448f891e125412946d9938a26fc15943d7857a0abc1eb8a848daf0cfc318469f8d3e2dea369c74303cd08ce2ec87ab04651b466f186a68d9b139c7898f1a8d972da445d85148d8f0234369439d87020cc41ce46a18b82378c12a46179d66185a1d9c0590d410e665b780a707650e4e1c98be507311aee0d08207101910662d5841880132ab459180088d7312fc0a388851d7e2da429d84cd0531070e04b81c288c30fcc1f184608c1f3ad426444098c1e10220f8c50900ae10140f846ad96c605cc26f860a89a7137c26942398b1a08e21c2c385067e2da2343c169058a173a2edc4cb0bb6365233fc63f028d16ee6d38686861b18c430d82c5913a3b22085cb69002e005433f82c480972d84085804a80cf14345588067061915f602d87f885ef0bdc2b644cb8996056c2dd857d097d094e1298b6488bb117424946ab806a16ac1dc44c1835a183426046a9910a06640a346a78c3e1a242da46a582b61b5408646a385fa1b7a293c3fd055e149a282c1470daa163a280c50d0a022a321d7c5ed0a0a0ea62f683a9075e075a350c05708a502f62c68291017902c65b7858d01611a7e0f089a3133e06b234dc4bf028d1a4638686488d1337dc0a3410d821a056c2dd857d0c7d1a1e3368db10b76176c6ca863e86a314a427e8d950a360d446c946758cda34822e6c5bd0b99154e2c885950b7e170433a43a18742154a019c66d0065186e772861a8c5b3b9431645cf9dca173a342cee30c59171e3db85c68cc71edc76746338f4e171a30bc7a71d9d17fe70b86168b6b385c3d14295852a37c2005c295001508961128dee8b2b08946f84591844a002a193c3270b21163e19385948a530c9c6f644cb90d2163a208c8690b690436086858e8117022c5b5425f802a14a20accbb916d2097c0ac867e85ff00542ff41f789960bfa05ac0b516cd06be0d781f6838b2ac40e242498822092228cc34916dd034e06c80d286970d2c28c40639256018a113c7cd044d07b675581ec860b16ac38340cd9b520a542cd83051c4218cc10980cd0cc519de5b482af04bd17362df85cc8ceb084c31945cd8b9a18ca0f6c1ed044a16d40868d208cdb04342da46639be237b439541ed9c4207b41e645c19bee13a42994305801637c42df430186e203920f6cdf7001617042df84e91bc637ba0f5c03b0609027604e81eb03da0c0232dcb61080217f404a80c10379190e0ab817a80632d8404a803101fd17fe2f885fe858701e437041658586059225ac331076d09460908878838b09442868b65038a2eec25a463d855e1a6a27cc08d0ae613e231dca070d6113e60fc871c807b087411e814503460dc401e429f952a13e2124c2490b16169c14f4629848e04ca26dc783098a136c25244798ee611e4081447788ee05b2313c2bd0875187620083bc8c1f16943f04605857a0fac105460396d60cc41a944099dfe2dac2d284088a2b14542b7435183b22d92199c33306a201ea300c73902b219b22fecb61012a00c4081459d8e6e0a5a2a3c07b0a8e22742ce42f585ea2daa2fac885003a1f1c42945ef96d60bd4053449393ba124a0eeca4703b913be7bd8f810dbe00d427744d3857216ac2694519802a004c33144cd9a6e34d43c186f310610bbe79389ab1e51094e1778252882b3b045b4833f0b950bfe22584cd043d08ce3a0823285eb0fc417f425f96d20ff412f403d807a0392162cb69080a146203fcb6905ea0b14202805700fe10521cac0b701c902661cc839501322cac40345db96ca369c28d85788b9b095410945c98ae62dba045c3810116068a059c0b30b290c9642f886b16f5090e192824281c7111c07145c78b8e172444e8ecc8b73163436344bf90d212fa2d7c8630cba2c4c07c40db81b6041a2cfc5a30b4e2de22c2c02f0c8502d643d80b505b9160e6f18deb1c4237dc6ff87a310a638522bfc259008901de03b809f073501463c184c500a212922bccdb102b5077e37083eb03bd15a643f86748a9b2da401080230a99158651e8c4514750bae26482ea8a67380c70c435d898a214a175c35d05d50c2e5b4831106161434299455f800e14c22a9cb6f0692154c39b8b2b0a9f27745588a4080df1d3c037454d87fa0c822a4c83100f5054e0a981cc8a8b2abc39d815c85532ac41544539800e2daa29bc60d00890ee654c83b88a670af415880ce8a5309a4065451996d20a2440a443388662d920dfcb3710d606fa28ac1270a99144e0d686490cd2204a231c6a90d42118a285c72f149a277451e44f396ca015c275cb6502b210ce284825283172da41ad8509031610ca271c37910c9119e2768a9908cd130e2768a990c150bfe5b5808d0ae60bfa1c8c76f072112d628687d489572ac4396432196d20abc190425796d60e0412b44a98ece2ac454243838fa227cc1c144a387fa0f6a24bc76716ca02ac3ad8b6289071434557820888df09643ed443d96ce1d6c21e435d913a01ea066c0cd06b908ce7ca85e1046511ae19a8381073904f6407813d100d117e32483750ac206b222ec75b16cd113e557805b1515110e557844e88771004293404b8096041a20cc2c5083110ce36c81a2886300ec0558b62881f0abc1be4409874e3cba1fcc5d70bb2177c77e8b6b095a179c03d82a310461c0c22b874c84e7) (ReplayFast.packedGroup 6 0x2241df836685271eac7ee865e84ff2cec3f241dd954e2a4c0ee427d89f610fc1104257955e233a110c17309a5063e5b18d930d2e19fa0c6c7c90b32000c4318474830f0ae42ab413d827a06b20a7c2590a6d046e2a38f0681b736c435240cd96de000c43180cd0fa61a3423a40cd82362dac77e8f3b1d563e340018863044200d42d58be71f5e388412b87c902920aac33a82dd0c963f746d481e50d1e34846d889f10eb61a945b18d95019a036c2ca81d902ea18fc27e872b042618cc20e8293155e016c45d8045151e061c5b084010f92046c5b5865d1dfa3cec755800310c60abc37684690d06094406a827f0c4a164c0a78f131e3e175c13e84571e661eac5b683370c29061e75f8295030e2abc4f887c916d619741b7814f0d9626344ba86d9031e06342a842959e261a0c75980d51d923c7c5b68f7b08b216bc1fc429396c210046908d9516c607644f8865d1e763aac7c6805916d23b04157833f0c461bb442e8469110e37dc3418d0b0c62094435987111e0e3c842eb882b0f560cdc351841b08120e2c09d8d350f06131437985ed0346108c0e7848b095a06b42418f7d1162292c022427d81ea1554201414f96520dbc320814f0d5d0886001859908f500264e280088237046c34687d30006218c23a411b96de1f2479d8eab0006218c13e80350b56192c0a48faf1c420aac33a825702361d6c1038da903ca3f745b08d2108722d8c6ca859b019a060c0ec863f0b2a2da475f84fd155e016c45d872b00e60114109863310ba0e9c5b683f5140a281c5018a4d0aee3dec11088230a2a05a44bf8f130ba2176430a87ab1e663c7c342807b1d921a0c75942218c92088213ec4b5000611ea12bc7d10ede192a001c7c9000508ce347868d08e5005600b80150dc21b3a110c49b035907f603d862c83ab07a4285866f085907362478814838b0ae41eb4183880a18f20acc2ad02f904de01a80cf11b20462047c6fd011d04962ba808e8217162420381fc820f2ca420588bd1486035e2b087390389019e3ad856703361a344f8806681ab3acc186408f84421ad2033caaf0af9018624c864e8097233c191845b08bd002e27e861e80072dbc06a8eff16d6002c71087a11b5234843368db10d4a0a54033875b16c607646ca863f09fa1cac1098175006a03342d58faf069201641258b61080215b45b68f3b1d5600bc1f18633083a012c6858061011e195c32882071ef600040ce815300062dac247858d08560754235809506d1000e7c680d713ba2dac55788bb0a6e000c2b9825681af035c3c184c506d1035e22c8b69067e36a4690866d1b621a9414a81d90c7e13f439582131d563b0442e863105261c4478382a71fb9018602c824b0f420d24033875b16c605d406a804b16d60f8c5b0802f01b62db44ee876f0236211400585ab080215b443186bd0d6a048c07d818304fe188431284b3082e16a447183c5152e0d4c2f6842b06fe073439c806113ba2abc03988f711b2016c29b864d07820ce2030c50d00e6128400081630ae6067405383d500c20e1a025cb6b07c62d84200856d0172012c1d18107026e1b8406b815306d10356033875b16c605d408d8845001616ac5b6810b16da218c0058067108a1d6c5b181750cba2c4c02c824b0f4200d42d185a7023616bc43f887313ba16ac1a48b6108022abc08b80db024a2abc5b084010ada035405c804307b20af437089dd07722a3c2768230824b1c9c35e89b5136e048c07d845b0176011419184af11ee06b431b80730a062dec39081e082171e841ee84b311c601641258b6302162da443f887313ba19745b0840110c6036c01b82af0e4e1af444389b5136e03ec22d85ed06fe07342868739008a0cac03981630941045e3b7837906de09f2033c00b0b562d845b6803510c60e5c44a868f0d1a11cc1198b6d10c6002c44a868f0d1a11cc02c803504962d8420083970b5615b43d0865d1626045c08c8001114e0494094802f033a054c1eb820b01aa1184033811f02b104962d7865d10c62d8c092810e84672dac1eb843a82b32abc06740d19d823ad406886871d9218b478f85d7105608ca05dc48f085616341d4839a80cf19742d58b61080201645b482af110e00d443183970232041c09b846913e2019c0d18a8d0006045405d86b282172d84200856d02b2042c094400b80162dac3f58b6907c60cc43d0824b00b22d8420085570ada0af415c82b50dc22abc5b689dd00e62a645b1812902a60d4c2e484c3011503fe21581d50b71002e3d08da9001634843368db10d4a0a542df805904962d84200856d0cba3cec4318eab0dce03fc7c68b6f1fba0d243718e2116da1164274887310fe16bc29e8123021e2d8c6ca80db03b218fc39384fd07e626dc465845b055e0ae415a86e116d23afc7d78129155e233c0a9832f1bee3dec181453d9626277437388630a3a065c4da89b701b6102c38d8a990a79043e58989dd0e362a643f78819098103fe5b08059049610042b68b6f069216341c480c30be2093a07dcb61012a043c07f40db81f6036a373c59916dd0c36331830c8dc72d8406a809282a707440a946df8b5622ca2abc3310aad1b7628f843a8da7177c3694495900a200c40f44339d563484086830d0c623acc26685290d0505665b48159086502ee07d87910175036e09080ba81ab035406d427b8fea))) (q (q (ReplayFast.packedGroup 6 0x1d6c3e4814910f616b437b8b6082031a5c3e3829480cf019c5b78349013a0b2c37640678f9202ec3ad8861013a079c5b5865d00ce2db438d8a990b5e19ac087406796de0d24157865d16c21f2443080670b5a04942fc8b6d0402043a033cb61005e0abc32e805707fa037c3e4875b10c210f43b0806703360bdc0f2824b06a600044f88129033a0bcc08084690bda0dfc0a981a30a0204543c886b283cf02ec3e4875b10c2027429383970fd5070e1f485a307b506a634282c50c5902ee5b780bb0b5a02740d487eb16d506a65b780bb06923cec61185ad1b2a1c24690810d1c42154c2ca85c1042602745b0840d00ae1f245b181d91fba3ebc78980370fd61bdc1578efd049620ec424887b07b619746d483f30c7e14741bb84fd01f61a0c2e3841d16da3dec2d78eab08ae03542e88f1f0bb23ccc3d586350a120a440f8864304a5044e1a382ef0735034669b86f91a6902ee05d8b6100be2db422c8f7b1f1a36543848d21021a38842a985950b82084c20a80d11dfe10747898b6b074e1744760809d0f922d8c0ec8fdd1f5e1f0c6d4863f09fa1a0c31586d71e3e3ccc16a85df03ce3e9c7ca87411e761eaa068cd950e1234840868e210aa616542e08213017610547608b610f9237dc5b181d9013a3f745b78faf1e261f0c6d4863f09fa1a0c3158f3b067e017c01b81691f1a342c5b68f7b08b2034409d8d371a6a131437c88ab0ba21c442ec86851e3e044a07fc16f02a502ee6ca87091a4204342ca85c11c42084c2a98b6303b21f243e18da90c7e13f434185c701763bfc20e8f1316d60e9c2e88b6f0692218c04e8b61081a3f747d782af07c60f2c23d82c7049605d407f8b6d1f1a116475580d51e3e3ccc7bd82d50bbe079c7d38f950e823cec3d540bb96da2dbc04e88630f92070c6858b6116c636543848d21021a16542e08e210426154c0ec87c31b5218fc27e86830b8e0d245578775081a015c6fb8fdd1f5e3c4c4ee84590b5e2c4c1c88eab1d66198c0b48f7b1e7606a446c82dd0e02092c163817514d212dc252813b0b2e1324175862d1e3e17542f485d90f561d042f081e303ce3e9c7ca8f8d0a1208e412480ba83530d243ba8b6116c63ebc067807302ea0a343c184c5094a00141fa850903510a367bd82af1b522d842068d2116c607646ca8f130276132403d862d1e3e17542f485d90f561d042f084c303ce3e9c7ca8f8d0a1208e40f881a8838700dc5b0418993ba1342033c8610f92037c03341139ef6044c5b641378ece2ae406741138d7e0da204ec09d0eb62dbc1a48b69155e2db44ee84930d560af444c8b610aae2dac32e875b10c21f2424985af021e0af42fc808e813b38846ca87091a4204342ca85c10426154c5b18b61005e02741d381d916d22abc75f8fdd16de3ebc7898b6d1ef611641c88eab0c6621740898da90c7e13f43418eb31d921a1c2e88f3b0bb204dc68583a30c5a3c7c79987ab0e8217840f38fa71f2a0a347c6413796c600bc557804305960d0c1cc80c70461044e43187c90ece0ec409b8598816b03040e1409d96da2dbc1a48b61013a0af45b480af1a163bf46ca87091c42348408685530b2a17041098eab0c66107479d88d916c600bc5b5865d10c6076475f8fdd1f5e3c4c1c885af016a016c3808da9036618fc27e868305563acc78f8ec90baa0e8c78385e91e361eac19b81130b5a232c1f9837708ae3cbc20d83410be2067a089cf131dfa36543848e211a4204342a985950b82084c5b4809d1d5618cc20e8b6303b2236405a8da90c7e13f434182ab1e3e17545b08ebf1d663b245b78349057a02bc68583a30bd23cec3d583371e0e3c6c1c882dd10fe21cc3808b6b162616bc4ee88631bee3f747d782c714d20a947bd8113096e1d0425284ef0276106c29d8f2f068e09da057c3eb083d02765b68f3b1c4236543848d21021a16542e082130aa62d8c5b0802f0802218c77e8b6b16de0d245b48aaf0f923afc7ee8faf1e2627740398eab15262a5c319885d083a027468584331e3e17547bd85d9015e2cec2d68c230b320e2429280c110e6135c79987ab0c6a17c40cf40af9e763c4c77e8d950e123884690810d0aa616542e0821316d23aac319841d1d7e217404e8d0b08663c7c2ea8b6b16c62d840178f7b0bb216bc22c8aaf018e07645b783490f923f747d787c3019e36a40ba863f09fa1a0c7598ec907f23e342c6860b01c60e8c32d8f070bd23c6c3d5874109de106c79781db0312182c5b18f271e5222040ed83b5035202bc27a859e831306240d443a39bee3afc5b4833300f60e16266813a813b3bf46ca87091c42348408685530b2a17041098b691d5618cc20e8b6b0b5e3cec5578b63018e2d8420081d916de0d243e48ebf1fba3ebc78982cb00860e141c487c3019e169c2d18da902ea18fc0ca84fd03a20274341832f0ba20aac7598f1f1d923ccc03d87ab1e0e0cdc78d8f2f08361a8a1cdc67d0a210a360718015073203041e7851f0be20a321ccc43b056a1b8405381c2802b00541cc438587d60d242d683ef16c10da645586d286a70a042a643438172189a19cc3fd074503fe02b8509068603fa199ceb51d920cca195c0770bd90c3670688271c150086011802110690c0e07580ed0709006600c801b10690aae75580d4852b1cf40cc41d796d607e41a285ee81132dac0eb85630bda) (ReplayFast.packedGroup 6 0x64447426b8822378c11282550a660dec019410d90ce1d6c16340059bc634840868deb1bfe2d84685826b106616d40028181098a163a135c10d1bd6342c6ff88330b6a0c341cd41a5880a0692131cb6705422d920d4c22504bd00a65b28de3082208941b482551bee37ac6ff8b631b4e365425f80291d8221740bf8eb30e2206a2130cb6508ae044c1304155874e05545b542379bc61a540ed81550d5105fe6f183691bd6369c5b28b631b2a12fc1bb40ef9bc6342c25f814701dd055618686b70dd1026604c8b66825f0f7c0d6409996da2da40978b6516c209045b780990b56055204cc12f16da02645b48b650ece09cc0bf8035043704dc46d820c82ff2d940978b6916c22db4120815596de067c223844505d104be5b28767025d04f61928196825f04bc5b785ab025e0f445b7834916d22d845b68b6f025e04f4224844b00c904f65b2887b0c5e184455d86790e6e184c0bf88b5117628bc3c28155027905fe5b2887b0c5e184455d817f0c2504be5b68b6916ca2ae43b3812f006a033c46c88db041904be5b78349025e067c223844500ca2d82097cb650ece2db45b48b6f15720d244ee859904362db422c8f8d1a1610446f1822506d2095412f8b650ece2da455c89dd1d56171479d8faf1e26026475f8deb10f60fd439b867907921bec1358d211c4208dc1098b3716760b5442e81131ef637dc6ff812f10660cac193829284372d8c43383630436236443d88eb0f0a098a0bfc24f11762cac3c2817e85933afc5b4821310ba0aac3188833061a0cba150c3c9046d09e634485fe84c715641c4424386663c1a0fcc2ab030e3bf20ccc4c502c903be15080ef06b902665b08b6d01322d9c5b481f916ca2dac1f1860316de15cc19e82790332342c77f8243006a04dc46d8236848710446f1822506d2095412f8b691d5617145b28e2104260b5420e83a708b23e3479d8faf1bd6369c6fb82411bfe3c4c690837f1ef60aac14941f996c22db45b48b6501322d9c3b38b6b002a00d409b88db11b2083200acb6f002a15aa04ccb6116d62dbc5b38b6d16d22d9419a887b16de15cc1e885ab0802090455d873704861f740fc82c9043e232c224861304b202641ac826284872dbc2d580f90a5902b612182fc805300a437280290bfe1a040568146825f3afc75583691bd637fc4198eb31d922da46d38b6500f604bc26684d8859b3e0c16643b595321d4c54643a99d560a621d1c45905950e6e252858e8733100424f43978e0a0a0c34a88a30b410dfe353883309b20dee262818086bb378c442835d02c90dde6fb8dff10661ca435343698822176a084cb61080204221afc88905d73ebc175434f869e1eaa1a9ceb30f563b241a7c88f05a50c1618284ca86873ebc25c43419f4e133a17ec4cf05f9090e35f82430cc10bf60f882fc86571e340d443278f1a1a1a064c87f01910c1636a857885ff07b415142fd83da0afa17bcf1b0606223a019c10d0daa00ca149c5d10ce2176414942eb83ee3e9c15f84b903d90ace7c082b285ab3aac31942cd85fa3e5a165c7410bc10ace3a08f96854f3c8479a427f9e3e1752136cf1f1e69097e2c885be847716f42df41f79fba179a0f8cfdd084907b67ee8702820f279c08341e788721aea006c00d06bd06ae00b825e83370f4c5b3410b8b4e042a0c6c87f04fd05d63638b6a82b70abc0f8410f869e0bfa07cc44903ed034e347810e81130d4c5b4408780960c9a040c8db01a5018622a87fa8097132c294400980122db201fc081007d005615d80148013079c07c8087059600241578060801316bc018837907221f2443189dd16de2da455788bf04e6016c03987010342081c0048a9701a622545b08b3b00960634071856f08261612043c2cb010e2dbc5b5833d07ce188a043c08701722d82043cb6b010e189c5b040879dfe079c5b481ed1d562dbc07c8b611c4227740ad84d11b2a1c24254859b0b2a07646d48d210c7e13f439582130c6610745b5823b0b4e168c55780cf1fba05d40638f3b00863afc19e83e708b23ebc34182ab1d663b240cd83d9010e0fec044819483373dec0178b6b067a0f9c77f82b504da3c1c15381ab1f19056e5b5815b01722d820adc03116de11540c6819a806700cc0ad41e995621d9c546406187d62dbc1dd8be70dd900264ee8b69155e01cc54b82c500c62ca43e480cf040e089c337884503d2002432082b30db20182162c9dd15262a9c039423b80622da445f8aaf16de063411d856e852b10742e9428d8a923c1a136cb6b00f63b5416686c68357010c5b580e3047a1b1c0468217069a09bc0a2803e8223348431f40f981f22dbc01b8b6081f32d8c0f38b690eb61ffc0c48aaf08aa124c08888d901f22da45b782cb091103e65b58b1313ba2d8c54c88610e361d6c33586c30356195407c84c08477104c1bd41e796c20c145b741ab81ee06aa0d2c2af0a2d066e1f1833d04da08ec20741539a6e114422d855c822b0b5c18a410f8eb21d1a05dc0b90c39019e6fb83ac80632dbc0338b61060a00c204ecb6d162612dc306844c80632d843e48b6f0692019c2d585990572218c1b58b6b0cba023c2fd84010712030c060846511960fcc1bb83e1038600c45b6865d10c616bc087403186922d8c0b984df044211ec2788025049606540e981a5026600c4195406780ce02ec04e8b6f0692)) (q (ReplayFast.packedGroup 6 0x3665b3843f16da277443d8b6516c2000c43f8873165200042b582fb057a0df45b482c5137e2abc0398a970dd6102c2b48b0b12ea078206bc9dd0ee22d9408b8379039a11141038a6914e222f415281150089034e7108b6503b236a418284110b2a04441dd821309d21e6c419861716ce10fc22c825f079a18cc6908b6100023cec5b48ebf022e1a6477f861b083a0e142ec83590f560b2c0fb82a303da0d0c44480b11f1901ae18e804100d501f606a83a280032d9c5b587c916c20a6c00080d901ba1dc434782dd0232000c069807d16d9034e5b183d501a60fb415e83491195004e00980c10b0901f65b08b67087e0a6c0838057080a0abc5b580010d1e218c3b883b1058e2cdc06c80dd05ba21fc439824b0f920464594865d13ba2c4c06b85af13ba21fc12587710f92036406e81190cba2abc45f808100fa09ec1918257092a116c2e140d7839a045406b8259036a057418888470fea1fbc38d800705ae111a08ac45b0a6a102a083cb67087e0a6c000868f10c61dc41638b3701b2037416e800310fe21cc5b5837916d22abc45f88db0102152c2b78691137e2db421f8b2916ce16bc58982c508161a7a03ec02f00ae1424129860106aa01f2000cb67087e0a6c5b68b6116d60de432e8391088a04541b781a1057a016c098800116d226d44db840500ae11a40f280c10a3e11ec094824b10f621cc43f84eb020d0a6e5b2876710f6218c3e4864b0535111e1a4842287473dec14a83a282630e4409881a0888b0e44128c063034104ae09582510b0110fe5b78b6700622d9421f8035029110fe5b3803105362d9221ec88f0ce2105a21dc3370805109e69b8d350de6034455789dd064614dc364805104b22cac36243df9d7e0f7c755869887373afc44d839a87f30f1444784168747176421342cd859a2db47bd845907460fe2219cab113ba0ed220bc7ab1e360cdc20b442d8f561a6419b888f1e36105e3828403882e2db21fcc34308060fe21ecc60f023502765b689dd01390e165b48d0b04860e14447427f87b220a413f44278ce21eac1af4397884a03d41cb42439d7e090a212cefd16d61c1437883979d7e0e5c5b442ff85960acc17f435f96da3dec22c835e88470abc251428d851a06ba12dc88f083a0d6412d439b9d560e6a1bbceab06ed0bae19b82ea880f07f4447841d06b2101a20fc3a707b10fe61fa8fa307f20a8a20ec3a7052907263c281c888370b5c01643db81ea03dc1fe812f07da0f6a12dc5d904b50d7e2ef835e84b7177c12d42eb8bc60baa206c3fb0c6219c43d583371136223c78d870507ca178c0fb840d057d101e2ec87ab080d10265b28da90811105e1f285e303ee0a8c206c1ed08b20d0a204c1d900b9038678d82a70f560384203c88905960bfe0f8834305fd096e0fb87ab057e22241a181ec835f3c6c15387ab11120e8c0fb82bf03da191c1a14165835e059475a825a86f70dec5b7430588220c141b440db8b7619b406d41f19f4e07c21a1cfa70685100e7c085b687f73ad433143f99f5e129a0fbcfaf03ed0fd67d784b084ff173c13f43e9883a09fa0b4c1690ba10f7e2e785d087bb05a42e943d98b9e174a025c04b0e550eee27e872a8737151c31643778a8e3c2203dc07b1e1103be0778b6086a31f241bb403380660eea0f3c78503cd04360868b6681671414059410b8a0e042a0c6caad031903fe07f8b64821f0044087403380660d42043c0331b5213641a8808716c90dd617c82d485fb084c2e682d4810f187c36a808685f7101430342e9805e02d40ce41178ee2045a111c1c7056e0514111423396ce043411984d08357091c12940b1805e02c42a080b50be102c605881ab014d04565b1875b16d616bc17d81150bf224ac1ec413196d62c4c09840ad9f4e02b214dcb6710f6166423d412f825e2daa0e4c39b034104563e48b6b0cba219c589871b0fde16bc54c83790eb61ffc3cf829b08e606843248375084e22a423e87f50d3a11ea03ec405055e0a8408a88ca801b0bf45b1802f03c6038c2c6851f033a029c03e800d01360ebc1748387090a12040e442e9842a083c3b2421b8ece04dc46c821a83ff16b45b68b650f861f642d581fe833f2d8c071819f088a0ba2144c2af06f5086e10d8b6683ff2d940ff8136822b142402b84bd051204521eccb6b06ea2c4c3e7846308bd04ae095848c81932cec064437b833e111c1bd408b8c06022a1ebc2d70abd0f3e5b1886d079d0f562fb863883ff236446d887b0f4a07fc04c43d385ae001a019c03306d10f3e3af879e8193271406443c98e5e2ca45268aaf13ba1ac21d6cb651b520eb21cec3fd050e0e721e2cf13074e19c21dfc25906250eee36881d902010eb60ec869a87371cc4213437f8b5a20021bdc19f088a087a06bc0d70089066608984570c120dea0bcc02102f100766908b61003a06620eac53f0f9207521bdc73715761eba1bbcb290e6e21ec289435d93ba07a21acc3a705a50c9e5b58999064d0cce760844309490cae52688c483e7378c5bc80a503e60eb2193c65908f90c366f18d931bee163c5b185f500b905e600c81790f110bf62838248831f364c685818f073509ae6908b611a1610446f1822504aa14cc1358033061a1ef2080cde31b26132c6f58b63010e014c08042a1855e00bc108410190661b946f186a710661a0408042939e36) (ReplayFast.packedGroup 6 0x37dc07783d91e360a9c3d5833708061c1414181db02aa16840288298812f0d24200815b0522142411c817a81073bf45b58041067e10440008de3044a36542658b6f16c238842e68b6706923cec5b28ab10e6e21ec3b384530cf601dc7c680030b5a2cdc59d83b7119609840148415082200046f182251b2a132c12a8e2104263c4c79d83a302fe0aaa014c3f30e6e2ac45b689dd11fe23cc4838903058a0a5c02285371632116c21b84410649000e7c68b6716ca1d9c43d867b1b2a369c25f8ab11dfa2dac20880011bc608942658e210b9a3c4c5b689dd04360d743e184a91d82105454b86f51d562c946fb817f0052098434c83e90ce2223c3d58f1b066e000c201407796de2d845b38b650ece2ac439b887b07660d242008b6d06f61634148803503fe1384185404180022db45b48b6101322d8c0a88b6f008202c47c68b670822378c1128d950996095471082131d7e3aac42e82fd03b200d410d8da9097e002c0c580dd0d323cec4ee845900ee2cac195832f03fa0f143d583370bbe07dc15181ed068622247bd407780822da45b7834900022db45b0809916c6054405884271f1a2d9c68584111bc608946ca84cb04aa38841098ebf1d56217417e81d9006a086c6d484bf0016062c06e8699155e100479d89dd007207f41e287ab066e020c03d853b08123482020cebf16de2d845b3800116da2da47558de316c602640ec8151006a086c6ca8da9097e132c005818b0d32169c0178aaf08220894710825505fa0d242008f1303c63cec4ee8b6b1dfa0b241f4804100e6127446c876d040e06cc04b8b6f16c22d9c0a8803500022db44ee8b69008212743b78aaf00e6236438088db0f0a060410381b316c61db45b581bf1e26378c20882251c423654265825505fa3bf404c81d9043636a425f800b1d560b241f48ebf03161a642d3802f069210040f18f3b16562c645928277111e3c6c15387ab066e020c7c6822f01c600340de807708fe043c04a820b029a0b8c17083af0a85025e04d858d01c600340de8077021e025410582e305c20ebc0ca40839e2603847bd407781c606f404a80f301e20ebc21540419e2600046f18411044a2dbc5b08e211b2a132c12a82fd1dfa2d8c04c81d916ce2db45b48151006a086c6d484bf00163aac16483e916d63afc0c58699005e0d242008f3b13ba13b403b800116da2a4c54b84ed1e26378c6858411044a38846ca84cb04aa0bf477e8b63013207645b38b6902a200d410d8da9097e002c75582c907d2062c79d8b2b16322c9422880411f1a04442048d2080ef026c2c680e300821e0c26281a3010601dc04b85f10195026e7898f8d06561ba4197843c80730c0c41a81bb029e00e2020c00101322dbc1a48b6316c2057c04d81fb069602441428487070e083c10a81a30bda01040c8415f9e2600046f18d0b082208945b78b611c423654265825505fa3bf45b1809903b22d9c5b68b6902a200d410d8da9097e002c75582c907d23cec0178f7b0bb2038c75f818b0d320d2420081bd0be2067404a8265106a068c6fb888f1e360a9c690801d0f5614ec06985a1059a16cc0aa815e831738840c4c6890b69054620880011bc608946ca84cb04aa2dbc5b08e2104263afc5b38b6d16d23aac42e8aaf05fa0d247898f3b13ba0edc2ab837b16d63bf47c6817d00e6236c46c8785030206fc083832b0dd20cbc31883a2820f2c645928f8d155e3c4c4ee8277020e18c452383a308fe0114374815111ca07720c0cb6710e6217c23a417d9f1a10440008de3044a095471082131d7e2db45b48eab10ba0bf478989dd030200045b68a93152e10446f1822504aa38841098ebf16d23aac42e82fd1e262c645928f7b020e13946fb8645059220cc1d183e90d3205f20c0c32b0dd20cbc31883a282fb3c9c79486950bb226cc14641079e26135c13b810680431cd431d4019804200640c041318b4e00040f183e30ae60dfc098415d96d20ff41c683128293062c2bf832082771a4c1544131856e0bc208cc2ab0745013e1fe8b6d13ba3c9c79486950dd209344d9835b03160c84076804f04b2120c29b407183fa01c41cd41159dfa090c78d82a701a61eac1f282ea82233bf41218f1b054e034c06b41078c620e8a06ecf13074e0f7c19f816881b313445b340d78f5610ea069cefd072d033e5b684cb060a36542198da8802b13dc18a40039e261c141418237043100065b78b6700022d84001868d03ca060c5b48aaf01a6033c5b68b6700061a3c346843900022d840f2818316d22abc19e83e300c210fc01a8389082622fc28a856b081e0f2400a8b290552292c1a8401596ca005406640d396c61d6c06f805b09262db2067cb6100022d9c00181e503062da40a48aaf0d1a2db47bd83910312016c7558d95019e035c6fb80d281af1664001cb6708f6000c23d80d901ad000e5b1810d006a2cdc0018b6c81b32d9c01a8b3716da000e0008b6105f62da421f8b6710f62d94001856b06fa26fc43f88730816005412b40d79d56342c2088b6708f621ec6d483050b2a097c71083cd16ca07640868d9502220eec109863310c60b1c3b6877110fe21cc1258d2116c210fc59484e900023cec5b68f7b08b2277406c8df70f3620cc30b80d3067e0abc202805701ae3bfc06e82af067a0f8c15684f302f903767c684070d32183c09d81d50665)))) (q (q (ReplayFast.packedGroup 6 0x10446f18225089e3b040448b6d13ba2ac439b854f008a01dc0a440899b520c1412a85cd0426172c1d186311d56217203bcb2b0ab501ae00a8b6f16c22d9c3ad8049080a0d240e1804f00ae2db454c89dd04660ee408681930112120c0f280a903460c6418d85fd0c520bca027c049009e10440008de3044a0da412a81a9002a2d9428d8da716c22dac024804d1b2612fc005827905f22dbc5588b6d13ba0ed42d687531dfa2a6479d8f1300ee3e345b38e2109ba06fc59d82c1031209842e38118809b2dbc5b28ab116da27741da85ad0e6e1d4c2028a990692108c5b3823f07e6137443381bf167615ec0b3877b08fd01265b58b6d002a2a644ee8b69009a2d9c3ad83ff009101365b7800116da27745b0801516d203642d684111bc608945b5801d1b26132c12a8aaf1d7e3bf454c8f3b1e2610041a4837b16ce3884465823f1f1a0c8c3ad886707fe06fc0398b3b04260bf469083f3025a113c755885d02ce1bec3ec8045033606044728da9020e37dc76b818f0656001444286e907be1032024c379089d00765b48aaf16da2a645b789dd16ce08cc3ad886707fe1aac0df8b3b089e1a3432985191196023c1f9878b02ce11fa00acb6f1e762d840008b6d08b210446f1822516c636540f184cb04aa005402483e30ad615cc19e8e21006a169c2e6821301960cfc202804d03b203847c680e71d8210540778da9097e002c0c5862b003a00542738d0b082200046f182251b2a132c12a8b6116de0124710821301ce3b045b1804d03b2078c2b580350b4e032c20280e101de36a425f800b031618ac2e684151f1a060c061833f16523cec5b684591d563dec34c81fd07ba17642ef81f7054607b41a188890f560d6403d853b00d6022c2b981e3063a0d6c15b8095073a029a045c31304b2142c26d805d1a41007677f8f7b080e226c0458d0b003903be000857316da277440088c3056e0efa073c00116c22dbc5b18049019601340708f8d03b20cfc68584111bc608946ca84cb04aa388410985cd16ce15ac01a80151e762db422c83c90436020c26d8da91d563bfc25f86331ef6002c0c58617080e183c02e8d2081c30cf41f180e302b101360658b6116de01242b58035002a2d8c5b28263026209bc02640cb882200046f182251b2a132c12a8b6116de0124710821316ce15ac01a801516c63cec5b6845916d23afc04c82fd0792086c04181d9065e36a47558eff097e21747bd800b03161a6420380b11f1900b65b689dd118609640da8313034e06e424588cb06ae00b416d82d90329020e1bc8b6d04e6045c010404996c20124202833f002a2dac2738efd165210440008de3044a3654265825516c62dbc79d8b6d13ba0d245b38e21008217341098ec1082a013c0ec805f1f1a032c2d684231ef6020c3ed8da9097e002c0c4862b0dae0f7475585d90d320d3c1af40cb96c200545b380410092013c02f8b6303b23b0420880011bc608946ca84cb04aa38841098efd00a236a425f800b031618ac36b8eab16c20054024804f16c607645b3804100be2dac27384110002378c1128d95099638842e684151dfa0a540288da9097e002c0c58f8d1d820cfc79d8b6d08b21a6444782d30f560cdc2ef81f7054607b41a188891ef5020e12c81b51306106c189406b83c6161c0ae8df706320c6c0f9405196522db44ee8ab10e6e230c2a7835d0bca260c501842e809f2d845b78b6700820d242028b2916da27745b28ab10e6e21ec3b383b30cf6221c02685ad08460dec1f988c309560c1c4c1812e809b2d9c5b2876710f619ec558873708a62ca45b689dd150a1f0c08e86f5041a013445e813a809300545b08b6916ce01065b78b6d16d609cc1bc8117004216b445f8aaf165227741a488cb06f60fcc12b829d09c6113c0408a03140a0c9c3644021955e2ca44ee8a8d150a236c02d802103cd00567558b63008200545b08b6f00922d9404b8f7b1a16365426584110002378c1128e210b9a095410981d90ad600d46d484bf0016062c2e38f8d074e0cfc1a48f131e762db422c861702d217642ef81f7054607b41a188890f560f140fe86990c1e3b04213805d1a4101265b78b6116ce15ac01a834907c60f2c000857316da04c43b3837f06ba09a4137846d09da1b74446813f00910056020833f082200046f182251b2a132c12a8b6f16c2388410985cd1e263cec5b58efd0106025c7c680510b5a013c0008b6100822dbc02885ad11660d2446583e116c6020c20080971f1a015c77e8b6b0822378c1128d950996095471082130b9a3c4c0f18f3b16da277455783231d5618cc0358b2b0b160cac6fb86e90c8a0e8c06a88331c160b9405281c705020052035c4110002378c1128d950996095410985cd0c662abc7c68b6316de0d242008f130196015c5b689dd1e4e3ca434a824d0e4601ac02280e70d81032e1d180d51bee0012027cec1082a013c1d186311d562172028cb6116de010404180971f1a3bf45b5833f082200046f182251b2a132c71085cd1e263cec0288ec1082a013c1018df71d5600046f18d950996104411282550426217431886710f560cdc20187051e36223c34c800480a33c4c68584110002378c1128d95099609545b78b611c42084c2e68b6716da3aac3198efd16c6020c0ec821b1b5212fc005818b01aa0fa45578041012e0c8c7c68f3b1a42) (q (ReplayFast.packedGroup 6 0x3e3471084110002378c1128d950996095410985cd082a3b04789801d16da2dac77e833f1e7600541b28f7b009a00045b08b6b16ce007422385990006007c02f8f8d1c4210446f182251b2a132c12a82130b9a10547898057080a3bf479d8015039e008c59d8b37008e21ec3b3873715622db4177834708ae044c3d78123024e04840ee813c808f0e8c02382aa809b36a425f802b05560fa41d185d9035e223c44d8df7046d008e3b3801516c605145b689dd03d211b42768467069a06e43ef401f9c42342c20880011bc608946ca84cb04aa084c2e6801516c63c4c5b68b671dfa3cec35b8365039e2abc755863300463e3419184a5003e00d410d8da9097e002c0c580d507d2348402e860f02363c6c15387ab066e100c14185a11bee0a6200fc015039e00045b68b6300463e3471084111bc608946ca84cb04aa084c2e68b671d5618cc7898b6b1dfa3cec35b801f1ef6011c06a83e9074617647938f2913660a343078885009637dc1d6404b96da1d9c43d821b16762cdc0cc40479b2a132c35b8de3106637dc322402380062d84017801d080a0d240e1805716da2d9c00a80bd06f61424148810b02ae17c401a831502d6086c0d586da80072db45b58b67003a2d8420289dd16ca2ac439b876710f60ecc0018023076a1aac59d837b008d008e5b18b6716ca1d9c39b8ab110f615ec00a81ef028a000c00e8b61076619e45b681cf13ba0d240118029098e230c0288983006a0f6a001cb6b002a073c5b28ab116ce1d9c43d867908ae10440008de3044a0da412a8da716da2d8477e801d1e760d944ee8f131c42173410980230006105402686ab1b260dec25f8f8d00560462001c023082200046f1822506d209545b08e21042617347898b6b002a073c5b28ab116ce1d9c43d867908ae1cdc2bd801d0766369c77e833f1e760d945b18d95028a07bc25f802b0b8e0aac0148f8d000600d41d14029880a0d240e1837b073e19dc2d381c7092211da011cb6116ce2d943b3887b0cce2ac433c8b6b003a241c0ff8263031a1664223837b166e00a200ecebf16d200045b68b671d56378c5b0801d0ad600d4067801506ca38844ee8aaf0d56365410d8da9097e00ac34c8411044a0954109885d05fa02645b18145003e008c2f685a30b4e3cec22c80b11f1a012c04183c104ae3bfc39c8a4f02da08a40bc84071ef5012e00a81cf00022db45b48aaf16c200744ee8b670ad61aac5b1809901620c8c2528f8d074e3afc7558de3006a033c1b28e211b2a342c10d8da9097e00ac34c8411044a0954109885d05fa3cec35b8f1301ba3484204839b078a1eac19b84030e0a3c6c1bb8df70d7100765b08b6900022db45b38eab155e3cec00a8365039e277422c8d0b0822378c1128b6b1dfa012c54c86ab0eb6219c1ff801d089e364c34687d906f2132c0968f1304aa115c1bd8e2103363e34191821305fa36a469084a5040608ac02e82ab0229012e75f8b6900022db45b38eab0822378c1128d950996095400a8e210426217417e8b6316d63bf45b08f3b0d6e0d940208f1300963e340358035043636a425f802b0d320aac13f8111110a37dc1d6406b802a073c0008b6d16d22abc0258323094a3e345b38b6b16c201047898eab1a1610446f182251b2a132c12a8e2104260bf477e8f3b06ca013c3b3821b10f62cec59b819907460aac01580531a41013e7898ebf082200046f182251b2a132c12a8e210426217417e8efd16d61adc1b28b6d08b236a425f802b0d320aac13f8115110a37dc0a3404b96ce00045b68b6b16d22d840208f131d7e3aac2088de3044a36542658255002a3884109885d05fa3bf479d86b706ca073c22c837b006a3dec10d8da9097e00ac34c82ab04fe176402588851bee051a025cefd04863c6c15384250f560bfa024c3a71e261a6415583f88057002c0c4401596c22db45b7801500560f8c2b5833d006a08cc0868b69080a0bb2023c37916da2a640df83ff10ce1d6c59489dd0e6e17cc18487010392116c0a1402b96da277400a8a9916c22dbc024804f16ce0ffc3ad804b16d60de422781bf10ce2ca4202834900be00ac2d68b3b084608fc1f98167008e17dc0d088bd00c629b4521404796d62db400a8a9913ba2d840248b6f005616b40e5834908460fcc202823f0096013c5b3837907fe219c02b8197028201ac536848300c60584023406b96da2dac00a8a9916c22dbc024804f16ce06fc1a4802b0b5a108c1f98b3b10ce101411f81670096070c4ee83ff0eb60de4227805f00ae01140a48259036a03ec189850f0496091c05181350a55011e18f857080572dbc5b08049080a0d240e1804f00022db44ee801515322d9c1ff875b00962dac1bc844f00be219c5948057077204340c98545090607940da8249071e0c7c1ad81c70a1609c408180fd0376091c02387dd0ae21b6c2b28479005612ea025c04f16c201242028efd16d600045b6801515322dbc79d89dd1a1610446f1822503523c4c04b83491f1a2d9c7108867037e01ac2d68b3b084608fc1f98167039611fc26d86e900ee1f64147819b0f161ddc7558da91a42364c6de83cd02021364043804b04f218cc03e407796d600045b68015153227745b0804916de01ac2d681cb0dd22d9c0df8405069208fc59d886708460fcc0b383ff0eb6388402780971f1a3c4c19f8efd1e76) (ReplayFast.packedGroup 6 0x17641af87ab078a07f434c802b0b6a19941d6846f0725001e0fe832900e1001600182af1d7e00045b682bd16d22abc5b08b671d5638842088de3044a27740398a991b2a132c12a821310ba0bf45b183491e26026415a8f3b16d63bf400286b71bee19144198699055609fc0038455038a18643b6800d075a3e344428110800f000c1578efd16c2388420880011bc608945b689dd16d22abc15e8b6700e62a646ca84cb04aa084c00286b7013237dc32288330556073c5b582fd1d563c4c79d819f1f1a0e8c025804e800b00045b68b6116ce2dac77e8de30822089400182af13ba2da455782bd00e62a646ca84cb1c42095417e8b6303c602640ec8eab09da0d242008f131d7e0ad479d800508aa169c0e286190eda36a400681b1097e3e34101800b00560b2434c86710136035c59587050072224a002c00116da2d845b38b6b1dfa277400182af16d22abc15e80731532365426580991e76067c0be400396de00740018e21082200046f1822516c215ac01a80cf04aa084c00a8365067a06940f2810d1b2a008c6d484bf00560014760862b0b9a171c5b1801f01c23e3402b833f1e761adc5b68459074e37dc0a38885113607f420f800701fe03a46908d350035001e19f8f3b0dba09a41438f7b0ffa101c0038efe800b00740018e21082200046f1822516ce2d842b58035019e173412a8213002a0d9419e81a503ca04346ca80231b5212fc01585c716c6007c0708f8d000a0cfc79d86b716da11640418eff1d56185c6fb8147110a183c7bd84068047000400e800316ce0cf45b081a503ca15ac01a810d16c6007c07080050b4e10140e1857316da27743b3821b06fe230c236825904460c4a00fc005165200740018b67067a2d840d281e50ad600d40868b630b4e10140e180010ae62db44ee8b6504c62ac439b876710f60dfc25487c3076611b437a8223073d001600e80031c4210440008de3044a2d842b58035019e0954109833d034a07940868d9516c6173419f8f3b002a1adc5b68459003e03847c68df70c8a20cc2e3802316c2007400f805700062d9c19e81a503ca15ac01a810d16c6169c20281c3000215cc00a8b6d0ece21ec10d837f0bba11b403682230009008e6d483ad1a4222141fd80dd0046342c20880011bc6089406785cd04aa084c35b86451066171c1fd80dd1f1a0e9c789836516da109c755829902ca0ddc0fe8359082d008e760889b03fa0f143d583370bbe07dc15181ed068622247bd401f802a000400e800316ce0cf45b081a503ca15ac01a810d16c6051471084111bc608940678255042636542e685a7080a070c1f18573067e3cec1b28b651b4e098c55887370ece21ec1bf84bf1d8210542bd83b308da3aac015862b03de00a4111806901ba3e34178804906c23bfa00dcec1067e000435b83651bc6342c755838b00f60d6406b87051bee16c2002c1b90411000e00e833f1e76000400a86b706ca073c5b689dd1a1610446f1822516d63bf45b0840516ce000c02b800509ce0de400f8a990eb60ffc2278ec11d56006c01a80cf086622940c98e21021a09546d484350b9a084c0f28701023e348418f85cb10ba11a44538631074a0a542b880d1010e13644198699111e0b4c011801f16ce2db40028b6b16c2000c4ee8a9906f21d6c1ff844f00bd008e7c680d70e0a1694033838a803700045b689dd003e2a645b38b6b000a0de43ad83ff089e3b042738b61003a000c77e833f1e7600541b2801b1a1610446f182250692017c2cc84471c423e341f98f7b004634846d483050b9a172c01684110002378c112830504aa084c3188eab10b900b614a85d906be1eac169888f1d561a6401584d901a2160a00fc0010006005471084111bc608946ca84cb04aa084c2e68b6316d600142738b61003a2d9c77e833f1e761adc1b280411d82017c20a8f8d003e00d40288da91d5612fc42e802b0c621a6414a888f05a61eac19b84030e0a16941c588851bee0eb200fcb6100062d9c002800116d6010402f8f8d002a38842088de3044a365426582550426173420a8ec109ce00742028efd067e3cec1b2802d1b523dec25f802b05560a542ec835f1d560d4a002cb61003a000c02b800116da2dac5b384051dfa0cfc79d80150d6e27742088de3044a3c4c1a48e210386001454c875b037e007c760805f1f1a013401a85a70d56033c14f8aad090609542e6831b0426172c1168eab1bee080c42e86450c6220cc023404d96c2000c00e8b6b16ce001400f805f1f1a3b040008b6d153206fc433875b1c420d247898efd067e3cec00a81cf13ba10446f182250b32111c16383f31676059c0118da9060a09542e682130b9601141d186311d562172023c671085901167948457065a25744ad87248047219c3ad82c716762db454c81bf02ce2774558873710f60d8c0cd854f008a04d43ec8b2b02c61ed40e482050bee04740a0806e803f2db454c81bf07fe219c3ad89dd155e134422784930d562cec34688f90512111c02283f302cd0016011803516c2000c00f805f1d82388420880011bc608946ca84cb04aa084c7898b6b1dfa007419f8f3b002a073c755885d0c623484023888f0d3237dc00240479a1610440008de3044a132c2e6841507d23e3478d82a70f560cdc20187050506115c2d080d10716014c6fb823680472d84001801f00be))) (q (q (ReplayFast.packedGroup 6 0x20477e83050a6e1bec12a86590426004c5b18d950d5a076401484bf06ea00ac69082ab08120a54121800b0f560cdc2ef8df70752169438283e500363dea009cb6d10ce2a642fb81bf08b61af2007cb6116d60dac000400396de000c0f2800105721b7c5b0400396ce2dbc0018b6510c61d9c1d8400380062da4000801304fa2d8c0078b6b000a089c06f805b00462db2009cb6d0002007c002800f16d6000c5b48273155e2c4c06685ab10c60ae445f8b61005e00b42b7841300261194110802504ea104c4ba834910b500b653f8a8311b6031200fc00f16d6000c5b4800504e627745578b130cba218c5b183cf0e361d6c54c88550fde04b40a588190981003e000836b16c1000e5b3801f16de000c0074029880a00042d58431005e004c232400f80022dbc2d58b65001e00044288b6e801f2dac01d843116c61124225800f16c1007e5b3802901ee03ac07a8005003e0d445b2401f8002007c01a8b6f0156112422582a116c100a65b38b6f005200b40008a8114de2dac32e82b110c600c45b08405006607944248469025500ce0188b6510c6000454083b080632dbc00f8001006a02ac224844b05422d82016c00114ce00a45b5809c801f00041588085042205dc0074029800221445b7401f803e00a401a8b6f07fa181a014c0f7000a03ac5b380f516d62d8c000803b06a22d92011c005079e094200fc001150229fc53b8a6716c621b401a8b6f003e00045b7836b16c1007e5b5865d16c22d9c01d8b6504ba11c41c181ad003e108438083b0803f0004158800506ae0dbc2fb812480132dbc1a48008802b0f1400a400996ce1f240048b6510f6007c01a87670a5d007e5b083eb07dd007615f80350545005634c8f13002a03b47898efd16d619c413682931155006e35f80ac802b3bf406a86991dfa2dac338826d05ee115a006c63f0055002e16986cd054d00160028b6e800f3bf41218f1b01a5001600085ab000e21445b58b67000a10c407c8b60800b001c5b3800110a22dac2d5844707da106415c834907fa08fc0028b6500161d3c4338b610182030c2328b6d10f604d44338b3b166e059c1d0400b96ca2d9c00083d1000e21445b585ab088e10641fe82b906922d8406080c308ca2db424b8ab10c2621ec39b825907660914481853107a60c42003c001000e112415c85ab0896087c5b040079ef6002c5b38031000216ac1a48df704d6342c2088de30352388410982f905aa0ae45b088cb07c215ac5b583ed0802070c77e8d21049e162c5958b6d08b20f447c683b7000e219c5b480051e763c4c4ee8aaf16762cdc191820102ce1294022842904061cdc2ec8da90bbe1364059803303f219c43d5888903e20afc0f683411f461a2c3828f1b0486221418680a509e20882005c00716ce02645b2874f10da0d2400085ab076e0ec2003c0010016001c07c8b60800f000415c8b630b56078c26f81730692088412784ff09e2161c1fb81d3032a001c4658b6080170d2400085ab16ca02645b383b710c61d9c1d84005800200141a485ab076e0432002c005000216ac15c800b0892112c10f8b6080172d8c0f1800102e6137c1a482b90b5608842788b61030e232c5b583e1004a0b8c127819503a604ca003c3e305c614e2002c349000216ac5b383b716ca0014433874f058d001600280010b5611241a4844b00ca2d82002c001000a21445b583fd0b56111c5b28b6706920ae424b8ab116da0f44309825910f6091402c890307ae0c2a002cb6701322d94001c349000216ac1db87c90a4100065b78003055e3afc0008b6d057a2da4557809916c20ad415d80a716ce3aac4ee807315322d8c71084111bc608946ca84cb04aa084c42e82fd03b200141e48f3b08b2001c05a82e90252038c09f8f8d0bd60b3c6d48f7b097e00ac34c81fd001600045b689dd00060aec1578b69155e0ad405382bd01322d845b3807315322d8c00380b505d204a40718f7b1e760e9c00283c9027e0b3c6f18d0b082208946ca84cb1c42095417e8ebf1d56084c42e81d90bd636a425f802b0d3207f41ee85d9058a2a5c06488bf02a63e3404180351a420d7c20487ab0a760ddc1ac400b9dfe096c22a8406800f00045b689dd00060abc5b48aaf057a02645b082b505762d9c0398a9916c62a5c00280c9058a2dac0318379010600d413381b701c6068412b8081149218345018a0508b619a41e381c1064d00165b78b611e26000c1578b69155e000404c8ebf056a0aec79d82bd16da277422c84111bc608940538b671c4201cc54c8eab16c63654265825504260bf442e8005074e02d4174812901c604fc7c68007039e1adc1678df702d219144198f7b0d3217640fe85df078a1eac444834307ea0d7c0f684550545001e0008003055e02645b689dd16d22abc15e8b6116ce01cc54c8b63056a0aec053800505d2038c7c68ebf1d5638842088de3044a365426582550426217417e81e31e7611646fb8645001611542d38619075a16d434c80dd1ef617642ef81f7054607b41a188890f56001c1e2400b8002378c5b689dd00060abc5b48aaf057a2d845b3807315323654265809916c60ad415d80a7000a02d409484c3070237dc322834905d2038c7c6813f09da148c1d38ebf1d563884208822504aa084c42e82fd03c607642008f131e7614ac1e183991656162c7bd878902d2) (ReplayFast.packedGroup 5 0x2da45b38e21001a0074009400d96ca003468f80b9041601e400b86e104622abc0634021800a008401a8b6107d6024a010c01d001e2d9c1bc801d001e2db45b4827316ce081c010401f8586082a008cb6116ce00743ad8b6d16d2005c008401b803a348406d80131b51005e00280b90c0900365b28da903b20032000c005011a15cc5b3801700020cf41f38aaf00062d8405c801b057a0ad415d80a716da27740398a9905a213b45b1803d04de0db405082e680370cf400280af16c1005e00d8b60800300045b080b902122d94009cb6f00262da4000803716c1004e5b6801700020fac01a809316c1003e5b6800f16dd00465578492801f2dac0078b6316ce0044009801f16d200041578338803f27742684013800200d416f83e7067a01845b48aaf08b90046000830e801f2dbc0118001000608f4007802516ca00440a281d100521d945b6801300aa0002009c23316d100460008b6b0006023411e801109f2010c1f88573004e004c00f8b60804f0cd45b5400f806a003a012c00316d615cc000823d011a2004034800100062dac2b9808d07e22d840128371066a004a011cb670056008c5b28027057a2db409b82af16d1009e000800316d62dbc27c80110ae600ac0118b65047a02341f88043067a02fc1b380e5100201a410e8027030a07d2015cb6f006a003a011c0230002000c0b8823d00522dba011cb6b00020fc4301816f02e20cec11e8b6f0022008c5b0402996d602342b981d700d1003e0018b6b0662000400884f903be07ec5b583350ae6000429683ab001e0dcc014807509a900a65b583ab00020dcc05f83bc804b010c11e8b6b002202341f884f90729003e0028b6b07ce0234007401b800a16ac05d401784362d9a008c011002e006a004c00903ed008e05b8022803b0094002c005000100260f6801c80070024001402596de16ac15c813916c1008e0ce8217007d007e05b83008027004c1b340058b56001200dcb6b068a0bd2009c09f02e9003e5b58573066a0d9a005c25505f9001600083d10692000c005809916c210140078b6500020ae45b38b6d000a004c5b589dd15621d9c461873710f609641d985310622232c16b80248027000c005809900020ae45b08b6516da0f8c08280c3018211943878317165609a414587371562207a007c00b16ca00141208b6c80172d9c0078b610016000415c8b6900fe101401d843103d608d45b18449089600bc053851f033a0d5433980910bda122a005c005001e2d9c1bc8b2900062db44ee8b6109ce3e340008e2108b2342c2088de3044a08ec45f8aaf04e6167414e825701920f2422188651e760dac6d48701094a)) (q (ReplayFast.packedGroup 2 0x7646d4801d1e76006c0018de31c4236543848225001600847898b6900023bf43508213001a0aac1f485d916da37dc75f800f08b23aac34c80150f560b2c004834311120acc7c6800701c6005c68f863f028e08dc44287050032224a00bc00507d602e400f400d80222d8c002804307d6365400d80031bc6) (ReplayFast.packedGroup 0 0x2dbc0008005006e2d82000cf7b003a004c0088b6316ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4088004001000008000006000000000000010088020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4088004001000008000006000000000000010088020000460000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4088004001000008000006000000000000010088020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 87, 91, 100, 157, 158, 183, 204, 218, 231, 235, 242] 0x4088004001000008000006000000000000010088020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j13.mp hpred)
