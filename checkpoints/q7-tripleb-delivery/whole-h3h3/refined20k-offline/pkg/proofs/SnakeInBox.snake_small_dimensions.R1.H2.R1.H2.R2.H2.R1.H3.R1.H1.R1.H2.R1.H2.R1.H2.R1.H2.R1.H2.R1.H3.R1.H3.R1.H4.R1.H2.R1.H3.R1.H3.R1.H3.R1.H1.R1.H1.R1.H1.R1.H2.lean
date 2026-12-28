import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19a3144684d)) (.fork (leaf 0xd619431823) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3945a8a5)) (leaf 0x1b62744d81b))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63dc798e3)) (.fork (leaf 0xf21d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc037e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61bc3686b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x18620c21803)) (.fork (leaf 0x15623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea15429845) (leaf 0xff5f725e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xf61cc3583b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf0dda256)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x142854))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a22c448889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10a60d418)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0x138840))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb155b2b4)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe95cb252)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x140850))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xd159b244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e27c4888f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x131832)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c69853)) (.fork (leaf 0xd219c32829) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e88c)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x87)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf95eb25a)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021c434851) (leaf 0x146685508))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x110619268)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac31823) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39867) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcd593242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd260)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128649276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdbdb035e)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xde1ac2784b)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613424)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1b432825) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x14227c4d81f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43a869) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xed5d3254)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d2394718c5)) (.fork (leaf 0xda1942682d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd4da2246)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xea1941a825)) (.fork (leaf 0x19e27c4780f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10760740c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63746d89b)) (.fork (leaf 0x1d21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11f88e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x19224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x109151) (leaf 0xfc5f13e0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e61dc39853) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba372)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de33c5788f)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x10218428821) (leaf 0x1358ba)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1288a0)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61b43584b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x19222424809)) (.fork (leaf 0x15a2744688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1005f93f0)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234466891)) (.fork (leaf 0xee1a433827) (leaf 0x126645274))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1021f43d86d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12c828)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbe15c27847)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10c611266)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1b432825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x106a0b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xeb5cf252)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846e8a1)) (.fork (leaf 0xfa1b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd2d9e33a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1422741081d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x105e04406)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21c434867) (leaf 0x13d84a))) (.fork (.fork (leaf 0x102139) (leaf 0xc3d802fe)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x6a054)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xfb5ef25c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb836e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3344e88d)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11161b268)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33857) (leaf 0x148860))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe7dc8250)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcf597242)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1541a815)) (.fork (leaf 0x19a2744680d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff260)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc05792f0)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c460881)) (.fork (leaf 0x2022043f861) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf75e725a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1d239464869)) (.fork (leaf 0xfe1bc2782f) (leaf 0x145683504))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb2362)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd219c32863)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x10e615428)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11b806)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xeedd63aa)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21bc35867) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd65a5348)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1622b41882d)) (.fork (leaf 0x14224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10960b414)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1d21a432849) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc758730c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11e23445883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12f8ae)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xf21d439855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe2dbe37a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xce19431843) (leaf 0x11462126a)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344684d)) (.fork (leaf 0xd619c31843) (leaf 0x13683c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1622bc568ab)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21d42a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c1380)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61b435863) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1322240c809)) (.fork (leaf 0x15a2444688b) (leaf 0x151872))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xffdf825e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xd219c31827) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xba56d236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x102a03) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf1ddc256)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x12e25449883) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ae0e41a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1a432845) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb255d2b8)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea5cd252)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c336)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x105603262)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433849) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc357f23c)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5702e)) (.fork (leaf 0x18622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12e8ac)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3946686d)) (.fork (leaf 0x1021c428831) (leaf 0x1448d8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b736c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f44087d)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x110e1a268)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19431845) (leaf 0x1378be))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ba36c668cb)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xe75c7250)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xce595242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xba1540e815)) (.fork (leaf 0x19a2b44888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe260)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbf57723a)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023fc60881)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x102145) (leaf 0xdc5b1360)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb215c2a853)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10de14426)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19422825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb6565234)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e434859) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xee5d5254)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da39471865)) (.fork (leaf 0x10616d) (leaf 0x141852))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4246)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xde19c17827)) (.fork (leaf 0x14224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x108e0a264)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1d21c434865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc6d8623e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x19226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfcdf23e2)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1e61cc31833) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe25bd24e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1be35c4f897)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x113e2026a)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe619c31823) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc5d8b3)) (leaf 0x17627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ea1d432855) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe65c5250)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x121812)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1308b0)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234466891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbd5732e4)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdb5af24a)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda19422825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021e43b859) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12a8a4)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x123896)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xda19416825)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x106e06262)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21a433829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xc4d82302)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x13224444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1e61d439863) (leaf 0x14968b514))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b9370)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2bc4f88f)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x111e1c268)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3446788f)) (.fork (leaf 0xda1a432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3cc728e3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc2b837) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x129822)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43584d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122894)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2444788b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x103e00260)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc157b2f4)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x85)) (.fork (leaf 0x2022043c841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf85e925a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c436869) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xde1ac33863)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1348b8)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13a844))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb8569236)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12b8a6)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3582f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x124898)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x720dc1a833)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x109e0c416)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc8589310)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12620c09803)) (.fork (leaf 0x15623445883) (leaf 0x150870))) (.fork (.fork (leaf 0xba15429845) (leaf 0xfedf625e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe35bf37c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c5d89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x114e2226a)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac33863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63dc798d3)) (.fork (leaf 0xf21d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe45c124e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1b43584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x12222408809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x125643274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb9d6c236)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf15db256)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc35867) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b7))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ae0e264)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee19c2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe9dcc252)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be35c6789f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10113f) (leaf 0xd1d9c244)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1318b2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a433865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc2d7e23c)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5602c)) (.fork (leaf 0x14622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12e82c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x1021c434831) (leaf 0x144858))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b724c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e440879)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x110619430)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xca18c22825) (leaf 0x13783e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1a233c668cb)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe6dc638a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcdd94242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744888d) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11d88a)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14c868))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf55e3258)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e23a472869)) (.fork (leaf 0xde19c2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdc5b124a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c2884f)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10de14266)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb5d64234)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239471865)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd55a3246)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x12223c46889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1328b4)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc658523e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x15226444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfcdf225c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61cc31853) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12781e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c31843) (leaf 0x11762744c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63cc718b3)) (.fork (leaf 0xea1942a835) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe5dc4250)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac3184b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcbd9031e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744688b) (leaf 0x152874))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x130830)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0xd219c23827) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1021f43a86d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12589a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x13a2644a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021e43b869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12a824)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x106605262)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21a433849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc4581300)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x6d05a)) (.fork (leaf 0x18628c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfb5ef3dc)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe05b924c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3345688d)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11161b434)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f63cc6d8d3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33837) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc838e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122814)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x19a2b44680d) (leaf 0x154878))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1035ff3fc)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x13c848))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5)) (.fork (leaf 0x2022043e841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf7de825a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239454869)) (.fork (leaf 0x108a0f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdd5b324a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xda1ac32863)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x134838)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb7d68236)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12b826)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21bc3584f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x124818)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x109e0c264)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc7d8830e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11620c05803)) (.fork (leaf 0x13623445883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63d4798b3)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe35bf24e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c4f89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x114621440)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619c31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x128820)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac3184b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x15222414809)) (.fork (leaf 0x19a2444688b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xffdf83ee)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xde1a433827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021f43d875) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1942a845)) (.fork (leaf 0x1a625c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x133836)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432825) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xeadce252)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1da1b435865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd259d338)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x105e04262)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21a433829) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc357f2fc)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x6704e)) (.fork (leaf 0x14624c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfadee25c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3945686d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdfdb824c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc4087f)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x10aa13) (leaf 0x110e1a432)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca19431825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1be36c678cb)) (leaf 0x1ba2844e895))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10114b) (leaf 0xe75c738c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xced96242)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13a2540e815)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x102dfe3fa)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbfd782ee)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023f460881)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12d82a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0x109145) (leaf 0xdcdb224a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20238440861)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10e615266)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e42c839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d53a8)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c62865)) (.fork (leaf 0x10a16d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10960b264)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e434865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc758723e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1922a444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12f82e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c4e89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x113e2043e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668c5)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x121892)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2344580d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x101dfc260)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbdd742e6)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021fc3d877) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf45e1258)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdbdb024a)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac2684b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b432845) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd45a1246)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x107607262)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d21e434867) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11f80e)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x15224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xfbdf03de)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61dc39863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba24c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be33c4f88f)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x111e1c436)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1b434865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb0d5a2b2)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1298a2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2444788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x103e003fe)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11e80c)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7)) (.fork (leaf 0x20220430841) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf8dea25a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021c436851) (leaf 0x146685286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12689c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10fe18268)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb8d6a236)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xf05d9256)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea39462865)) (.fork (leaf 0xe21bc3384f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd7da8248)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10a60d264)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x107169) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x14620c11803)) (.fork (leaf 0x13623c45883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfedf63ea)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe3dc024e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x114e22442)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35c22f83168a2b25940b184c70379137618684dc8a0724e43a244f3810a03aa277c1f7050d13ae1e183bf062d13961e08515076906fe0df896489c724f449388e9129d138648d8a1b122d137e04880ea87ef0fdc27b44dd86160c1226bc113022a0c5a26ac3d1010e039a260c35306b20c5a25dcdbd1b990f761ee8c3a896f0f7461c44b587ba30da259c3dd18690d0e1a18b54892f0d0c5a9448386862d42240c343169d11ee1a18b4c86fb0df45a3447986fa2d1223bc37d168511d61be8b4088970df459f439b87362ca2224c39b164d111e1cd8b2488770e6c591443387362c82212c00b163110861e48ac488370f24561441587922b02208c3c9157d103e1d08aa2874f0e9c54943f1874e2a421d4c3a915090f3e1d48a82870329d41e7838114cd0fbe1e78a6282cf257c0b340a192be028202cc95f00b10fb630589470ef50fae4b384c505d60d121f4c6630cca25e21eecc2f000230c21d7c7530eaa1d5c3ac8319074b21244268978837b06f44b243a3863e21844b4808701010e6e58e8321163d0df659d8b3d02cb1a3c0b2896486db2cac4d78b2c86872d241948b4a86832c2458389a915bd03ce0798af28017002c5818af30686002c1e383c916060d0455a8ac515ae002c1e483a116060d045828aeb15da2b7c5698ac307ba2aca1a1cac9134e2b2a1a0caf315562674556400b87d20db41e48ac7078e2ae41d78aa9074e2a641d2834306fa0e6c1d183410016372c6e48a288017002c51b4341868229121d1c3a3149d0e6e1cd8a5c86fb0df45364343868629f21d2c3a515150db61e483c707420e9c1d48adb15ba2b2c5628ab5156e2ab45528a93150a0fac1c0836d14ca299c5308a55044a294a1f5ca750c6e29c21f4c3c9078e0e845778af115be0f5c56b8ac5156e0f765518a9b132e2a721ebcadf1592268c56543cf879e294418d8a52879f0db452a43c995760c8c55e43c787420ebc55343a1878e0f241d0838106da29dc53c8a7114ca299c5308a550446294a1e4c3a9150d0f1e1d38a94875f0ebc1d483a515110ebe1d38a96875329fc0018a80874f2a3418f8a8e874b0d0c1d08a7a86870df41a18a6a86fb0e6c1be8a5a87370e8c1cd8a4c87470e8c1d28dc91b8e289a1d2c00b14690e8e1a08a4287430d0c1c08a6886870df41a18a5886fb0e6c1be8a4a87370e6c1d08dc71b8a28921d0c00b14650e6e1a08a4087030d0c1b68a5686870df41a18a4886fb0df41c08dc51b86288a1c0c00b14610df61a08a3e86db0d0c523836d06fa37046df8a1e86fb002c516436d868228ea1a1c34306da370c6e08a2086db002c5174343947a0d064af8a388017256c51540098012279c005433f80122794005433d8012278c005433980122784005432f8012275c00540078012270c0054005800a26240034329800a261c0034323800a26140034003800a260c0034001800226040014321800225fc001431f800225f4001431b800225ec001431992c225744ba431792be256c4b9431592ba25844b8430592b6257c4b7430192a2002a17fc94d00150bf649d800a85f722a400542f98fb6001a17bc7d9000d0bd63eb800685e71f4c00342f18fa2001a177c7cd000d0b5e3d7800a85ab1eb400542d38d42001a160c697000d0afe34a8006857b19b400142bb8bde001a15cc5ed000d0ade2f48006856b179c00342b38b8a000a157c5c1000d0ab62df8006855716f400342a98b76001a153c5b9000d0a3e2db8006850716d400342718b66001a125c581000508f62bf8002846715f400142258af6000a111c5790005088600385770009087e00385750009087600385730009086e00385710009085e003856f00090826003856d0009081e001856b0001081600185690001080e0018567000107ee00185650001079600185630001077e00185610001075e004855f001506ee004855d001506ae004855b001506a62a98008834f154400441a58a9600220cbc5490011063e2a38008831b14dc004418b8a6a00220bfc531001105f6297800882f714ac004417989ca00220bbc4e3001105d6270800882e71374004417187e200220b7c3ef001105b61f5800882bb0c04002415985fe00120aac2fd0009054e17d800482a30be4002414f85ee00120a4c2f3000904de1778004826b0afc0004133857a0002098c2bb000104be15c8000821f0adc000410d856a0002085c2b300010426157800882030ab400440fd8552002207cc2a7001103d60bf800481db05f400240dd82f6001206bc1790009032e0bb8004818f05d400240b782e6001205ac171000902ce0b78004816305b400240af826e0002056c135000102ae0998000815304bc00040a7816e0012052c0b5000901fe059800480fb02c4002407b815e001203cc0ad000901de055800480eb02a40024073814e0012037c0a5000901b603e800080d701e4000406980ee0002033c07500010196037800480c701b4002406180d6001202fc06900090176033800480870194002404180c6001201fc061000900ae02f8004805301740024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2022d2c96d08c2169237cc31f010e0ddc04045558642057c09c44e7863e152a150c7a905410ea649488ad12290bde17a82f70752155225fc4bf067211941af84e68ddf0edc4e683b88c43032418f809b06ee07fc31046ed80e602941da46e78776266c1da46e392d621f44fd8884887b10f44b640b9864602e2370c6e312c91b7e00387b087230e444b446dd80021ee236dc33911e51b66462896c8a9b0cfc2a6416782ca059a050c5e501410b0e00082c28b87000c2e146d3910a25aa368c87d12d51b3e43f896a887310e44b646cd864204e21c7c38f12d10e4e1c98968872b0e544b44399873225a21f9c32f07e50e5e1cb89688d470ca435146c9863e0202016c31b005907060e089648d8f220c4b54303800a0c0a21bc43712d910fe21f896c83030ca40c046c58672139a038c00300e119ce19086728563001c15846c390f625aa1a3c34712cd1b06463896c8d7f23244b646bb919625b234ec33f129d0d3e1a78966868b0d144b345c9918225b22abc31f0b910026004855688d711942358976888f1d543a743a9942a2032060c44701822c445898b09160e0d0408d8af315ee2b8c1d4841595922b2c307896a8183105457986bb0d3a03041d48ae5159a1044311809307e20f3c33783ef14be263453046bb882a2bcc34e8adf15c60ea4060cac901822b2a35cc30f06220c1235bc52302c60df235ac96b10f628542d646b397161bb45c6440188020c12350c0090a7e155a337c66f14e5105620a8afa8a6714cc6c8469f8a66363a34ec41515f9024e0498a9e8c47188c557469b83a21bdc4b24699845626c4117435b99420d6c651469797b61d6c5ee469597b61d845ee469392ca1e8c2d086e28d231bd40f78319000a0c5a347cc150f52304a342cbe917b627045ee46718bca02743a2462d80020dcc178458385d6115a281c407098e103a0e1c1c312c910960af879f12c9106e297897912462462207c495139e12321ebc0ef131603aa1e4c5e30a0508462c68808841f08441078304878f178c32243a1829a06621cdc5af06970d2c4b3437d89a617421b6c31b0b0504d6057813506090d0e1e083bd12ed03ce650836b1945002e1b6867106860df41d38b390736106c207800b07420f1c1e48b19160e2c6c56483d701e62b2458380cd153503ce5518ab701e62b2c584862d155903ce5628ab315862b6457580f315fd103e2078ad3084a0d04573441b884a0d0420d8aeb1602002c58d467196ae2d821b6cb7516e619c41b68b648ce30e9c59a8479092e11265ab8b5e874f1124338841516020e9c20d8aec8ce32c5c20a8afb15e62c5458489ab160d10561d38ae915ce0f5c1d4c381159d0e9e1c0840f15a90e0620a86710d0a0e9c1d4866f07011a160498aa08ce3188c558466f92ce19bc53885af14dd19be4b28a7100ae29ba336cc21000e308a332cc5b000a3172331cc69062631aa320cd0d07c6343a31dc63b12da35bc4728d6c8c7735b42538d6e8a6714cc6c6892b1b1514ce299896c8c7336b419f8dae884336d40048db68837103c56c84210c460f1c55a440f883618e4049840e8c73188c55940939536024c54e4637989e0bb4626463182b607240e1462f92ca073402481be8c572f6c1328bdc8c4f14a448946239556179455646218112020230dc96906e60b1c1cc46178fca22342c588088c2b22342cb87e3101117ce494891a85e30b9418782c285df25b417882ef118116262f985890b050aee2eb864705761d2a2f8cd5308d235522f7c1f112ed17b604c83168bd724ac4b645e98c16179e3d186448ba30bac22645cb80a20d1223ec96d000a236423e44a98c920adc32a8318893b127425489768b8f266411645c5828a07240cf45c1849e051411744d781e200ea01bc4d7062e00dc07845bf8a0a094c11545bd92da12941ff843885ff117c230831685f70bec16b82ff12f116ee06180c5060916e624f84ab12ed16de4b383e3069d16d6423885106310c4e1898966856f192415b86448b6702d407a84528b63230c4b645ad910225aa2d5c251062d16a604880e68b4b051c21e45a3892a2744247459b85c6117c2ccc457136a11422c8c9690a920e544b6892b09fe246a2c0c96b128e217c308887a8aff02cc18b452990be14a22bec7e3062915ee4b5885d0fc621f22bcc96b0bf2217c43e45338a6625a22bbc4c5092515d64d981c086930d244b3457397222e9a12acbdb04aa2f722b8c4030adf1314246456d898e12322b5c68d0e8914be499852e8a5b172c296456992ca07144da81be8acf134c1a545658cf219ca2b1c48d13b612422a9c4c50aa515866be83391afd157e4df827e878b338c1e28ce48abb32fc667455b9a320cbc68d45599b2e156219ec33d1b41156619e8d9e8a9315244b443e387c6259a2a8c5510c95155617a82f7100d15464f6864c85a30b442a8455387ea12322a8c7c112d9153e4b384c50695152e2f885c882d3136c0b44549872a271c1cb454792ca13340df45398dce1bac4bc4535867214d229bcd5308c6355229ac49b08b612e427345339b1614346c6433d9b360cf46ce45318c8a27dc323452f926e25e20e2c1c512c910f621e89c7087d146e47188eb0a3625b2296c85f0bf21722295c453139a1152294c85d06290d361a689668a4f0cf429c451d85320a1a28dc3f5092511064b684390882) (ReplayFast.packedGroup 6 0x20bc408489586c20c5a443c49b12ed211e0488846910b056c230852a910705943a6488197b61d945ee487f8a0e153243ec5d70e9d0f3e6638cd719d10e062ee874486830e041a083ce897704941584093897600f4049487b98fe325237dcb8b0df62e32436c0eb01ce1bb4021831690d3354c46d8d5490cf03ac02180e690c725a404683c30a9107465c581d11719218618b8799006a1f8242dc4511396115242ccd371a8d21463b48318909b2e2c37a8b8c90932ecc5dd4847829608a236dc6db12f121065ed876917b920fe0928316907b052c21f42bf8e960afc3a2483b8d16111a41cc1fd03fe0c1241bcb8b0de22e3241acd430a6e1ccc6a58d5b104920ce61e82d1187d208668083d51a05117622e88209063043418248298ea620a2417c9eb101d20b65848b07024604a418b482b8ce60c52268c4d1001120a63ac89788c8f336c67542af855e0a3c370408381061b22153c2a704e2191a413cd4b1ab5209632084b7067a19bc2248559092d208e23583169043116c4bb481f851e0ab4323481d8eae0c6240dc29b12ed206635286a90629205e5dd8bce902b131c24648138eae1d2a402c58d0629200e3df8845101920062e785568b0f161c1b642d38d161d543a642c185a60b043a647ff8c9e27d432442a990120aa440847fb894a168a3fcc59711c620223fbc4cd091917ae3c487e68a1f143c2f547f58f061fce3e8877a8fe30c543eb836c8fdf146429289128fdb11341d881650bca1d3a3f5c5e5013619123f4c7830fcf1a9c3bd42fd85fa25e23f0c19b135a06823efc969059a0efc1cc47dd8bca03dc32247db825a04ac4bb47d98b160db23ebc6b10d5e0c523eac5e5013e19123e9c29305111f4635686ab06291f3e2c6836c8f9b0fec1fc83048f9700c42d447c9827e1f1e0af86cc8f8704fc36647c18d5615923dcc96d0d761afc3df868106310bd635f82f50b6114363de86dc83b3143427d891883a7074c0ec84ea8f6710241fa840312da24a448a44ed89da1eca01cc1cd0072066a3dbc999072d15d64b28575037d1ed627f87b38a1a2452200c3ff08011ec616382c28f5f0ba416147ad828e067a3d5c549081a067a3cec2c9058510360e481cd09d5102e206840b06091e660e481cd062d1e5604883908f271e643bf83ec8a1b24ac286896c8f2304fc0cc43d587aa25a23c7c9e9007a223c0738779812225a23bac8ad115e0c523b9c13f04511dc6131822689c711742898456867f222c19f879509c51dbe077899501d11d9e291816108991d8e091875d811a03aa34fccc519b11a466528cb88cdb31ec648447598f6325a1f8c3f108e919965f08bf48cc72f845fd454b8a962f2a31dcbb7179518e65db8bd08a8b15145d3443388662e0a31bcb691705188e2198b7c8bbf2da45be45d58ac219b45f145618a9619945e6454b8a96198c5dc454b8a8a18ec5d4454588f618e45c9447b886611ec5bf4433889610cc5b54081863e030c043820b010114b637881e70d21136e42d85cf063e177c2a543e7863e1754296437187ce0dc223fc4db08fd07d626d81f480b7136c02d42698a8a09a21c0c3810d3d0f3e1c08af7079e18dc587444b8702112c3118af88a67158429946418c8214ca3a8cd511ac11ce66a78d608e6b35446af47339a9e357a398cd2f1a811cbe6978d3e8e5b33f425a472199c233c238fcce119dd1c7666f8cee8e3732fc6684719993a32c238bcc9f19651c562418c8687bb30041ee471398060f72388cbd917d91c3e5eb8bec8e1b2f645f7470b975e2f0a384cbb11789002e0058b9e8e0f002c5ce469f95ee112a1c0c69f07022b4234fcacd15c910866d28420892f368c21044799b4a36a2224cda31b5103060608b8687df03045c2400b8182002c5c443a787de2db2060c69f0892125c23c80c1074e2cda34fc3ef16e11a3e1f78b6e8843369c210433d9b320cf2299cd890a6519be6c3869e8ac335ac2b046419ad2158225bcd65096d12d668584b489673424259455b9a0e156c3208d128ab7156c68f44839896120a240cc49090111de623847688eb310c23a43dd98220f7221dcc0f08751046606841087e330241f8466d979219965da8663974a18ee5c7863996f611ee2198b6688972c341e744338c6e18e423d844b165e2c2c219463996ae2d6231bcaf50c472b34570409394c2024a25dca5f0125108625d84210c7236ca210c4211b7512ee25d86230c7236c2311c4211b7115862b08d7b0c7635ca2b0c5611b0512de25b8d790c7635c225bc5611b0112d625a86411a2d12d62ad8d22896712cc3208d148967156c6904483890612cc31b8c588967199463344838cc631d2240c481090618dc62b44838cca3192240c66318e511de23b84810c6e3152240c66518c511de3318c7088eb11d423b863718a511de3328c6088eb198c63743dd87ba11d43478c1e88eb19b4616443b896e10ec3478c1c887719b46154411896a10443478c1a882319b461443f189660fc43478c1887e319b461343ef87de120c0608b3308ed0fbe5ab8b5c879f0f3c240847508762cc21e7cb5716b5024e208862301260fc41e783ef0cdd13266ba84c91aed1c16457867b0ce51c0e4a484908e030c7c04280808b8f14642c142f180020bc209cc32107f6050409c45c1849e05142e385c08b130c6c2c445658642159237ec31f013a))) (q (ReplayFast.packedGroup 6 0x1ec22c4c5a70b11270e42e89c29427354c6aa85f114250ffe1ff837305920bc23e3c4070f8d292606288bc948f132c14d86a08c6f1a3c31b4a458a862462521c9471369290649c8918947f10142038304947b1e7c51dc7d70ef51b86202889e855733e4259402d80a600b2141c2ab05061b82397c72d0e5d249e05e88bc86cb0d9451a89768b5f11ec493857303a22dda02bc0570b5e2592037c06f00ea08aa1ebc08b07ad2606674855b930233dc2ad41e191a6355203fcb8b03c22e3203ec07d014e08aa03cc07900fe08aa51cc7a10ef528de010801f105928d66508a3519450d966518ca106ca259a1b4c36506d225da51ac36912cd28ce4b589b50afb1f942be4a31940a2592501c74b14061d22517c59d0cce1932516c45d0242049c17f415582aa0c5a515c22900f608b2514cbc70d2e289e5e78be488ab131c22989cd08a927e628580910461231e56f88c686c3328465180f3066a0d8418b84eb012a1bba318c63112c926ce4fc896a8c0325ac30089b2944b00d40e681a293f31b4c4fc86c28b57093c2d5485789fe13da429c85310ae0c5250bc00d061a00cc50b4a2392d6182c51048878942221a342cbeb0d0a2f1c5e742af90160bcc1578318944325ac42a889b0d6927260fb85be8693259c1a589c90691287e17283730f391ebe20287ae942f0c142dd802c910322044208318942711bc4bb45898d521622064c0c9142107b602f806301c907a60f481ed12ed284604d86c8941b02ec05e8304941733ac6ad8cf91a9612cc504c97f1a75281e17586e6940b13340de49ff8f0e238434e49fd91f6259a3bcc77913dd27160488968935327141ca497592ca131c4d4897493ef131c2264455898e11524fac6130c220c524f8c969059a26524f7c88f072927b60a685c893d70edc4e483b493cf067c02e857e932b25a41cc899507252796166831693c7223c36849d793ae25b24f0c96712ca0134266834900ca151a4e9c4ad13a5277e4768003062d275e36c89ff0d75274e01d8198939f057c22649cb828608a2228c1570d9a035c22849c7824a03924e1c8ad0a19263e4b281c1131e070a4dac9b512d526fe09f8228936b17fc4d9c88d0da114363f1850c93630d9c4bb49af83d207b41a148c392da0c543ba88c2935b223c1c849ab8f521d320cec1170561010e0308043033926a601f81c2934f1e0c0cd49a382ae1b32495c08f07291dce494892b01221dca4d0c3d50ef203c23dbc0e700f203a20f3cb8b171a079c0f783168c370dcc16387b70c3526764b284eb02b6070c0e981d50685266e0cc80c70335193632489f30c99265e11480cb045526360b284509317045c08c8976827b04f40ab86cc8f630dcc17487b09313057418b49618f461fa202bc05712cd25562a185411229231e1a0844b118e2bca412c969104a0e3a491c96901222584285882593aa0e423a8c88f07c61b4a311c96502b607240e04545889a115c0598822899313246a6875112aa2092049c92316ee024c56f862312ca15cc47f8544874f248c5bc896516ca07441d38b81172920d6264883490431324412472d90421cb22adc8210ab51a3e491868e87e320cc1f84477906611da2eac923012617545fd44819066120238ac8330e290fbe49183ee930f248c1d344338126248c21940c1924603022a5c9230126152a2b0c923012615824c2c0931246188a4c1c093124617545fa49279246024c2a2447b9246024c23d444b9246024c22543419246024c1a0470b80161c2a384c00b0e11190626486408a67132429944b7899212da398c9270e611cbe493872e8967208425944b5904233fc25a4981924e34aa4bfc9271a592246448869c85a30b444b4497d82c21b3214ac29509dd12a64b5860510be1b0a02ec19900ba067a10dc21b0b4212a24bdc3e31136259c17583b092eb131c0af81bc92e7054418b4971899a12324b7c03301cd258e5ed826317b925864b480910a160e3a4afc93912252576584865b160d1276090811f0939256e4b287a30dc125662a185ac92af0a4c14249559aba350c6a349539aa623b46aa4951895a123e24789dd09210d5e1aa835712ed16162ce858506d9253e25684928b5300ec1e885a8908f142c423494d85260a1a49dc35b126b325463b8c7e921f0cf43378559121d24c630785f70edd24b61f183448e0f04fc117400b92461c1c0058b7703a1002e1f7800a924f34942048d2692472cac0a68b2c906720cc4b4490f9b561082486c6050bba155a24cc4c50931242e30485a70f9d240e062803101cd23fe3598b6491f70bac479c4c5089923c601884a511df052c0cc402f808e00bc01648ed91b6236418c48eb879a0f4c4bb47ad83921eb2474c88f0dc5159e4b382eb0acd1f7e43187df062d23962f285e30769237e1f1889b0775232e30485a706d9232617183bf0dcd231e584811b160d2316029896691871ef42d848c18c0a182418a48bf80a222f21c6c38d071603aa45ec031005922ee44786c6844b0f3409680ea8447089411186449173192c1418644915724e429283ba9027175c40946598cae19644bc46538ca6175c32748a98ca6175c32548a7805e011401648a58bba139a451c8e5094f129c4b642f390160bcc404489f85ce0b0a32fc2ff0a55020e04a80828cbb197c32e8978913b2594372868b0dc122660768316905f) (q (ReplayFast.packedGroup 6 0x9cc13c818b0a4a14644b5894712d20efc3d080a5019a030c2158591045e08ac18b80d709d210245568966887b25b43e686990fd225942638495110e1284092899c8203183413982790316149428c85130a3e27344b5894712d20efc3d080a502de0334080843d0856164418b89970a1213a44bb8409097216ca21ec10104fa144c28f896902de034406980cd018a030c4b687cd110e25b4080816f10fe11744bb843d019613ac0f680610a69164628c8525005601842b48591115e287448c858f0a5116463f7885d0d4a163c313442b928e24a42f98919115a217c3fa439d885610bc1c8418b873a062c28f851302de033c09280610b72066a1cec18b073a033c066827912d21644275814503421c1e06e822e83172b94067827d04e61c1c0c582eb12cd062e052816f15ba062c571831700c2066c57084c512cd2b860b984ab15c12b9620384050b752b8e07680d703412b86092897700120f7c4b34add92ce131422b4707877e25a209dc15702761b322c8c969077e029406880cd12d609e42928519128e1c1c13c827d12ce1024052816f0186147c2898969077e168c26285b9091a04942c886b88e0f13a42f9839112da033c3f082c900c216ec18b80b302711646354831687130344066896711360f8c05f8969108e25b41c48591077229b41ca8409115e179448c85090b4614a424f85a70fb6193a1c4c969019a259c0b780a5077e2b7427483890812168c31685b90b7604043834add81a203344cb89bf07220c5c2dd81ed005604341a64adb82962a5a384cd930a4a36520eacba3175a1c220e9c1d303aa0d0a56cc7d70f461dea56bc26304be0c5a56ac061062d2b4e5048d4a95a313ac1c946658cca0fc2040c09d06ee02022fec5fd111a1f94367499f8772267c1dd4ac587a22b12463cb09160e19ac334897890a7228c24846dd862a214c36e444b882a112c4634acf8f62326241ec96d094a20f2566c38507752576260825906ad112e4ae844a8b1f1f942c74acb895a1242564c98b0fb61922563c40b05d6273a562c969059e248a220c96d062e0b342204ac3822a2aa255fc06315511f662fe87d893cb27942758abf062d2b061e180970ddd2afe17f8302813f027c4ea4abd88222f945fc4abb85d6275455cc3e314ad2ade1b98304956b037418b49d5876227541d9480f807a203a208cc0508210fc660283f08877301421d4713980a1c4a1eecc0507b927664b6850b029610dc4ec8438808725b455883050282010a559c969062e13ac1658396956325b4182814115612476287891c956325b43e682ff08790b6e1b982db05852abe1e889688e7f02cc058819e8e771cec39f864a955b1314246852b01521ae2555c2eb0b8e02dc2264aa9806a1dba553c68d0e090de61bc8968954b0f8c46f807702a926464c8896a95470fd425284929543091c12181bc80db019c03683b0953f015c2d381bc953b265c2754077877601dc1d84a9b8a32149448d4a998a520c843ce48498d9e286c3634089829620e404482288d0b2fa43428697109126ae140855f135525164a2893712312a5e2858228952b143c4948228952711c423983168bf7169c2fd4a918f3e0c54346874e8dff2e2c37f8b8c951f34c469b49df88e6277a546cca1194603cc44a4a8b8efe1e2c4bc4a89800a0c624b0c94712c12a1e47689ec93bf11c44ef43d780f20f5a542c08b01e12a0e02d80a2950323cc2628a7f816e115a53ec4c508b11a960f282030d4a19e43468a6e94f722bc2b24a7982c627da4c8c9471445094e129824d12ed1b964b3834f13220d2a351cca10b6a328a33ec67d0eaa1b943514a7792ce134c02a834494eb19cc0b2868d12ca134c2264a739496244a419c96505261452060c833018226ec5c040c181822e624ddcb8b171a2de44dd8b7694e332dc65a837912d117ee2fd87d894df1dd44154a6d8a1e0e524bec6610cce0c62274c50f09d2246a0fcc1f9080e25f24dec9bd044d29ae406878f102129a60b2868d1461299e2f188b8829304dc0a4839694cb05740a9839694c7223c4f7815107210b7616e82c2941f1f942c346d992da1b6450786be8c07180c30383148b57073c0e5897680df0c5c2d5808f00f201f403780b894c30df426982eb13b2113a52fcb950d66296a52ecccb1ab6336c6a58ceb0556282252dcb650c6e2e545cb81d116ee177a2afc55f050129661a183b894af25ac30785290d851f4e0fb87d294ab1e842fa864a94a71ea4149874a94a317d43bd4a4f8b7609fa32bc79b0cae193a526c0910451292e1bc8968943f08b44ccc999045d0776047831683ab07540ee84ea938325ac42a889b0d8526965ed825f17b90e664b4839713320e624d1c5090a9925fe1f1889b09d61bba388c27f134a0a12386c7110e1a2f6c5ee8bd313822f1a2d8c96d125216c2180c3790d690bf618082fc924f150c4a3827e9217050c2aa473195e610541a0472d9942213c65144b58e5a1cc223bc4b50e611046208847687df0fbc5cc483381822e6a398c97f0e61120e4bf8d3c890312044198483191122fe2408c848f63120464144b399f612ca3cec6b9060a100450f479592d2142c3ca46a98276268a2c7c6a91215086e10b821a817b02f445f410f8b16163c073410b821e042c1c183ba87f30fe4174879c8dc30c3c370404f809e249a185c30b080a) (ReplayFast.packedGroup 6 0x396549832311d9029628781a51049024e0b288fa801309f44b38ae500120c4c2b7400992d6251c5728967014a0024061827904e609f430685a3098a123435c896901261dcc29185190a4a25ac0a18919115a03940b286cd027d0396190896b0a52217c1bc87a113821d142f285d702ae0c84294885f111e21ac44681d502be02a44b287d70b1e169c3f8895b007a0684072808d0a59075619088a3098a0bac366852b153e10c406b81d50fae1fc450787fd150d07562628975037a0cec4b484eb06020ee20abc6cf0c7a0754190815702be02a44bf89650fae163c3f8895b007a102a0eac6cd027d024e5d184150e1229c4306827d12ce2b94262840f04f2030c05f8969078a330c4e08cd3091a1ae41908c770b46358c17580a500122c1c398868f01822eb40ea8af319e625ac049827d15ca09e44b4837509fe13da049cd851a8623ec22884570ece05940af84250152107c5e3896516ee34c45c08a5f17562f043868bd30d0a1c4c38a8389012625941bc885f10ba14a43eb858f1196169c01e895b034207bc27588df11ca088a049c6d10d8618044a28919191a222444583e3012627545de85e5179e1d3c20d88d305fa20a41d0441b9aaa106c39687190aba1c7439787331042356c6a58a09055633ac66d8ccb197a32b464c87b108762ffc51483aa883720a41d0852e881707bc0d043ab97ce2ecc31d43a18ec202441174389834a2a520fac14d0db107ce2758968834b02444b4418b9526113a0b8c52314f1042633d85b081a3096c4bb40cf8d72154a066c59d0b0d02964b680c3018a1f3413e89670ff5010e3318410801309e413e80cd01a20294004896515ca131c40a8495031625ac13e800912ca2b9440a8109128e030c021892902e209f4572800912ca131c24a881504e6029406880cd04f2033c08685bb02be1f1c0e1818482e324644b3852502e1062e4b68549026616ec3e38429085a0e3a0b8c2eb0d72057c479404392d609f4004896515ca20544a382730972029406880cd04f2062c2878a6d0086287403c899706f204cc18b87ef0b760b8c0a9817112cd062e4b5827d0012259457288150212251c061818b04fa2b940048965102a029406880cd04f2033c08685bb02be1f0a0c5c9670d72057c4fe8525123105c60af8a7c82df24a448a4143928e2a6a084c27904fa0314061840b0a3225a41ba84ff09ed04061f1889b0765034e0a18a96819f0de41cb40438a1e0e3a004c7a3014a25ac061827904e609f43068ae50202010c3bb86a70d621abc24a848d094a0c4c4b68969144614a44b386b90ee6002429285191231002605f89690186259c175896b0a521b444458a5715ca033c55d85e500e623ec3b381650e9e00243a981a4808725ac4a387a30c1a1dec0c5807312ce25ac02180d30b1e042442e86a50a51042605f860d12d6034c4b087930f461dec3c580a515ca259c0c580730086042413e87fa821325a42f282eb0202034406680c304f21ad444b810911be0dd41b985bb027a05b429788fb08ae1d9c19c86eb02ca057c05480a10d261d3c11780a30eca1da4132847f08fa0c620b6c919143a29ca084c5250a320eac536891881a7259c05f87a30c1a1dec0c5807304fa2b9402189690bca0bac08080a5019e034c4b580c304f209cc0f981090c1a09f405f80c3019a033c06880a515ca04044b387a30ef6062c039804303e625a451185e505d625ac13c837910be0e5453684ff0a0a05b4069896b0a4a147c54d838903ea1dd20b6c8df077605bc3ee864b02da0f7c2d3812b14ae1dd42dc83a114e9042635a80090a4a1464289851f07560e22004c3e3019e033405f896b11be00241b985bb137e1e4409f85090a0a127c0d087db021201842a2864f02e2015c1a341f58b4e1f720f9ca230bca1e8c3bd82eb12d62a9c3c3877d034a0de429485a70c8a0f8c46f89cd0a4614941dc85e50e4a1d2a0d2c96905d625ac35a88a1112e069428c81f2834b24a403982eb1232106c2928339091a23ec54086b902be091c05480a10342028c08480610d3606920f9c37511bd06960fa81f2808725a406280c304f225b422e83ff0f061294021418b92ce0bac0808ae50f46029406880cd12d609f430681a507c6226c37783b306f213c429285230fde246450e896d018a030c13c896908ba1e740c541a592ce0bac3d1816f0b021b0c4e083790a920e5437783b512da143c1ef851315361dd424a85a7034a2b2424f418b8e461d340b2813882df0c4c2464101898a259a052c96b128e05bc08080a504e62b9431384590c4e2b940b78101031602944b580c304fa21fc24683130b1e259c17586b914fa0c8407a8535087a00ac55c834688b3259425c84c70a6a11642c8487f898a259a313c627098a259a313c59104fa2b944b5848d062605bc05a843d0316029406182730c4e14d401584b90b1e259c1a386b907c60c8452b462795ca040456e459185d6259a29ac15d01ea0c5a25cc02b00c215a222ec0d1019a25a44918a970592050c2dd443d814a018c0aa442b87be00220b7c16f098a259a0b7cae504fa09e4066818b02021234215896b15ca030c306896112ca27f40b78966885708bc21580a913f910ae06186b912cd05be0af86b88203062c0b780cd12d60314061827904e609f430685130a3e251c3d08969020210f4080860d04fa)))) (q (q (ReplayFast.packedGroup 6 0x67a581c5290d69262e18a87750cf620aa422c8a30925050e4b284cd028516f6263894e836325b40a585bc835f06c40d783448fb71f6c4c5864c875f211442183ae959b2c0c4b249a992d226a41c9468597762f54342407b814e01ec1c9437f86fe2b3258ac31511821f3a05cc3c3012e044c05c4b1380ae0faa588c4a502961e640cf47ad894a1eb2573c541148912de0f28ae685d3056c0cf80d7089d05c6174840502e1055e25b8156892312f424f8490961f10142b6419981be06621fec40907fa245a586c96d07ea0bfc41e4b0b898e146a4a5c3f5098e12520abc53302ae106c4a5844893a3259c1a389d106991b161b386c493370de437147e18fc2266c56a445994960efc4ca442989d62652208c1ff04fd0eae44181c08287073402685748087112c3478b810f86177c21483ab17661164208814300852c164d282d8908b20a442283ae94a3182c52842e185fe0b8422b4af587c20faa425c84b15e917ae3d185ea912b052c114435d81a20d74315436b86d622523b8c08b0ee129463d0877a8fd71e8452843598fd61be21a9c47b0e39095e1a9835904ad2c0e2d581c2936302f4182462b97b62f74315856104b60d8c4d8481b851a206a12bc25d04ad2c062da880a8cd32c243348b06893b127418b45218a4210aa528c78914a10d46026836706a1145618280530a2904860908127062d2bfe237846912ed08463f2821095fb035c1134afb9146124a12ec26104ba0c5a0bdc17b02fa0602555c51915552be608c83f295ef358c25b4af5909e25e2578c15b038d07860f08d52869704dc0a7834a95df146447d45178a2e10aa513c05700aa191204ec09d13d5242e513869090b71464485446182b6118442d4aed809a0d641a4494b929625aa575cbe508752ba63b28a8915ad2b9e344867514dd2b962f1874a95c3006c00c801d10c12b7665682fc87e30fc422e86970cc92b26252814b033d2b1e42089630f252aee54683230d452ae6252814b03312a1e4708a86955b20e45274aa590721c42221c4a50296142c22144fd89fa19b4332888100061582210c5d70e9d0cf619e8420953f01a44f544b399d212ca54ac8bf19312a3e01a819a910f221c3514a8791ba14ba53ec5e513a920ae3eb882a94f3228c256861694eb16d44034a718bca0ee224bc99b062d1126224849694bf2c244be8b0694bb0d042ef4a5b995a0fba514c4ff012208aa1d9cb090fb62c1a0aec15d05be0eca50bc61113ea1f5c55343ab97662eec31c83aa92bb337467541eb971607ac5c643f197661164332814307e1095e4ae825706ad03465ed8bdd0c5603423c9c7931715277e6a989df1aa915ce5c585731719242e009800f158d022600a800d01111a9610386a48e2b0fec0fe890a8e2700440078a1689031c4c24043dd87ba120223ec7130e2911e61ee8714867b0cf423c4449867a112217ec2fd08f9258617e8ccc87df0bf466543a187de0e82060c0c1074110ee5ff843a86772e5c19d48a591362a922a2c54512d504a601a812901dd17ee35885fa907f182c4b0461b8c3625a2276c40909d91f662e788a48d531f943ec45fd8bfa25aa16dc2c505b510f620386a887f30dcc1fc42d996122c1c41f882c85870b6416143f1887a0fc2511c08f017114d65f2804288ff1ccc656853505fa2972208c47f0821283e125831493fb01d411346278e66189a4e6c4290c7107be0f7874e934f2b0c275499d807a269a1d3c3a70675262652d833a881732ac20549858b362182264c4c106650f3e6758c95055632a423b83cf0991260e37383bb11ca0f8c29849758b42193a4a2c0a70765243e2f2897a8ee72c24583877310590dee1f0837a910f0ca4546487f810e284241fc00512f90f3e20583cf0ab520d62418d4a904f056418b48218b7609fa40ec83905110eae1d5825517c920262d587e08e6302f439847fd824a28b23f7c03503411f765fe843a8f9b354c5498d548f872e5419d43b1907215721bdc37b07611e4e2968b8c8f0f32a420547778076066a3b9c32912f91d8603a80a713d51c9601e803b10110a5605f829486070d4c18143b181360ec2331c72f0556198a391c42917791c6e214863a876f13ac1db470b9942328c396884b12f11c266408c948de332a42058cc68dd7158400288808d372e2c5c681e7064615ca1d5cbbd178e28a45e783aa8d27335c4c043b787760edc16f85ec8d232fe4208467388522ef45e74077877601dc4c4405980ae0162337c5e50aa1198e3998a090c4f209c29a460d8b26202a300cd5301ca35522eac11f107d167e2cf8a0e86b70d6c63b45af8cda13f22c8c68d0ce5161e5bb896508a210a447f84148ae71bc437a831883f304fc0fc456197b62b5c5ee455d827e1b322acc3230631154e14582848a970a34140441b8cde106a2a2c5f711361b1a264c7090906132441a8a8e882b2e8c20a85ae8a6b1c2441044fd94e21a4223fc4151746175223eca710e3511ee538855c88671054219445d882a2e8c2a54459882a2e8c2b04451882a261221ec4151746260a216c41508f50d0620a834088532e8c2b9442597461c2a005cba300162ebc5e2433d8e120cf220dc7090ab1102e5388cba87432e8c5d6433b97462eaa17eca71197909e628784fd1229088e0e5819e83df1d5440e41d582821b320abc7090a66243a0a1c255178d) (q (ReplayFast.packedGroup 6 0x100c57748578402215a5f5ca3f11f516fe04885be97d311242a1833c90af0dd442b4be5991a259c38b871906b61ec25f1c1ff03fa16ec5f0c3050d7200c40164115822a00d40784bdf90721c02572c93915c915b6204856c8bf71f942fd4a8582262a121bcc37907720f0c4b44bd592ce0b945ea4bd983fe1ae25ebc3b90dce1794292874497ab0c3c1a24bd392ca2ddc3598b728b9b1a143ee41bf92ca0a640df4579911a15e2116c85f0b99032e0a280cb0459161e2c3863a97a305b44ea478d860e2bb23c0c7810f1a25e25e6c041062d2f2e03b8456821304244b64133826604344d647178e2e323464c4a3b911a17fc4a3857b0af228ea5e4c055099a0d125e2c969058a2ee25e1c4cd1325177e22585de977712b424941118226025c0884bb980460074214896894031ef45004b7397021f0a514c13716e52806500896c923b25a41a189948ceb079410182070ce91f9e048822b14522472364c79f0fcd13c604386c882db149452584f102d90c0e011801d06052ede4bb8aff0a4d0a2e145829712ed2ed61e880a490b70d0c275812515511f160fc83048f77134c42d46dd8f8a1eec36e4bb18f4a178c3a249ed97a62fa246ac04100ed234646888d512f119f6345867c878f1e941e3498f80ba1f3237bc9d512d118be317898e8de72e2c5c686f30dee25e24ccc9ed12d91a1e0a689990d0d2ebe1ec83bd133d1e5e3cb877a975b292c1ba816c927f1f443f545ad92d6223c2d6857b10be2e1a2e7c5cf169522463c6893f112126a65bc896516ca26a25d5c50f034a0e425d4c09903e52e9e266830715952e9620689ea94ab179452a430389d60b2c1814ba387be25da42bc51910ad27b60a689ed143a1b02465c7e51195032e06580dd033d27a63df89e89743012c1a34b9f92ca01544b2815f09a606f2161c2c5058528c602b81650dae28c25cdc7bf063107165cd822f016a03740e24b9d92ce3234546871894031aec50086c0970b25ac4468b849353074402144fb82960172274c52509d10fde4b484eb13510f2e27d83f6871f25a428083cb071d2e6e06380b1038902de07680b7038928b64b281cd14592e6647185c8972f0c5c3cc803503352e5615b8649055a0c625c9c3af10152e4640c8590971f217c42e87d0971312b40e4819a8aef10242bb4b8792d623045c2c57d0d9d1f8600c801d006a1f8455449a387a6268a59bc3bf166e13aa5c1c965081a0712562cac512d1171e26284030b8d0fde28c83f696ff0c4c24984c512cd2df60af852a96f7077c2be87ce8fef1ae43fb4ad581da2b524c9c6b9091914f60628033005907164b281c31326071228bc53d0a2d2dd61718b73877e0ed25b8c7a90f3e0a020b7c77502dd2dbe45185a296db182c4b54ad1932e2b4250bc0911645184630986110eea285c42e816e96d70dd448a4a198eea24a450c4b698a4a07625b3c60b12d52c664718b1896c70f943504b61894a252a265c4bd099625da5afcb1f07290756182840103a92d76164807a94ef259c1f082eb14ed197e1fa865e96332c644b64b5b90720a1a5acc3c519d113d627a89128f9f1ab43e74a238132288a5abc16502c61d1206ac0d501b20e424b8c31112e12d5626384030929047612c811c96a7101c24645a592da12942d24b51840e080c0a6814b14de25b24f4c9e91021174e0a381c9033d17362e685d30aad1d9e175876683e7007c00c8a4b03e627aa5a7c21f043a297a5a6c5f7113615424dcc3150b4e1fc21d0c3a1171603044c38b6513722e3258ac57d1629145628a8964811f023c4b446bf8d7e25b257acaf512cd17d62638aa28bd717d42f54aed95da259a50cc91b1432245205cc08d01712d2e42f890c95d31da457440bd862202f22a9c20d0aa52d2600e801903cd2d1e011801f03cd2d1601d8790968725a416583bf0731200642f8800913300f4073443f887e22640cf4041869e01041a244a38946124a5a0c915081215ba59ecb3d12d12ad650e8912941f070c01f8ab4869b259c1a68993069d26f64b38313099a1232343c14d0cf608b233ac6870cea20aa0d8c96d0a1625b416481b0936f115c4db8452934712ac4d142bd857a283a303c14b0a1626f456d444387ea0c5c17f82cd0885179e2d386070bcd2cfe494891a9133017444c479592d20b3c3ca4b3d858e0e42516c04d037d18be4b282990c5d1ff651687fd023e0bfa59dc18301cd2ce6532814908a52cde56b8145044d0b7616282dc93d327a4406492b92d214141e5892a966b0b1c370465190720a12306c3190b6a183208ec291023a0ac201fc1c3007e06f2047c08f07860e52064c0870191046e322811b0ca11dde256877696670f8c35a4a4192ce01340f689d092bf251c42a8a41143a257a598c929122d2cbe52583988d7f1a0c49486be965b0c1402981c696570f146754b298a1e13fc48d45c183ee1702593c96707c616dc4c9834c91cf180c32644a791ce129a592c6b90ae129fe53f844c949b13fc1008a4c9647080427f899693c30e7c4f042e792ce1314173834485c30b8418b4b2185d62a024f0c9e109d52c7e43384ea963b25a416684588aff01942bf4b1b877e0b7c46f4a8f951e0c5a4c7c9650f320c5c0ad898e96331a0c2d84a0d8626124a4d8c6b91361253e2668307129d247e4948775123d21fe506804f10fe0c1258bc14d0d06) (ReplayFast.packedGroup 6 0x6c54640f392d619b407989470a4624a402b895f12ce1adc2698409122a246c4b48a4b10ba217c3a08c2f0ae903ce336896b12be182c4b389690d86217442f86d715be1a3c31c8bc70d2e1c3c4b3866d037e2e9c63b87a112d6182c4af894712d21b0c42e885f0fea2d9419d8b5117f611f44948cc3078a222c6b18c8d15e6134c0e88d4319a633cc6c2805716f2188c2ef8723179e2bac38b847b01e6092c2ce8797185614046c28525126624dc385871908f61c745678a5b19b633ac155847715be2d9419d85df0e462f3c6a183cf0c4e14d4504845d1a6228dc1fa89848a03138420487fb1a62140429a845d16120b6431982be81e71a5c56f868f0f4225ac42e860b128e217c3fa8b6506762d445fd8bc70bbe1c8c5e78aeb0c721c3c23e8a4b12be25a41e282eb19a633cc4948d85183614a4292864308ba14d41e780f3157613ac34488e5088d1b0e17584d3128e24a4147891916821ecc2928311182629fc1be845702be2f4c03b86b9010e2902321cb0905b218cc3448446837f259c336896b128e257c30587a10c8629dc18989690d861604180885d0dae0f8417584d300ae06fc14c840d16562c6236bc6d7185f169c4c5492f9512079a336c2010cd9222e445892e985b19943b9863a985718044a981cd184a108246bcd531aaa07844a988d70cb930a61ba84eb13d510863ab842086f7259c1bd87bb17fd2e965a382d89543239445c45758aea2a845d2466d92d20dd428c866c851f182c599423d849608f43bd4271851e09c23dcc8ed0f710f3e63f871908f62b3c1f7871d19b60f3a613c96b128e14a43684c2580ae059436b81c0980b237441447f392d622344a385790af61fca5c0c9cd04a92cae02b81650dae2812390c40b198d198e5c08c048a03330c4b487b119b62cac3908662886f140421b4c238d2e2baa3c3c787117d118623082e09843117429a4a95952a0fba3d8cc7f0f61212639189cc8f631ec44244c1f947e16f24dbcc7f05561ec44db4a0b8e5e2b3c3998a5b14152ef64718bbc983b0f8c5cd4c1b967e246442f87748ad325942068568983300245f846d3911e1b4a49dc8f106090fbe52d893b07dd282e66d8a0b02ad095612a8abc96b32ecc604455b96b2156a199c2cf0665174e25285d2982f131c32f45cb92ce13142e54c1586260f8c3614c138626223c3684071839a01340384c1197f62ecc3424c0f899a12325d4cc7f17512e665cc896c981b25ac2fb8a2088eb320423a427184e220325e9c15f156f0ddc55b4b9b86261b3a5aac409098e103a57ec0f515f900e62568038954f354c46b8d54951b2a344b34a7186762f4c5b2409f85d6148c1f0809e94772ddc51d49b799d6336c424c3ef191a325217fc3090609022e4b4884905d60fd44db808b05fe13143b383ff010216ec017879c909313141fa87670d7202044b4475592d617dc44688488a8b22342a244198fba2b3a045c5230eaa0bac1fa89b7083a106447d8237047e022c1184571862215c23aac3f5098a1d9c24986b9010225a2251c3f5098a0c1c251435592ce0d541ec834e8b27100c26387570eaa26f45aa840f114622341d7880b1022164c5cd47ff8d5e2a9a225c64f0ffe29c219dc44b0f860cec4dd85de98171c6c29a414994ca05242274c09939a2af43488c0784aa2efa602c7c303a1300e38d81d0936f13144db4c018eee031c4e94bff92ce1ae453b437b8a320bac1bd4be787c20bac4ea46f796661bda5ebc0090511172e17583e10b952f063ee8be48b97259c35c85cb06092efe5e3871a977b165c446880a92171c8c485434186821f0c19d89bb14b928ee5fe8b8106762f4c5b28a5c944718dc3918b650d66288a264c4250991258651d896a88672ff421943ef995e0fba45fccaf12c10bf665782fc8f6322fc64d47178f621c5a5d4c7b1193510ee5f3843a8d232f9c34843a187422efa5b1c3a11781002e1d0800a818303045df4b5181822f0231cc0c10015105620a86388c77105431d4637882a2ef2225c44b0c6d1a3e225868e86830d0431b4ad195a225a258cc99f17ad1b7636e831493af275c36c49b983ca2d42301c60313710de642a8378940b28144b246878cf61a1a116c605045915e62bc896a94ab025c52a49ff90aa2ea21e5c37507950a7614e8b62925f24bc4ff453d963225b2184c3090a792dee0f28b7a81930ddc06441f390aa07ca4a4c7a90bca041c327430385be0c0a33ac8af0ce913d620484f48f6f16843ff45cd92922e9a264c70d0b99125e3db8061092e13222e6c5cd07b92ff61a0868e97f72f1c34b89ec97f3044c5fbc08d01e12fd61d08bb300162efc386456b8f3e15aa09cc15f027119ae584866b160d2fce1ea80ea97932f244b349f1812226fa15cc9f112d10ad615a82b90e9527c61df89f097df089c12f874c887f203440582d1135910e621f8153087110a64b483750851125e16584ad092d174628c85d096b3330c4b4869f16b11e5e3be87968deb2e2c5c68b490c021bd4511c1d112c9094612883c314452cf62928519122d1f160b887c4952f024454b4677862a19dc5c8466d89fe13de2a0840309ed102e2058c8d0cd91e564b483d10f2926265578b3c87931e9434683c8878f226c1e347318e6226224ebc96d0cf2275c3de831497db02541da496f81220f444b748578806150442b4aef82ca))) (q (q (ReplayFast.packedGroup 6 0x20c27585e5172e237c4c188b9000a2cac0f740cd819a108415e8652819b2e9c63b8acf019a2f8c04140cd93be221c23f409d8526058c28a8b83013900fe0b7896b128e00fc49480f70d061e0c06681390c1628e4356874118360c7c292896705d623cc0af8bc282df00fc49480f70d061e0c066813912d6251c3058a390e820c7c4b387bb164903de06684c7081e03dc4b5412d81ae14aa07bc0f70d6e259a07bc009128e00fc4b3896901ee05b42bf815f11f503de5b289870c722f1c34b870f18ee03dc579834116a22fec23e80cd137a2d9c4b483c5198633cc64689670f4200244a3803f1252131c6a181391a62334c11980cd137a25a44b382eb007e2dbc3d080090f2e251c49484c7111a1d541f188a1102a12544b8830f0956127c0968be3103a1f2414d828d060a0d0c37c88ab0bca306c0b7874a84672b7c07982331b0a358c40a8495061e12ac24f823d07c60f7c19a86cf056e1924650888f0e321d8c23d89df0e3a1cbc3138a09055633ac66d8a5b159e2bac5e78637076627141e0850513dd08f64b482eb047a144c4e28be3174a0ef4112844a847b0bac54083bb148e216a119c2eb16de131c28c87bb0ba2171c5558165084208cc3dc891112122c9433886f68467000c03b8c2907c6179445c416f8b162e4a07bc0cd137a2d9c4b48967128e00fc1bd80f7149626d436140f7819a131c4b3803f06f6125424f84ab07c20a6435089bd16ce25a417587a1001215a43ff815701e61b0c42f885d0fe200f43b780f7022e29620abc785079504b628c85930fd9033606686b712cd0336263803f0a8224a44b582750a8604e406687830d0604b43058a5112d21d04356831f10be306c35a852507c6259c17588fb150227540af86b9068a27840298984825b1e0c30886c8819b150401f854316ce25a4263892912d609f429d853f04ea04e44b382eb0f42033418987e514ee211460d852511f62a042cc816502be10842bf812d10be0a3c3ec8350825b24a43f28c1b0a4a1f8c3d08775131605bc3dc8a2d10e613ac55040cd84ea14fc29d827d0f4232344b38541007e150c5b38969078a2d944c381d10d2e2f1c2638d43125233cc4b58d8504f604e46988cd31986358c4a78c770a9a14942898a9b1836204c45688af03be04b43c2876d15be033419d895316a22fec0ab896714ee01542838579091210f41698a89172d055e579815716f2180c169803d0b5a056c571852a825b25ac2a18541007e24a42a685251836077c54d88af115a29140b6851312ce253c13a853f0a7609f43d082eb16ce25a4263879704f61dec11e8ad9046618c451684eb0af216045028acd079a0f641dc844b0bca04b4513874b07e621ac45087590ea60cdc4258845101516b64c386390e1e11f419d8abb05b21c6431b847b179e1c745758a0a82af261c31c870f08fa0cec64689670bbe1c8c5e78aeb17ca2b3c23d871d0e5e1ccc0ab8d5b1a9628241558ceb19b6296c1f78a350a6a0ecc22e45818f422d9c4b5815f16ae179437c897f17c21ae43aa85ad11ce0b0c3b183168af3259c5cf85068a9b2d9c2a1853f0a7609f434487a112ce0bac2a0803f12d2131c494896b04f604e447d8a810b3205940af84210a0e15fc2a6827d007e150c5b3896912ce23ec0af857f02ca0bac2cc8a81098e25ac09c877d0f0a1db4382875d0fc2006400e804d157e2e5c24483488a9b153418f85790b02217c35c83e306a11f863d082eb09d601dc472828f120e2d5a3aec5430d1225ac3cb85411252255459f85290a5e033446e87b88aff0dcc1bb8be08a9b1e842a1877b12d225ac13a857f115a1dd43eb823d145a13ac2a6457f8f421504210854312d225ac3cb892904ea255459f885d126e1f5c51684eb11be239445c874f180a1ee22a6c8df11ca1912283c0c917fd04e64b4813916c1128624d84bd092904e613d896b04ea259c3d084a104f609d43d089670f0a131c4428009094a04e45bf83cb1459128626388850012129409c8a2d107e1f82220c4a10a0e0f4c2a641118a160ae201fc96b0c16251c4b684c7110a04443c1896900121b2452886ab0d5a14a401f896d094900fe4a584930fe609d429f853b182630544b382eb062215fc01f84408aff25a4431875d156e1ff41fd444192da11045b482e0807f0074026803f0a8e15fc1a347f382221fcc4b346a18a3e1a823f9c96b0bfe133424983130f061e843f9411192da25845b0405587c20154088496192da09ec2e9896915c200243d08967027304e426383ff17c20ddc37c80830bca0b8432f852516ad0f2e3cf8960841f083c1e54ba590360a225beca13023e277a236c82d08da0eca5b5c3cf05b1235e0f08aa707d2235a520c31705c62f2a4c2c2eb0a4a22ac5e9837c86a30bac3d989190a4a22ac54083509283026c4ea492f95be1142445c3db15f11fd66a98d5510d211cc16c47979282222a3a0c96d11c61aac35688c28dff1bec37f892e8d1325ac44b88890d9d19b601a89c686a30bac269885b06a213aa25cc4b91551190e0f08aa712f118ce45383f68c5f02641e189ea87f70fec5be456985d6134c02a82990ad1188e19c881a8b3b134c46483e1158218ba2b4c1bd0ad2059458c457594962daa280cbcf0c6e2e9439143cf97ba1d945ed424b8046008454642218412085c351421f843e088435141bf8032) (ReplayFast.packedGroup 6 0x11dc378828a8aa71bc434f866483771cbc39987ed082a0aac0dd8be88517335c4c085530a860a2a23dc47b081f203c20785788f0b025c1bc477d8f0a28f2145c8350e721054145833c8aa720d439c841508920a2e1d881d7901e20bc3be8858837725d41d841ab8356075c0dd855300120a2a4bacad3101d25861f18a7c88670e84219495d96c610ca4a5c47f16c525263318b6284ab212412a8bbf0d211a7e12581bf0ac112ce34f877b0965243e55e89b6917f17dc3d2821b121e1c7a390c4750e411c7e32a89748a2f0c1c5dd44cf899e0a5c28b468f878a1c7a2fccbb30bf112c63f682aa853f0a7c28f84b086f7005c1bd447f8d1e11fc2e8466394762ff4331482f9aba2bda207cd5b081d203e6ad8af6882b358c20a471d95ba1c7217ec2fd0e391c7e17e871e8817102c45f4791905e203c53588a30f2124263fd89668c6f18dc4b345f9921217e23e9c9090fa52496521896a9223300c2c3433384060cca484c1af144523fe0d78b7908a2288c4b289cd03a115962b283148bdf2e2c5c681eb0bdd082e105894c91cf24e43d341af835e1742470c4051029237618384ad12a215dc4aa4891803e006c0ad8c1690ff28fc5dd487d991a08f2431c40702be07f42ae485183161afa40ec9290eea1382400c09705c11fce2a187408b5b25941de83c103a616b2286c50d0ced1fc603489d4815b0c4405686b88fdb334c1e28646815b02b45f547e18a4a1e9a3e9cb5903a1159634685648f4f1e9c48945c790aa24e42a18ab50b8d12ce1e284b2870f0e1c1c28a9c8f87131424943b78a4613141758041076d1eee49288e111211ee608083008c2b238c3de86148f4f287448c474187ea1fea1b2c1bf044218020eec24b037e0d943a08505143e08ac0a281dc8f370bac020423384662f3a1a8c5dd06a11e5e29183110d7205845f5478989c215d445547578c02254c3ae8a2d0eae05943d4887c8bb70bac269844e8a8b149453e45118a8a25aa27cc5db0eae280a27bc4f90a2213da3c1c77b05550a2e14582888efb14dc698460d8b6a27a4306477b878a25723b6c0090fa51d8e3b288508ebb25940e6804d03811bfe4b186fe8e8306fc12e83648e6b28dc15b411d83960472391c5130b551c3e02988388dff210437f470d899a194a382c079062d1b5e4b58a330bf614a2361c789033d1a862628aa28c4f08f43138a5a8ca71ae42b146418c421e722ecc5d90aa118e66468ace87df296c1f7824b037e158455e463785d62b041b58ba113c918c626280408c4f2ecc12581bf043e158434d8c0a8c232ecc37a871b0a6a21044b189de89f72bac603843a8887196c12887928197142c25280cb029613ec51584428bf317e43088b8111fe0ada309cd430e710f9e35283e68c2309542fc43e787ce0c522fccbc7179e2af45638c088ba31a3c53843a990ba0ea22e3c855127229122d6c81b0a8d16764b4808d07860e5a2c9c2cd1245162e0ad818a8b030a3440d87fd0a2b23ac28a457f8bca294a2bcc3b117d1049e09383f28ad3056c239852a8a9b2f1418b453390ae25a228ec3110059136644d8a6688571364215405585320152215c29b085514664b4834311d60e5a28ac34307b20d8c1f94507817e1472268c5bb05790fa61f4831889871e6c3d389788973230435a44b78f9a049c50944b187ca1342079c969059e0f4407944a78f322bc418b403f932200fa241c03301e111fe0e88b72835f07440d744619a6e118223dc4830e6911b6504873488c328246a644418c721c3a005c00b0e1d1096212870e887b18e4386443380161c3220dc4250e1910566c28640881f361429943b19b0a106a1d3cb5f12d10e3e3dc896c831714940c5437b801e0ec21b6c4c30d410d462fc8800840f080c1038b908667081c25b42e98a76110215ec311005d0ade119841484fb184c5bd423d952a259a119c33b0c6d0896041830483df134c23041af88661f0a0b7c47b0e3d058e25883328273102424640f788da119c41640f389820d5c046838e813b129c249403f807e02743d0896b0f06251c1f68b8f0f6502764b58967013a00fc204894712d20024202840717c203dc00683f512da24a454d87b314961e8407982eb103a021c0048b67098e09bc14d828d0df20d644a488df025208941e0840d09d616e417440f792ce002401f89470f66292c13d8405080e2f840418969010e09d404e84c7191a03dc004803f080a101c5f082eb0916121413d87a1128e1ecc42e885f12d22d9c1fa896d0dae2b643ff87d706b214a42be83e306da06bc4ce40f78c6212e407b80cd18ed03de004827b007e100c204894712d210142038be10df217945b28987013a2b7c19d8b5101022fec5e387b31496020c245887f15e6358c242827519e60fd44b689291a861e8434b83c519862a6c5b38d851a62131c669863109722e5c3e68b1b0b5a0d645958446819b0f44559409d807e100c204894712d20f143d9885d10be292c66183f512da24a454d800916ca261c31c8b6703a236146988405080e334c3c28ad916f20e9c5a8870d19e6259c646859d17c202745798bc717f629743d08a390e46350c6b18bcf184612045f2847b0e3a1cbc066803f080e1014204894707ea25b44948a9b12d21ecc5258b6710be21743c28ad9013a1e840048be10b3a0bac263827504f61214516863109e2)) (q (ReplayFast.packedGroup 6 0x176c36c80350e02025454941b797fa110423c87170682297448583fa832f330c263817b0926127c6078197024e25b4422894f007e2fc44c58af317fa001c5b2834116a230443ee81d10a660fc469882eb0d2e2f1c2518b7910c61e940db898b0a6600fc5f88af3178e1a5c093896d1a6205ec1f881d117fa001c5b2834116a230443ee84a316f21e946078543075214fc2638493093e065c422894f088211e438b892905d60f146798d430a4a144c54d8ae705a6204c1d988af10be23042be8285157a08cc56f888d02122e12142c8130d46334c1a98ba9051621ec64641b791f629fc22b8165036e1084524892d156e14cc4b68543075224a44c58285054e22bc48384b8854f25541c7800309d6239445c881f054e21bc43b880a850b024429f854309c22b9c5ab88af10be23944608b85170e0d0c275888f0cd9042630685b6800f330c2998127007e25b4494817b07e2119c2a1853b0a7e2c2c17584c7000e102424284e10a7a1afc54d857505a2042400d801f0b15042620284070b76131c01f8be3050e0a3426181cf08d212fc2ed86c503660c5c5248083147d001e299812712da00fc494817b07e2119c2a183a9098e124c0ca800705d6131c352858f083a14a43f088fa800f001c1b9816d11f6057c55b85bb0059001e17584c7096e29fc26382eb096e115c01f817b0a66049c4b6892907e2119c2a18285000e217c3028b3311a9001e04888fb02be131c17584570926127c299803f12da24a41f884670a860ea429d853f16160cfc00384c70926127c585896d125200fc0f288af0212275c168846f113e14645f185bb051a0a1a003c8c10afa1a24003890716662352003c96d0a7a1afc168846f11a61464003852e850b12dc47d815f02ca1a5c4c58af317fa2f1c220803f17e211e45bc894917f61f7438b8663129e14cc093896d125205ec1f884670a860ea4585833f03a234c41e28cf3098e350c2708ae7115e217c46083150afa1a2418d858d050a06ec55e86730a2a005406181ff0e022d6c3d486708a2b0c143d782dd05a220b430b892e8987024448e85050a3112de34b898b15e62ff45e38441007e2fc423c8b7912922fec3ee87170cc6131c0bd8493093e253c299812712da24a41f884670a860ea429d853f16160cfc0e88d3105d60f146798d430a4a144c54d8ae7076622bc42f88c1062a15f4344831b0b1a0a140dd8abd0ce611444318adf170a29e45de88a10b6e0b444278829113e15fa142cd531aaa21a455381e10eae236445884c304e20a1410844a397fa110423c87170cc60f1467984c71a8629743398abd03760fec2b48d5488cf131c40a848f0ada2d4c2488b0f0956065427085bb104200b4292854b147e2adc2158343153d1076352858f036e2304294892d0d690fee669835319e62ea40dd886915760a2c646887a87e321544ce85c7081220520bdc17b0d72218a142c80d10d62e520e4cadf0b9e12520c0ccd317fa110423c871706a608cc55e8ba9037621a437a8abb07e227320bdc03f018605ec245841082f700fc5f885331316049c18f84a317f61f744b683fb09360ddc04380c306220c3c49482eb098e0a1429f853b09122d6c146841d0b8a15a454085b302b607240a2817b0d062e640c082d108ce146220ec3770a66049c4b683fb09360d8401f82850a7e14ec188830f01862d6c5f18083083a334c4c58cc30d2e2bcc5fe8bc708822fc41838c7708f234c41e28cf31a861c5c1a9872f081e0aac3f68a5b159e3232251c96d12522bcc5fe8b5112920d045bc84a196ca1a0c24ac96d11c61a942c788c2850b0ddc06182eb098e0a1424a441d851a354c6aa85f1096e1f34237841c83df2ff422084790e2e0d04698896d19e6205c55e81ee8937215447343fb818600fc2a18410850b09fc140854b0956127c034829b06860ee44f583d90a2616e20f7c1bb1aa6355443484731576334c1a08817157a2ea45fe844108f21c5c38e8cf3051621ec64641278bea049c38a86b88377334c1a987b10375049e01f81ef098e0fd4249849b0ac614fc17584e3110a0ddc061800d07fe0ba428581ff16b60ae4041828d10360c5c475834307b20d8c09341ef86ee021c18f81ef098e0bac1fa84e3110a128c1748313137a1dd445a88b70ff614fc142861706ee021c0618211111e152443384ea850b2b842758549111e0f34392880883df07bc2fa83ff062220e20f7c71509420ffc14285430e2a16ec29f84c705d60fd427182e9007e00341bb80830a2a0c4414285430a7e131c17583f509c60ffc174803f01860ddc04184f10bca0fec54d845703de1ff422d841d16b5145627884930bca126c1fd8a9b08ae07bc2c08b5a89431ae42fa441d851a145440d43fb87fe0fd401f8b5b0e521ea4529874f012714940494285898e0bac1fa84e305d200fc142849509420a3414d88eb06860fec04383770a910fee32983fb083a1f1a205c4750815273623a828a8963296c25849bd92da12940a58a2507fe2f8c28585f510c62c3418885bb0d722adc041457f8b7620e41828b5b0afe0e8a280caf3068214024dbca5b0fd9267649c8b3093170a6401f80bf050e07f40ff8bfe930b296c5678c8c93032f5c14249798d1e1cbc3788783081d21fe18384c510fd1e1e698840e8af304fc50f440f95a611b4207428b878a334c3c387ed0556) (ReplayFast.packedGroup 6 0x2f1c1e280eb18ee25ac4b28cc3024e354c6aa88690dea236423981b715762d94341858f067e1a9424a83fb0a52060425442ed84fe030c0628a3f091a264c18983210276330c1a982d314b61fb415581971aa6355443486f511b206dc5b286830b1e0cfc1fd8a570a520602169cca115760cd441d854505a508ce5678c8c843b140441b867283731bd423981b683030c6445083a4824f0f1434b8bc700162524608847d0fba1c5c669835312d61d044b683a91a6233cc0dd8197157a0aac3f68a5b03fa07fc125821f032a1a6c20487b3147e19cc42f831b14ba19dc5b2411b994206fc19a807681d725a4075854312d602044a3855f018a28fc08d896682130bac5d740eb92d2259c4b58857128e001c50d80eb0a8606e4262899d081212341898311061e259449e89431272087445688af16de2a9449c84f912d608cc3d2889b17622b9446085a10daa1b2c0b287530eb20ebc36383190a56222446c86da81d703ac2a1896b0372215c3a08d31128e2fc46a189290d2e2f1c5b2898718ee001c5bb8965078a0bac0848329106e1a04345821d16e614944808b6318221b643ee88db042e101c20285bb16e2111c2f289d507c22bcc66181b6821325ac0dc82eb1252286c0c08409080e101459e810907c226c404d89d4821325ac0c08947080a150c2038821098a04240938853062220e2093c96b045a001c4b285430372101420385bb16e2108434682eb1252286c2048b3d098a05942278323128e20843a0883906360af418a8a931401042663b800716ee1a5c5e3800b12d6215c4a38bf108f22bcc4a48a3b18221f7438b80eb12ca150c0dc8181080a101c2dd8b71078a334c3a08d311a862d9467986a3021221d443c8c8d159e1c74661812714b62b7c3f6821b0565042663b800716ee1a5c5e3800b12d6215c4a38bf108f22bcc4a48a3b18221f7438b80eb16ca06e40c084050a86101c41086a312d60bac1e28cd30e8234c42628d430d2e31dc6798c8d159e1c740848311107104264298cc3024e2b7c44681090ea90ace1558953032d06064b581b910ae0bac1e280eb0a861d0469884c5128e2fc46a1892914361a5c5e38b6518ee001c5bb896516de06042a1896b098a12341878311128e2a920c0caf3056606e442b89010a8603ac4b584c5091a0c3c1888b6f078a1d046988c77000e2ddc34b8bc7128e2fc46a18b6519e6259457987a5102628ec4a48c110fba20e4410813b0aba0b640b283810eea330c0c081b715be15cc3df861685671e9451d8949167a304453f8457089a1f740b28421071e213466181b684670f1c1e488c0843b001c4b287a505a5082e23a87210d1e0fc2075c0eb0a8625ac4a3896912ce0204262879716a6082c51f80c50abd082e262899281d7001c075896b037224a450d89650d060874003892912ca19f44b583f511662cf4105421d8d161e9424a84470566243210bc4c50b05082e4b28217043a19f4476868b0b1e1e9422385dd0a1a0bb422b84c512cd03ae0758968832b13144c940eb81d602044b589470a86157c0628a3f12ce046e3cb856e81d703ac4b5800712ca06e4341892907f606e44b5800712ca0fd417c40eb92d606e450d896904160bbc17b80eb12d606e44b4820b05ee001c4b2893908cd03ae4ce8409000e259435289290d0625ac24a889b0f4a178c11985a10c0a024426c811b017e03ac3b788bb032a2dfa1fdc22d09290be6352892911c61a0c2c787a5045a0c5421088130eea270c3de852505da2334231898c85ef24e44948a1b0a860ff448442ef92d606e44718a1b1252001c4b286a512d2082c49c8943127a1a0c18c87bf05de06e44b58a1b12d2082c1fd899d115a25ac50d81b9000e2594352858f0f4a178c460831515ca1c9c2ab42ef85de172417b88cf05f2163446185e114062194449882884171a8c4b5894717e2250c49e8a1b0372350c20e84a3000e25944b581b90a86082c2c7896707ea131417585a3083e115c295852502ca0e0440e44a3874a001c4b2890508cd0e96698800712ca1ba42ca83c519a631dc5bb8697178e002c23c89290d0633cc4b584950f4a16843ec8b4b15be330c2e8894b18221f7438b8353191a31dc5678a5b0fda0aac0cb8aa711ae170c39587270dbe0e92233c9290d0612541c08aef12cd082e2a1820b12cd10764b581b9000e259435289291436238c34183190f7e10744b383f50a861fea20ec5b10b92240417b858d11861e9448685dd0e4e1d2a1c0c7a507010fee2a1820b12cd0fc63c18196854f204c2928a80850b334c1e28692846725ac28884db0af9083e11d823711e5082e1ff8571041d06e64b3896d0fe506b615581978e5e103a003c00712d100fe1a08816800f25ac01f8007032e0a4c27780c50f89065e061820a82f70f0c5f64007800e259a093cbc717fa0d040938b5118221062093c72f14b60a2c3f6887b05562af420782331aa6355443488d914bd001e29984c705d6049c4b6892902f60fc40038c7707a20c2446e85bd0076173460f8a4b08122a6c061808709c203c43768aed156630040ad8b0b10a1001e6618533024e25b44948197081213842928407080a16ec01f8bf113162bcc5fe800716ca0d045a88c110fba07440bd83f11a620f1434b8bc71a862f8c1438821124e12142ba85c5036e2de40d681b9036a2c5c0cd8a4917d6))))) (q (q (q (ReplayFast.packedGroup 6 0x12945bf8a21181a2ec4474860f0c1218140b2890912ce247c29f84c50b4a14ac47d87fd075a2aa43ef414187fe172a089c00b01d625b44b5885709350326124824713d5002e4b3800b01d625ac04087970282022c4b68929098a0bac291800712ca0ea406481e504060c8433d88af0ffe207436c89150aea27fc084816d080a28fc2dd82bd0226062a0b6c4c505d6148c47d8217041e1234120846908de2a4c29f853b12ee07a425d40c9813e1e9404087970282148c46080c9098a0bac04087970a4610242bb88fb041e1234540849f09560904123853f13aa0f8c59983010a5227ac27285a709d626bc1a187db0561032648a8575123614a43a1831b0b4e2fac064864482af334c56783c510f60bf4698896d03760d941454141841a0dd42018541099e13dc0848499093e06ac2dc4127969e1e4a089c241047e0a1a064c24712f5024e41684650765002e4b3885701d631dc4b5800712ca0bac09380bf017a0f840a08b6d019224a41d4821d00160d443be400b85d62db44b283e103921e7c3f48b6516ee1a5c5e3800b15be2b0c2e8894b0bbe1f34608847d01262b0c17583e103921314252865f0372059439f816d03a9024e6988cc30f3e350c34b8bc7078a334c67980930f2619cc575871706a6065c15587ed0f3e0bac0c08a5b159e3232064c3e1017a02fc075800712ca25b425283f50e820ffc5bf827b02ae03245618113156105065f88140843b102451f8a9b0fe203220eac9a71631044e04681128393025c5e88ac083730fd41f082eb098a2a0440089d48283049c1f082eb10ae03ac4b5814112da06e418987e515ea04144ea85250f4e217c40e41b9828225b4494800712ca1e9409383e1017a0bac075896b16ee06e43ee8bfb12962d8c56f8621111a173c51f86e301261e143c98b730942261a0dcc14112da330c698800718ee2ddc34b8bc7001611e41e28cd30e2e0d4c07588571986001c4b287a5024e0f8405e82eb1a8631dc679896b0c4228fc04981c9111a32340dc86e28393001c4b287a5024e02f43108a3f138a03ac42b8cc307c202fc1758d4318ee33cc56181130f9a06040cb82ab0fda296c31c41b9959e1e144ef8181036f12c40cb40938842024c4094181910e0a9c546411382262b045f9899a8283049c05e80bf05d6215c6a180eb12d6001c5bb896502820ea41ff84a5017a001c4b2814b0c4220e432081d5064223040c0414187ea330c2628aa30a6e1e9463b8697178e002c23c82eb078a334c6798d330b4a0b4c0a083f50b4a25ac2528b7f07c213144a58adf13b2190444682d10f22266c31b414197f61f7438b8353032e0aac3f68a5b159e323209dc6a510322c52093c8571a86001c5bb8697178e002c1e28cd318ee33cc4b5896515e61e9451d8949182211f4093883f16ca29740a0800712d6259409382eb098a215c07584a507ea1d045518b7f04f606dc1d487ff06220ffc252800712ca20fc5b6814b1572060401e813b03a906de1e2896b094a0fd45bf8cc319a631dc0038b770d2e2f1c0058af3129228ec608847d12ca049c41f8b6514ba055c56f821d15d61c5c1a984c5154614dc3d282eb10ae350c6798d330b4a0b4c0cb82ab0fda296c5678c8c828325b469887ff198606dc2be8c8d045a173c2ee8adf107608743518aeb02821c64567871c836f215c661896b000e25945bb8af3107e2d9452e8c770d2e2f1c00589491476304423e8d43078a334c679815715be0874575871706a606dc1e2824b037e088410f86010ee61a6c61081ba836f32340a0cacf0516296c43d87ed0a6a0aac0cb86f50fea117209dc31f0c05049e5f881270282215c4b68cc3125234c463b800716ee1a5c5e3800b15e6252451d8c1108fa1f7438b8d43078a33cc4b58965049606fc110821f0c021dcc34d81bb157a19cc09d8a5c828332341e28c77000e2ddc34b8bc700162bcc4a48a3b182211f45f887dd0e2e334c42b812712da330c1a9896b046624a46988d4319e625941458a5b10f61fb455e82ab032e354c6aa86f50fea11cc0db867302772d9422886830391049e0938c77000e2fc44b287a505d6131442b8d4301d633cc4b584a507ea0ffc5518311198606e4061860f04ee16ec0ea8321028204ec169823107520602118c3c5000e2ddc34b8bc700162bcc4a48a3b182211f43ee871719a60d4c29b8d33032e0aac3f68a5b159e32320dcc96b01d6131455181270a7e215c0dc83a906220fd426282eb09c60ffc00389650f4a2714285814b16b620e4118875b0b6603e415082a304d2099c03a86f90f3a0754190816511821d3429281f30ded06e61e28c77000e2ddc34b8bc700162bcc4a48a3b182211f45f887dd0e2e334c1fa8cc306a6131455182eb0a6e25943d288571a8633cc69985a5032e0b4c15587ed14b62b3c646418182ca1e9428589f90eb61d3c3a685e50bba149437b831503e62c742c789e6824f31dc0038b770d2e2f1c0058af3129228ec608847d17e21f7438b89650f4a0bac26288571a860f1466980eb19e625ac3a0896d1a6224a411982ed10ae03ac4b5874112da0ea44948d31000e2ddc5798949147630443ee84c51a861a5c5e383c518ee25940c083130fca2d04246885f0a52102466186770cf6049c5b286d90372354a0c0c74112da24a4698800716ee2bcc4a48a3b18221f7442b8d430d2e) (q (ReplayFast.packedGroup 6 0xc4455b817b01220c1c63b830f078a330c6798c8d19a62b3c2408be506a620e40408bc7102e03d45468a5b0fda0aac23b826705f209246798939008e25ac0b18969191a259c1838c77159e330c29282eb062208c455b86b902f6001c048806d061e20e407a8a8d14b61fb41558bb315e6198c0408bc7102e0f14669843307421a142408be506a601a448a885d063e350c4fb8a610bb6121c6988157032e35543fa861108e211440af8b9685f30bac1e28cd306a60c441188ab70d7205ec1838c771a862fc410e81571a622af40cb884113bd0bde0e884fa85df2974228815f16c9099e6a18d53042e0fd43c3424982ca25ac292893912ce0bac4b482310d72182c048830f062220e407a822d156e05ec189844504ce0c4c292893912ce0bac023896b02c625a411886b90c161a243d08091061e0c4441c80f5045a01a448a885d156e05ec18f84c5126e24cc49f87d114f6092458a83ed0a520f4c44780571516163c5cd833907c605ac46f4267847e099c3aa8b1b11be2e5c1de83c1091205cc40d828884cf25a411f8091061e0c4441c80f505d608b41188ab7098a09244478b9b07c62c6c46f8a47172e05cc42d416b948e16b20afc93f15bd03d6003815b0bb6035c07a822e80db0f844a0406992d625a400380911272259c188852505d608c455b86b90626143c47c82cb077e01a41878311182a0e7c3078bde80d31b8c446809113aa01b4034899711d221b20aac34d0082055203bc075128901ae4468bf2808f14944b5800712ce102410b84c5120e24040238b330c1218143ba896d02be124c1898311061e1d4417740478a4a24e4480890700d6259c20488fb1642085c4b5807711ee058c49b8933008d057e4b684a4808f015c4b38217164223ec26282eb12d2275404885e5048e04145e38af317fa07240af800f018a0c440128053008e124c1a7896502ce0c5c4518173064a1e940b5807306e2268407780f11262195c1e6864f06de187434e884a82bf259c175896913aa001c10b8b2111f6131464682f7000e2ecc0828af317fa03045e389690122330c6798b21105a23ec26282eb1a860c4c183830f066e1b8c4748c77107232844468adf035e304440b847d0e32099c0af80a901a625945bb8587143e114421d807502ae0c5c2fc8c1910cd0bde02088d5062e2adc03a81fd05ed099e4b480910b762adc1334077800e259c26282eb07d60d1c5ea8313062220e4371888d07aa25a44ea809103da0c5c03b8075156e0bde0548a1e85df20e44b4892308462a5a0aec0bf150901ae20489670a4a085c1778939120e2404204852508be25b445788ad00d62ccc460896a80d7259c47d84c502b20084011801d05d627441a78a4102ba0414188806b048e0284541805885df241c480840912ce0bac29284d30b320df42cd815902be25b445788ad12d60bbc18985b711821ad2177c96709a60bac4b5815912ce2714177896900a62adc4748a6485df0d1c4608b32859723e45368751115502964b483d105962d0c052857483eb00d40e681a082ff05fc287897715fe05cc0fa819e85db001c42382c910710b4e4b7886710720f5c18b42cf92d626cc36980e6854f001c0fe89f0844b20e4112424990ce092418b40e994fe03a4059cae3034202cc22742a3927214944ea806b115509a60a2850b1592037606e822684cf21b4124c2e314ca115a11fc53b134508ce4b480e710ce0c74196833109d6209459784ed092508c62638407139d08b626380c3018a16ec51f89ce843b131c003809107ea1c542858217083e109c2498bd90451083e5798bb304aa2af4228820d879e2c12056c96d041a07fc05686a0841b001c4b48846841307f4069420397662bac37f84fa83c725a41ce814b0f55076619d8817000e2eca0e4c441087a1a5c5d980c0837325a40488a650732166416884090d7506ae334866b118e23444678a5e83471294477412796ca049a0c5c9770b5612bc0cd418192da06c449d416390ae25a20a3c7ed12d1047e2248543067903ce384872106b61bc2076c00304121f345be8bf681d300c451f408d92d2330c37884b2810f19741f44051959e12c2005c8d70bb2254a003c00b095a259c1838007018603140a340078016259c4b4818100a20f4401d84ad180203a40cd83070a7e14ec04685770a82150c60680071252002c18383d10be6051c2ba8525010e0bac07886ed00c22aca003c96b00160f4460080e9181a0c1c2bb8929000e259438982bd00ae13ac27085750a4a1e94175898281d3066c183849701d101464b3800b095a0c1c4b481810a7e14ec04685770a82150c01d80511252002c18383d112d6001c4b287a50d4a24541d4852911820c6c2d38147010e135407885890cb621cc324405192ce002c256830712d2060429f853b011a15dc2a0854312d601440c5408d80760f444b680ed02c6007c04680f3023e03c20c5c49b0be6051c292809b17cd051e51f87c281db25b416781630982051c0d181e301da10dc1ab41818016259c183895080a301443894127957a1cd455e8255024e0ada0b6c82f1a862162005c00b12d1044e005896881d725b4252814b087220f2005c00b132225ac075811300162884307855f02da022c4b3416d81d6002c2a0896b14421814304896d1431044e4b5800b10aa03ac003896512721ecc08981d905d2) (ReplayFast.packedGroup 6 0x28ec26486850fba2f944b28967098a01a4551896d0d4a34c43598cf305d632340b18cd31a8614941a980e5006e28ec4b384c5000e01a449c82eb0a4a046c1f089650f4a001c5d98a3b04aa08fc5bb8967098a01a417583e307be0f64076896707be0f8c4b287a5047e001c0488b77098a01a44b58743010217044e4809308a22b7c2fb85310aa2015c2d3861f149214a451f8959091903b65e38817157a083c5ee80d115be1cdc0ba80ec806f354c10b844f032e101c20282ab0b761fb40928bc7102e2af41f78bdd12c62694567873718ee0f4426083030b6e00dc5bb89650f4a083c0768ade824f25a46618b65000e2ecc1d08967098a2fc41758d430a4a034c1a08a5d0d0a13243ee8be501ca09545a48b47109a13ac3758abd024e205c56f8bc70e861cf414a85f702520f8c080811b048e113a094c5511152110a092c24109dd046e5d98041069e27540ac8561157a205c5e385c10bd903b61cd853081cb259c2628aa31a620f1466983530e5e08fc048896d05d632340ab823d18ee191c185835507a200ec5658517055614fc203840f0b76354c6aa8a1301e203b409280e481a7259c1758af307c22bd408289d480d325ac49c896702c614940348543128e0c1c188830f18ee057c08d896b00d2150c4a3800712ce0c44187883912d2024406986b90b76104208dc969078a34c44b6800710722ecc5f88cf312ce0bac6468cd31a8609fc3288711045a09045798b77178e28ec1d086850992205c3ee8be5159e330c0ab835307de1cbc3f68abd0556258c42089df081d01b605f827e80d3001c036806912da0c4c4b3852506220c3c1fa88fb02360c140548a9712d1046e4b3852507ea085c0038047010a044c13c822908461b8c1ea89228227001c06189670a4a0fd410b845b164213144b58a4b0746020c4b482e10196142c54b82e9029a108c4ca839f020e2594026816a820f25ac023858f040e14a2036c1ff03fa1ae44b3406992ce0c441878007107225ac4b48091020e259c188831305d61494004811317d60ddc034850f11f20b2c4cb88e9136a2c7a034c967060e31dc0348b77176610cc1d0852512720bac023896b02c625a4188811317d601b457986630d0a11f40408bc7102e041c30588fb07ea34c400486f906ee05ec18f8965078a330c6798c8d19a6350c48a885d15b20be452e811b0a4a259c188893917d60c7c083806912ca1f5c4b582eb008e25a4036860b0bca23ec1fa837702f61314227800901221e7c18983e307be0f641cf8b9b0eaa192c2f389ef07aa2fcc09585650a1205fc0a48ad482371e241df81e70e3613ec5678be506a6055c397853504921a7c2584113820e0024023896b02c625a4048806912ca1e7c4b38307061e0c4418981650226059449c8009008e25ac0b1896901221e7c4b384c505d614941f0809f0c420a744ea8a3f0b961794590821701521d3c1c48229045e096c2ba87890a120dfc464834310da05dc0b986c30795044e144860b122a217442f87d702260f8c5cd875507aa1e3c43388cb0c0629bc19086870d7208dc37c83590bca1684574874e822725ac0238163122a2174305896510be2b643eb8689127225a42ba8165001202443cf896705d614944ea87890bca091c1df874f05aa2a1c089814d016220ac27585fb0b4e04a4327411382ca0244114822f06fe02d43b4876510da223431282ae820f149449c8967060e044c0af830f062220e44b4831305d60a2408d83e1017e27540838286823724e4023896b02c625a41e28cd31986259c1838c7717e201a45bb8113176610cc23c83a115e6198c34287dd17ca0d4c6468acf0a4a057c1878311107202444b28cf305d6350c48a857502c214fc244848b1642085c08d8a5b05161fb443d82ab08ee059c19080d3015214a4698822f0b1e103c3b0898e82cf1ae42dd8081050e2f1c0b3881702d22af4152826717b5058649c83c519a6259c1838c7717e22ddc0898bb3086611e41d086630d0a1f745f28353191a2b3c292815f061e0c4441c809112ca33cc4b582eb02c6350c0da8b21042e046c52d87ed055611dc0f0832101a605842948bc70b1e205c5b28a5d04910a2641c8969012225ac28788f90712265c37188e90152223455b85bb074d099e07c82a0849334c40ab8611081d07861878311107216ec13f41b5880e293a0afc30f062220e45f588fb0026122c527406992ce0c3c18882eb0a4a08c435c815f16f208b441c81b512721494023896b02c625a44b382eb062208c455b86b902f6001c048806d061e0c7c034891510ba057c5bc883901ea2a340408bc7045a2bcc5fe8bb3018210f41838c77078a330c1898cf3191a334c6a189371266182c3448ad905f20d04342847d173a0d4c0f08af30682205c5fe80c10d0a25ac49b89330a4a2bac21d83cf0d2a0b64543863b15be22fc3c08625100622020f0cacf14b61fb4155847704ce09244fb8a61091634c42158289081e0a346aa85f103c21f3423788eb0f02219a0dac411050e122c0da88fa85f325ac5b288470d7a12520afc0070a4a24e44b382eb008e25ac0b1896904621ae40368af300d2245442e831f01222ecc18783110742198c342815f0fba2fc441c808101ea2f1c40b8aeb079e0b6417782f682bf001c5d983a10a4a24e44b382eb02c625a411886b900da2bcc33186850866))) (q (ReplayFast.packedGroup 6 0x1f5c01580290f3e0fb43058a4b012200244b3893712661494367868901261d543c78bf31196180c2b285910cea053407282d712fa0bec543880281d325b410483f907ea089459082e081cb131417580e509d603a40ff86210cde1be2072c2eb140e23942a8409392d6182c36786290b5100ae01b80030f3e25ac42e885f0fae0fb4292893912ce0bac525897b00d20f8c43984c5068a0414305805702020b5c052802911be13ac53f8329069e21ac44b8007012200940048a3f07ea07fc4b68387150e13cc07388990cc20c9c580402980d2259c175804b00520f8c318402992ce13144b580370c16000c3cf809112720024034896705d61494014896b006e182c001885d10be1f5c004894700a2017c03285eb014a2e1439d89b9034100a61a4839b005200ac080812501dd012e4b3804b15e9021e001803712d6217442f87d714961e7c0038939128e01a4023896705d61494269860b010e044c292896705d601a401b80090122292c4b584d30006217442f87d714ee021c30588f9004a251c02381630a161414284896d0462024c07680e500d229dc4b380d1009a018c2b340e581ca13ac3c488e507b2179c2a885290aca04942c8838d029a16ac3d7819f10720c142dc86fd0d0e096c548411381ca02444b5896709d61de446f88e5076a26545c38a270696164418b814d13f90396292896705d625ac03484d314ee021c11880ed006e0024001885d10be1f5c3058947009a159c028805f00ca17ac0528b8503421cec4dc40d18a4a292c49c896705d61bb44b5860b09d60c5c47280050bce1544294867512f9021e4b38091004a14940684033800e2bf40ad85da800725ac01b806912ca182c4b384d3012200944a382eb0a4a08c406880ed0d6a14944b38965004a0bac11884d3006e01a4089896512ce149410e8d3100d200dc004802512ca14944b382eb04620244068810718ee000c4b5885f10ba23e4292893912ce0bac034896509a629dc1188025012203440768ab7006e182c3d08009128e33cc0238c8d02c624dc499851b127e1f441f6878b0efe1c2c019809107a208ca019cc770066223c5c381e50f8219e419989d702ca1cec17a85db11a6021a019cd31078a334c661800717662de41d08af30cc61a14219847d0e320d4c3978adf12ca02446a1886710da13ac01981b9035623fa001c9391a86058c6798069000e2ecc4b281d116f229dc579866316ca297442483a10d0a13ec4b58cc3086612045f280e5078a334c1a9852512ce0bac2698231004a024406880ed156e00dc30587a1191a24dc4998acf015a26a456f87bb1152000c3968a8d0cb229540f940038e5e00cc52d80030fda0aca089c96d0ac61e7413d8112820f2adc4b384d301220c2c1e88aed044a2aca056ca37169e1fd444381b680a3017c031876e806713ac472864b1172235c375840f15d60142012c037001201a44b3812712d200cc4b384c5063625ac01b8947000e01a402386a7004a2c4c147885d10be041c2b2814d12da2a5c13d8562804b25a44b580371272003400780110b96182c3d0896705d614940808033006e1a9c4b5800d001e00442e5860b12ce002415e84c50636251c034804705d614940128053125a1ad418085e910ba217c472856509d622444b64025806e00cc4b589470c161b243c586a70f42259c00482bd0636001c0348047126e24cc292889d004a217442f85650159009604886a70bd625ac3058967098a0bac3da828f0d6a0fac44b80250a721dbc4ad812312fa0594002844f15fa0c5a093c965005a00c2019c03318ee24e4006800f0022172c5798bfd000e2ecc060843d12d600dc30587a112ce002415e806919e60bac646816319a6350c2928b6512761cc40188a491a621a14016805708fa25945bb8969198629741e28101024a1dbc09186610cce1e4c3e688870dd6212438c8aeb06a62b3c0db412592d6182c4a3888d0af602964b5860b128e186430e8b4b15b100ce0078967006e002415e84c512d6251c0348047061225944b480a512de17ac60080331595040632689610c9d03de41c89cb060903d65908827042d00ce18b83d112720c2c048896705d614942dd803314961bb4241822480670c2c2dd831709d60f44003809112d6011c4b382eb0a4a25543da8a6d05a60ddc55b85cb00661c4c07880570f4a17dc32d807302021922068cb2101ea07fc51f40938856069c5234037927201a401b8a7715e62ff40038bb3018210f4292896705d608c42628bf119e625ac64681631a8617d44b4896d078a08fc04985430a7e330c092840502e20c2c16d83731642085c2498bc718ee03dc07688d502e611e41ec80d113da1f745f2815703de2af45b288170cc606bc5bc8adf0d4a163c2fb8b02824b01a401b85f502c6259c292893905d608c40498cc30a7e25a411f800701220f146988a7715e62ff45d980c1087a2fc46798c8d19a6350c2dd8be3129a0a1c07a8bc7051a0774092896705d614940268053036613ac18285db0df20a8c04a83d9104504961f5854f14920f641828a130df202542608c7708f21c641a9819705561fb452d8acf0fba27b408dc35d06be18aa076c3e3164e24b44628041156e2292049cb0f17c6293a01bc06919e625ac49c816312ca2ddc0938069127214944b48cc301a6001c0488939078a2ecc5f88b770742) (q (ReplayFast.packedGroup 6 0x2b20a9cb49168e13ac464851f111617ba086c167029225a40488b49168e13ac1cb8395000e07ac5c68b8b03e2054c0188189030604344b48505047e07f450f80750dde04944b3410d824610140868493098a259a0a9c14902ba07444b2883706461a8c0b38149024e31dc4b4809116922d1c27583950a0a01fc4b6812d0dea34c411f89bb000e2ecc1d084331a86330c5c68b8b03e22bcc331868508fa054c0048cf317e21f7438b89850149054e5a48b4709d607ac07880730dde04944b3412792d22d245a384eb01220e5428286b3047e07ac5c68b8b03e200ec30d8097156616ec0788073024e1bba0a4c17712d22d245a3816709d6001c6a181d112ca05ec525814912d2059c0e8896516922d1c27581eb171a2e2c0f8884d02d6079c002876302e905260b98bdb12d2215c1e8807f1a621bd463b8cf307a62d245a384eb13762ecc1d084330122330c0f58b8d171607c429f88eb098614144e4851304562f1c293827b13da054c5f8847d0d361f7410f814882e705fc0b982eb12cd05fe4b4809103d62e345c581f111d61414153822b044e07fc0c2848f0d72259a0bdc96910ae05a20bbc07f12d905d61718969079a0f4c0b988eb04a6130c0be8a290006179450141738a3e0eec1ef896682d7098403a88eb0dde0f7c4b3416783a225944b48091000e1acc0b3896d15b608240ff818082cf25a40b3885702d3000c3d3416790aa25aa0b1c9690a0a08ac0c6839482c3001c5d98bf10a0e1f7457987170cc60d4c40b890f032d04f663b8bf10fba2614679813c82bf02845d68a6c82b3164c4b44157804225a40488b39182e292c4b687a68293261409ec717014904b64b484ff06ea0e52093c967024b0f645d1411392ce0f845e4407f92ce001c4b480910412142c5a48b4709d601fc4ca837306ee24ec35989650226150c3864113969225a45a3850b09d626545258429022501fe5a48969000e02445a3896b158a08242858b8d17160b4416482cd0b76079c1918123001a23c400186b312ca01fc0ed8967024a0c4426689db08261c0c113812704ba292c3ef88eb0a7e1c32089c003000e2b144b48091041225ac08982d105920b342dd81e70646048c09381248227044c0038969012208242858b49168e13ac4ca837703021acc4b281d0824f104c27a8a96824b23c437d86b312ca259c266831100a60d242da812515f62854535412592ce23c435986fb12ca1334029802d15f60d2401e8a74824716ec55b82248227048c4b383f5098a001c4b4809104120ffc2dd850b16922d1c27581128247000c3d3411394962c744ca81e7085e08941888492820b001c5d98af30cc6205c10781d08203150c00b80150022010c4b340f58b72067a077c691157a083431d40ed801a005455640e990ae25a2072c76d12ad01f61ca886700fa25ca069c7b101a6296a06fc03d100d03765d982f681a71a7c29a40d1900a180a065c68b0eca1d32063c0f902fa06a44bb40b58006244a059c85f122502b631380a48153102c10540a599a61fb41e283530359028e2628b528143000c48d4097895a2d12049c30b0b75021e59a8a3f027a0bfa034c0b50162287a02dc0c70e0d0166003809117e226945d98af317fa03044f687dd19e62c8c6a181ba8097143c270896a808f25ac012c0250812011c00384c505d616cc50f80b10259011e13d8025081213142468311061e20e2015c77510be1e9a012c94700062ca401289650f3e02440038a17132e244c13d81f703fa07fc42e885f0fae00ac294831b008728fc0ca402b80061a340158590806f02444cb8a17107229cc4c44033966e1d32015c14d17dd00964b580070122056c26982eb004a10242d9852b01ae08bc0ff81fd04f61fda012c2eb000e251c012809102b6134c2748afd08a6101c2028025128e13a426980070122056c4cb802904de07fc5964029818e0372012c2eb000e056c2698a7f089e00944a3896a804b1024048800316522bf2001c9690052011c4b58037128e001c00187b501220094034893912ce0bac292828f13aa00ac00d801f0066265c0ff81f70142028c02d805907d500ae4b58037128e259c0018939051e001c048802500d20bac292802b12d600dc4a380030c161ad44b3828f008e058c48a802500d20bac29284c500820d3c27588a505462adc5f581fd01520e22015c96d04122adc1dd84eb098a0102014c02500d224e44b382eb0a4a0f84310804b13aa025c2628a3f01ea1b92001c0371496001c0488025001201a44b3852500521314074804712d601a401b80250006217442f87d7000e024c3f2802b0aca0fe441c80ca805734c40038bb3010e2ddc1d08525127201a4023896b006e000c42e885f0fae034c51d8685005600a430584331986292c3cf83c5001233cc646896702c6334c6a187e50afa15942c8868d0cea2d940a689d318ee11f4052896b10be000c01b885d0fae011c3f285650afa16440a6893900d2274c63b80870a4a034c51d8967098a00ac0148b771986292c679816301a2001c5d983a10d0a10cc23e8b6514ba34c41e2896705d632346698d43168e02cc42484fb01be2f94567815715be0d4c056804281a313ac50380d0814b2c1c07280a505062b7c3758601056e2bac5f28acf02ae0d4c0218197168e0aac55d89b6812724e4023896b006e251c001885d10be) (ReplayFast.packedGroup 6 0x2445d98a4b152e287c114806900b6141c4b6824f0a1e14245798bc702e60c6c3048075102e016463b858f060e07140e087a90536015c12b82eb010e2c9c061835880b3012c4b4896b12ce00945f889a5000e287c1278bc71766141c5798bfd018227b43ee8a971a62330c0e4848117ca2af44b580250a0e006c00f87cd078a016203ac6630b1e2de2031c04b12d225ac4b3802517e226940038a4d1766330c5b289d30f5a170463b8bc700ea1eb44b58967004a2fc44e98c7716ca001c2e08bc7134a2ecc52681fd03fe2f8c35c82e502262bcc03140758a0e2bcc031c987018227b43ee83c51a8607ba025c00712d2293404883c512ce2ecc661806316ca274c4c38c770182012c031896b10be292c04e896903ea13ac11f8967099a024452581fd03fe08545f186b9072a0b945e28129079a097412c807501260de204ec7c712d2001c04882290a0a07d42758967018e0c5c04e828d049a072c111825b130206842448485000600c416183050b76025c27885e50e9502764b381f5062e0b7c4b48007012208a428280ad071213ac11f8a4d013a267c1dc83bb0bca14940b980f5061e0b6c20480a081eb16ec292896712d208fc00381f5062e0b7c0568389099a293418d8097014210243a281650a3e114c0ab83cd08d5012e5ed822f044e07dc0fe81ff17c6142c5e386b905ca000c4f6811300962bcc2b68d43068209ec40b8bf115d607ba063c23f04b201d4377809d87b2024e1ef807f8b5603d2031c967099a25ac42f800712d202440638063018e25ac42f885d149601fc4b4809300062ca203fc31b03ca259c266896b12d202440038229013a07fc41c8131026a04bc4d6807b132a041c5c340638a520c84031800712d22934287850b12da1dd403f4063845207dc0ff8003027a292c4b585290642018c4b381ff0d7213344b480910a760f4c246808f072204bc09484d11071018e0fb86a512ce0c840ff86b9099a25ac4b48091149604b42758129072a0e4c010825900ea098c13083cd00c6014c18282e5025e0de424983df0b7104f64b683ff0ca62c7454c85bb04da014c15e8a6915ae1d344f9874881d303a41fb40638d4a000c4b38349027a05e4031413d8a8e07043d48882825b000c4b3804d06920d8c03283670a8e0704136826f04d6206c0b28265135504a64b4809112ce13ac18b8393178a1c3c1a5410787c60552066c0cd12d103a64b384cd0f19024e4b589671496102404e86b708120c6c063800712d229344b38cc3042a155407483070126041a074c0031a86142c698896d042a2f1c18d896b10be21746798cd3191a259c0038bb31496005c63b80e9061e1ae409185bb0e020d8431080970b1e17945798b79057e1d2c21983a10cc60b643b48685102e277c23e8b9d014a296c56787dd09f60bbc5f840e992d61f94285896d11c616344b382eb08120c6c0f284cd10be2174525848d01d2223c1c58b8710160bc4593812306d503a653b896705d6350c2858d3112da08542668cf312d60244074804d069224b42fe81ec81d331dc5e38af317fa07240038bb30182163c5bc86630d0a11f430487e511c6163400183c509d62cbc1688211101a21ac07482ad04e21932074cbc70c021bac574816104ea1e843e78a310e99027618d84cd12d20244003822903fa07fc41c86b917862624316809d04ee0b4430b8211111e0e9a063c967099a25ac42f8cf3000e25a45268091078a2ecc6618bdb045e089c0fb81fd03fe142c5e386b912da34c40018425165210243ba8d43091a027418d8bff04ee09ec41c8af3020e2fc4316860917fa31dc23c82d1071603042c786170422137c4f68b7915be219c4358a2f0fba04143008be50375018e4b4809109d60c5c1ca825902d5017e02f806301e1025e3d487a116b501fe001891a80ef03442b5401792d601fc4a38097000e07444b286b303d62e345c581f100fe150c49e8943025225a404880ad047e03a400b8409027a259c03b8407002d01de41086b90b7626c4556807700fe005c204896901d207444b286b3015a250c49e812d1242225c379407783ee22f4140812d00ae1ea428788f512420aec37985730f260cbc3df884313ba123c1758853030a29ac1138879018e09841e3812500ed04f603f8100802f259c5c581d112ca1acc03f85430b4606143fd8d31012e25a40568837168e2aec07486f5198604a463b89bb000e2ecc2198bf108f221341d08b49032a003c00b81fd0d9a07e43288a1f02ca2f1c3d486eb00062ba44f687470bc6350c09e412d8006138204bc07f0a8604b404b86b30a062592096c07f12d6251c09484dd025905262618968825b01fc2a18950825301fc2a1801301d9049e5368151175504361008168815b0244003896d0362142c1048089127501fe4b480ad00fe25b40018bac815b059c03f896d0dea34c40e8896512d202445a48b4709d6052409680071a860e5c536896b024e04340f382c5015a05a441c885f0636000c0b940ad92d208fc5a48b4709d602441ca850503ce0e5c0a78153058a0b8c5c68b8b0a5a04b40568bc702ba1e942eb899f03f2287c1f185bb167617dc09441738eea246a0aecbc7047608e45ba40ad98ee26ec5d983a115e6198c3428b8d171614b442086b312d226ec5d9843308fa330c5b28b4715e6198c52e8817191a2e745758acf19e6)))) (q (q (ReplayFast.packedGroup 6 0x2ecc5b289870182106c63b8af306821a1423e8021173a0d4c6798d310e5e00743e682ab08da016c4078d4315a5012e0238966806f330c0148991078a001c5d98b65130e030420d8c7715e60d04342847d19a607446798947105a00dc4478967191a13340258c8d07a620b46618003128e076c42e800717662d944c380c1083600a463b8af306821a1423e899103a233cc07080e3034634c402f896304a22f1c40b8aeb0e2e06dc1778b790fae1b5c34689b9003d017e00381a31a62259c2668c8d105a330c001894703b621740148991078a2ecc5b289870182106c63b8af306821a1423e8cd303a233cc18b8a8d173a054c0388353029a1cbc0b18b79028628b41778bc7109202dc5678a5b0fda0aac0b682850de221ec0c4829b0235012e56f82b7085a02dc38b8acf06a6012c4b18019005231dc0038bb316ca261c060841b15e60d04342847d105a0adc21680b70e2e330c4a389910006076c0e88cf3003e052c69881b700e607cc6a1813d0a462f1a025c31716222a340268d3114b61cbc3f682ab02da0bac14286f110f6095460c8051069230744e84037928e024401b8091105a012c4a3800303b602444b3830f00be0f0c0af8087005629e42bb405f92ce1334187831702a601340a6834902c6017c1398a2c8097012c0148991198631dc0038bb316ca2bcc56f894700062eb404881e31a6233cc00c89631a8605c45e3813d1919012e18b800910cd00de025831b0eea00dc2758153029a02540b18967099a28b413980f4812b0244481404b8096001c0148991128e000c5d6809103c634c44168cc30f422bcc6798b6518ee2ecc00c89630786057c204802b1a861f944b386b7178e323409e8adf0eaa25fc2f2809516ae0dec182404b862e054c09f8305006a012c2638153027e0c140a68003128e2eb44b381630eba05940338014836f334c1e283530e5e2b3c1288bc712c6006438d816b01a621ec3f682ab02da0a1437882210c02350c05241a7850a05b20b1c003128e076c42e87d70bf61b5c3ba8590827b261c06083410d0a205c5758acf19a60f1420d847d0e2e0d4c397842d0c7605ac069814710f60aac09e81e08053251c0018ac512da076c52589690052069c5948409129e259a014c003128e2b144b681db10ba217c00389690616131c1e8809102ce292c49f800912de137c43388390052058c594840916aa14fc4b38307008e12742494167955e292c5a1408d8b5e330c04e8709034a156c04681b6806f00dc0b34173806e05ca07fc03701fd05de01b8176816700dc05940a1806e0282052c037014900ae01b802a825300dc094415f806e057a054c0370151065e01b819683c300dc14541db806e1e9a0ebc03712bd02d601b80b4839b00dc48b41c5806e246a0e0c037122506ee01b89188373271c2dc41b788ee06d2005c00b11ae1eda09ec22115a6180409e41b5906a1ce40eb805a836713f42ad41af9766205c0b5825517b62f745a4884d15d106b620c83ee80471e6401141ab89d6158437582df0b42086c32a83e3089506a6125821f0d3e30b20d3c969012200ec5c4803907ed05b6230861302da016a0d2c77b12d106565fe80c10d0a27b410681ae80eb2ecc488807510f6154c04e4055817e01520b7c7b102dd063e2dd80f181220f44078418d815a25a20a8c2ab096a054207fc003005603fa0a8cd3312da350c29b8150827b1ccc09e418b998625a41e2816e8313205c0b54183886a26620c0c36700e105fe4b583e30c161b3a0bdc07b044d05e6447888d0f9505de00187a6824304842ea818a82eb292c2ce4173860a16ec01780f101fe0c5c287807882d714d400b871a82d3292c3ca41678006057a0b0c05307d505764b480911346063c1e9839482b3014c026854d0609019e03380970ce1055e09f89d282ab278c0ac4153839a1fba0a8c73312ea016a09ec80f00b504ee52d803712f100a60148390802b030c00a8bde826b07f4003857881db004c076405b80b600dc20a413186261b42097c47f041d04b635385648253000c0b940f7800e03da093c5bb0449047e0038268820f069409340e583ee039203ac7d300e903fe001891a810f292c04340b3928e02ca07ac311005d03ce00382088113001c04440dd800e08aa063c007139102de00380dc813b03cc4b34093800e1702043c2d10731021607f8af280fb1a142648bc080eb2ddc4b284510bf1016e02d811e80d32de40038bf480c72de40038bb30741016e01b83b080b31e842ee874a8097021406180e6806f215c4b44029932e01f2012c967098a1e6a011c5c5151d007e00f8a1b12d5007e00f885512d5007e4b380590096000c4b4809102b607dc031896b004a2fc44d28023003e133442f885d19e6001c5268cc300b6143c47e822700522bf412f8d53112225b469880370636014c29486a5038100de01b8c7700d2001c5d98bc7084a000c4b384cd078a334c64680170f520a64529874d15e6175c6128bfd110e03044f687dd09022f941a9872f159e296c3f682ab02762de45b98817157a21ec378828508c211ea034ca0f038e015c09d405b92ce01640fe81ff0d72012c00189690122056c03184cd12d6217c0038a4d12361024246826d00b610244b3817308aa163c05b405b92da0ffc285802916590166031804b12d225ac4b380250006133442f8007149a) (q (ReplayFast.packedGroup 6 0x25b40fb800303ae076c525800d077e03240258b290a46102447d400d92d202040fb80070122259c004800d057a0144014896d128e000c0ed8a4b03ae182c00289650012143c07f852300921f94465897b0f1e1b3a028c22b047608dc5f5400d805225b40eb89470c1625a44b3800d062d012e048822b177208e411d8a288093251c020800512ca259c3d1800907da182c4b4800d01020c5c3cb896705d613142f2802507c61f542a8839b0c3a0142020c96912ce00a44b6800512ca251c02480030f3e075c02381db013e292c42f885d07c20bac3eb800900961884020831b0b3e28fc0278091000604d4153837b02ca1d3458c8ae9070a0452020c02912da075c4b4800512ca251c00181db10ba217c4b383e105d61e7c31080070122292c04f84c5062a04a4190868d0a1e1ae43a68b1900822cda027c96705d60f8426285cb0d720b6c5e6404b928e00144b2802912da000c0ed81d710ba292c3cf85ff13ea1a340ea404992d2259c014896d128e0f8400181d703b6292c560403792ce131417585b6805f03cc320402992d2142c048800712ce03cc44a827b03fe033a00ac6a50a5100361758523078618bc04c87b8800b259c0028009128e182c3d0802912da000c266808b12d2024428582e9008e0ffc07980370d12003401b8005005225b44a3860b000e25a404880f3008e142c00486ad0d5614a461380b513c60554492806b0812219c1d38317156e01e413d8970801b1fac51c804901ba00540038969012200a44b6850b099a0ffc02480dd006e251c30587a101e6011c04580090006003418d831100a600bc329827500962c742948ad714d21d3200ac123060a2adc18f801505720e9c2f28671062e0f344f1888f0e960594026885d0d9e1dac132807711422a2c31181bc809725a428580910dc60554382806a809320e413d83110ac500de014896d12d2001c26683130ac609ec4234029800a000c4a381db10be21743e88967003e13340a6802906261f943ba812d14de05940c38193038609d42474029800a25a44b380470006251c0ed801f10be217449f80090fa2182c01488e3138a00dc13e858d0b1e161402b82eb1066012444780e70321012602b89670f42000c367817f10160bcc31e89d1057e15641b54037806e182c4a381d7000a25a44b380290d1233cc023800303b6007c646800717662bcc5fe80c10836217c42e87d114721e2c3bf893f15be002400b8cc31496271463b87750a5204b4594833316f20e9c6a182d915762dcc44788ff05de1a14367820308fa228438b8acf0c86296c0528d31029500de4b48003128e076c42e885f000a259c53b83130532188435c832101a22e7a002cb67000a000c4a38969012200dc0ed81d71496217c024850f165204a4204804b009e01643e48bfe80b325a42848505042a086402c829906da016c08b811900fd016e02c896901721f941b6805b0396073c20687990b560524475814f15f1016e02c89690172131c04881a1033e0ac4451849f0b720d0c0a488eb15f21bbc168814f0e4a29e4253810317e501661f283db0b5601fc148819c809f001431089688097054c09f821917fe02ec5084049800a013c0a9813f12d2012c0248967099a02f45ea86210609013e002804b00b2013c4b4803703ae000c4a381db149600144b3804715820c5a027c00712d2016c4a38409014200dc0eb800303b6292c00283bf08b22f14083815d026e012c1e686e70772026c182804f0062121c0cd804f09160a7c391405b815e27c202cc005006e075c001894703b6292c4b4809100b20efc22c8a63178a0e540ae82d1026e0f3402d813f00960ee404d89b112cd016e001894703b6292c0eb86e7000e0244113817d00b6147c2d5405b8342067c45187250626044a02cc00712d2024402c8005006e075c001894703b6292c4b480b9023a029c130808f00f605741e684cb00b6292c1f28ac080b716ac03f85b9033604fc109849300620364041883080b30c5c0ad8afd08a9012e1f08966806f02b44b44005800e000c4a389690122001442f80b303b606ec204896d0a1e03ac0a586070ee20162002c0ad0006251c5d6804b006e0444014899119a60f14661804b000e2ecc5b289870182106c63b8af306821a1423e803700422e741a9896705be32341df801d0f9a092c6798d310e5e017c038805b009600dc010802913220efc4b382df00be01c4698800717662d944c380c1083631dc57983410d0a11f45ce8c8d003a1f3412580051986000c4a381db175a33cc00f814d02c62b7c0398003128e076c004885d13221e845848a5f0cea15f4301878f02fe1b3c4cf8635057d01ce21680b7159e296c6a180a480b72de452e80b7159e296c3f682ab08da016c4078d4315a501c62668007128e26440018bad02ba076c0488b6515e60d045d98817178e03245d7899f07be007c0408293018e04fc35c85ab0aee071c594815880bf26444b382df099a001c4a38003175a0efc0ae81db16ca2bcc1a08bb3093e017c40b8bc701922ebc4cf83df01ca094c00f8081052612242428135030a0b6c596405f991a259c125801d0096330c4a380291322000c5d683c5000e2ecc5b2898701822bcc1a0868519a61e840e88c7700be191c52d8acf15d613ec1e78a5d05b22de421681ab15bd017e014899119a60f14661804b000e) (ReplayFast.packedGroup 6 0x28fc22a4009804234c4679896b10aa334c6618969078a00145f8800918ee25b400c80370a521a94034847900c62de4579866318221f7438b83530e5e2f1c0038bb3102e000c50d885f0056292c4b38c8d159e0fbc3f682ab00720064010896b006e14a44b4800912da259c266801f0642000c50d885f005600b452585f7111a061c0c98191007a0b443fc831310e62834011801912ce133400f84050926064a011ca3f107216ec04b8023074500f64b4823f012225ac0028995104a1b841de83c109d6038406d8b5b0302206a01ccadf020a21ec01c882d178a25ac01b8529064225a401680211a62330c42a8cf302462a34378828502d900e6679896b12d221545e38007176600844b680190a521a945bc8663102e330c0028bf1001231dc0318c110fba2b3c1f787ed055634c466983c500d211e438b83530e5e114403a828502d900de00f896b000a2fc40048c770032163c034847900c62de4010896d1a6225a4661885519e600dc5ed89631082269434f821313be141c5798c8d173a198c60887dd159e296c6a180a4806f25ac0028969006e2bcc310850703fa2ffa01bc0211a6225ac42a8cc312d200145f8800918ee00642c7806908f2018c5e389ed0fba1c5c5bc896d000e2ecc3318817157a2ea43d88967028a350c66983c506a633cc05288691576078443d8c8c801300dc016800712d625a40488a1b0006007c05880d7001220e44cb8b290812115201bc9690122292c2638039007a25ac0018a1b12d200dc2638b29081200e424983d1065605d201ec0cd15d900e61838966806f292c4b4809101d100b64b5800712d2024450d885f1496000c18d80c5005600dc4cb802d061a18ca016c96b000a031401b8287051a09fc29d853f000e25a404880031436217c18d802b01ba265c0168967099a0c44029834906d609841b4402d803200844b688e3006e000c4b58a1b10be25a418d8007005603140488a4b00720c4c50a88a712ce2b4401682d101bd00e600c802112da238c4b58005018a00dc143828d0f5209fc29d853f000e25a404880031436217c18d802b01ba14a43528a4b14d610fc16887bf0b2a2654568891d0ec6074c02284bd075500de4b3801117c5008600f814a803b25a404880f30a16223c44689ad074e0b242dd4019800e25a40488a4b0032052c28582b901e602242e9893b044e2d744304019806e14fc00f8145027e00e463b896b000a2fc45b2801f007a1f746468acf12d625a40028bf1178e2d944c381c918ee11e400f803d0fba1c5c0208007028a00dc29f823f1766259c266801912d634c44b48cc310aa33cc00e802104961f3452d8d43014900660238019009a12241a4811b15ea00fa01cc969047e024452583d102ce00e401d8ab302ea24ac1638121031d011e4b5800517e2001c5d98bc7062e158402a803f957a2bcc01f404199e625ac42a8c77198600145f88b65003e00f43ee87b1028e0aac6988bc7130e072423c871712d20f140b7872f034e31dc646887b12d600145f88bc716ca261c0e48479000e34c45d980c112d202b4661885519e61bc40df82210d3e18044f687dd0e2e1ec46a180a4807b001c5d9898701822f1c34289ed06822f6c57982130a0d00de00f896b000a04fc076803708121fdc4b34037806e00f4451848e807b00dc248813f007a2c3c2dd403d92d625a4002823f015a024450d8a4b000609fc140854b0432084c0e2829b123a0d0c168818314da0f344758513176d00de4b58005027e03b435c896680470d6461280668033006400e80228057142c594877512d900a60488621059203da006c1fb03be07942d3800d005200242dd8b1502ad00a600280071766003405f8af317fa03042d3896910aa33cc64683c51986334c5e38bf118ee163c46586a916ca00f456f833b157207640ca807d1a6203bc3ee8353047a21ec0a3872f055605b414286f103520272006c7a50b4e18244b48091063607ec0ef81e5178e00344b4809107a20142006c57d0b1e232c02886a916ca00f43c78adf0ede2ae45c38d3112d2001442a896719e6330c0038c8d03b22fc463b8bb3130e030419d86850fba2b3c1f787ed0556334c1e2807d06a61cbc1f183d314961314175800d03fa20e40ff86b905ce1b84202803701f60b441c1810b108a2044225851f0a2604ac1b4400d800a0764661896910aa001c5d98bf1050e09fc07e80850a7e0774077887b0de20a140b64009861625a2002c96712d2011c014896d000a25944a380090d5e1ac4294800303b50026002896512d200a44b68947001202440018bad03b6217c42e800d18ee0f4426b8051025214a4015812d0a1e2ed42c883a7065605340cc400d800a251c02080071766005c0068bc7005225b400181db10ba2bcc5bb885f00ae251c0028b770082005c0038bb3001a2bcc3318bc7102e00a44b6800303b6217c42e804919e6075c661896912921a144ae8c8d1a620074010824b02ce1f3463b847d173a2b3c52d8d430149015e41682ef0e3634c46798cc312d20f140eb8cd30cc625744a48685102e01242408be506a61cbc6468acf01a61fb4155816d050a015c014896d03ae33cc4b48d311986258c42089df1a86029202bc16b10f61bc40df82210c02350c0524051821e232a024caf30cc6252434284fb15d62dac177400d928e001c4b489670052))) (q (q (ReplayFast.packedGroup 6 0x1b8c4b48091059e04cc0138304801b0024005810d12da00042638aa2801700042a181ff03fa259c35c8be311c200064b3896900020c1c262896b001600042a1870300320cac5da400b8012000c0ed896d158a00064b3800f15e628ec4b28007178e25ac0028bf116ee00045b28a5d035e31dc646887b17662ff40608c110fba2ea400b871b004633cc4b48cc3031a006c0c58d43001a0024005400d9a621cbc00686f1027606946a98d55055611c446c81b3036900364b5800517e233cc0df82210d3e180433280a880171fcc0bb400192d600145f880071766003c5798bfd018228ec60887dd18ee00840148ba912ca1a944718b770046330c00d818b12d20244006893d1286150c2c787a50012000c00588ad0f7a073428780010582032c33f82270d82105c21885a312cd000600780010bae25ac010896518ee163c0068543128624f44b48cc300362ddc0038bb315e628ec0028bf117fa030460887dd0046062c35280291752002c3d28d43005d000601080090006259463b800f12d6163c0068543128624f44b48cc300362ddc5e3800717662bcc51d800517e22ff40608c110fba008c0c586a500522ea400588ad039a248428787bd0fc600040168adf11c602443d28cf30e960afc6a1802f10822d3c3b4875f0b0e037433281fd0b7629ac4258c8d19420232017c8e318ee33cc351802f0f7a22b44b587e3040a003c36e831909b221c4154402f83c221ec646400b8122003c3d28cf312d6000c4608315063e17745a582bf056a259c6468d430d4621ec26286f103c2069444d82ab0016065c69880f30ca500b6352800f12d6163c63b87a519e60024001861507ce0c5464685dd09ce21ec15f86191a861a8c5a681e08053259435288e3001a003c4b5858f178e001c5d98af31476205c3d28b77000a2fc40048017157a04bc56f86150b2e22342fb83150bba139c38f86191102154443a82f2804300344b689670fe5006e63b896b000a2fc40078af31476006a006c96b0012000c0e081db081225b42528b7f0dc625a400680c502f1006e6468967000e2ecc0078af317fa03045e38817182206b200cc009000604e40e6400d92d20244285800d011203da007c0190a86002400181db12da003a00cc9690c42006400d86b912cd006e00d896907f225ac080896d000a00240868710803725a431085cb003325ac00281fd00d9003e4b389690c4202440798140801b25a4004817703610026004800717662ddc1d0896b000a2fc400687dd0d0a28ec579801912cd003600389690122292c006801b001e142c08f8ab911e200a40a58b1d006a05ec18b400f92d621544b4800700122ddc525800d00362d944b280911436217c001896707c2003c2ef8adf111a17dc3d282eb005e006c31f896b003600344b380bd10aa25a43108cf3001225940108007149600b4661800517e22ecc5bb843307ba31dc38b8a3f07c22b0426282eb0f4a34c400187451a860594052837b08a63554239804e805f2e142fe8b9b0d1a00ac01280331631003e00d896b10aa259c1f08c8d1a6225a401087ed19e60aac6698cc3078a00145f88007176600245bb843307ba292c006802d18ee1c5c1a98477017e005c5b2898716e625945e3871b035e003c43d830f0072009401b401b92d621546798969005e0a14003800d0036030c062800912ca005c5bb8b65130e2dcc5e3800517e22bcc52e81af17661c6c6618967191a0274332869f0de221fc49a402f92d625a40068a4b003600bc698800910aa00843f68cf30556334c66183c516ee008c1a9847702d900be06289690a162ae417680d4803725ac0048965001a25a442a80210fda33cc1558cd319860f145bb8bc7000e2ecc00b8b65130e2dcc011835308ee00145f88af314ba06bc38d8a4b12ce323400d896b12d2001c0488a1b14960f440b38157007612b4600877713a60c1c07880610aee0fdc06684eb0432020c30d8172803731dc43d8039001e0ffc6988037037e1bc4142816c801f323443d80390036259c4b4823f000e0244002802f001e07f407989bf027e04d413f8b5b1a62141407c853f006e00d402e81a1093e16e403089af00ca23ac09283f2805f323443d8969198600bc0d18d31006e06fc378828502d9006e4b480910036047c6988036807325a4661824b0de20a140b681111a6100de6618969000a2fc42b086650e420a140b6402f806200d40938316801b25ac004896512d2215401087ed000a2fc40038bb316ee10cc1ee83c51986334c017800912ca25ac42e885f1032286c0b4896d0d4a14a4006402f98ee1c5c1a9801519e60542011c96b000a2fc40038bb308660f745f2402194960084011802d12d600840b4896d001200544b2402d817e25a41e88091007604546008bf90199008e4b5802102d225b40048965004600545b2402380122bcc51d8b7712ca25ac661800517e2001c5e38a5d035e21f200ac58f00290086004896b198600145f8800717662f1c63b87b1004225ac6618c770f62259c003800517e22ecc5e38019102e2af434f8a5b159e3232010caf31476205c55e869f14b618e200cc00916ee25944b589690122005c5b9898716ca02f42c7802f0a521a944b6400992d625a401b8529064200243108bfe8013007c4b580370006286c42f8969000e00ac0168091001202c406b899703fe) (ReplayFast.packedGroup 4 0x3c00485bb015613343b340098002001c0b88964800f00044b38a4b001200344b6800f0c1e270406180c5000e07dc2df80910a4628fc262810913fe002c00a8093047e07e418286b905ba0edc18b83e303d200d436787550336223c0dc400f92ce00040028007001a25b40fb8091050e08d4115850f001e217c094831b04860e8c122824117d5003e0008005000e07dc1438235048a090400187e7081223ec4b3400d8002001c04881f70d3208d40008005012203cc0fb8287018a030c2dd8401059218b44b340098002000c004800703ee25a404888550102217c52587e512ce00ac4cb804b01ba01bc11d823717d6031415e4009800200244b6808b12cd002e000853f052e1482004c00303b500064b3800d12da00044b580050e2a00242a180ed0e190026006896d00021c54005896b00121ad41f1889112d2142c1ff800f003a0ae4098802507d60c5c0298122801b25a400b801912ce25ac002854301da003408082a70609006600b85430a1e259c00c800112d600140768a3f008607f43e44019800213341888018802f002400181da801f0ddc4b386b902c22ada006c001018a00c428e400b801625ac006896d00120014307827f0a86000c0ed400d800e002c4b48846801725ac4fd860f0012000c0fe81ff001606ec287800d0626)) (q (ReplayFast.packedGroup 1 0x259c2a180a3000225a40018081000a259c00885430085001600080030a8600142dd855e800725a4006896d000e000c0ed40078002259c0038965003e) (ReplayFast.packedGroup 0 0x25ac00080050026259c3cb8002800b00044b3800312d2020435c40038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044000106000008400008000000000000880048000001820240020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044000106000008400008000000000000880048000001820240020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044000106000008400008000000000000880048000001820240020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 45, 53, 59, 60, 87, 90, 103, 107, 159, 178, 183, 205, 206, 212, 230, 234, 243] 0x8044000106000008400008000000000000880048000001820240020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
