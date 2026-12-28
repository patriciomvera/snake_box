import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239471865)) (.fork (leaf 0x15623445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x15222414809)) (.fork (leaf 0x1ca29451825) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31833) (leaf 0x13583a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be33c4f88f)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61742d853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1da3345686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca1d434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f478881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434839) (leaf 0x139842))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5563234)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44680d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1131c7)) (.fork (leaf 0xe619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1161f7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x20220438841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1131a5) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21d42a835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1622bc568ab)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca19422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x85)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb956b236)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642a849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2444788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1941a825)) (.fork (leaf 0x15e2b45588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb155b2b4)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac33863)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d44c839)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10c145) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa33462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec4e89b)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1bd)) (.fork (leaf 0xf617c2d81b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45688d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c470881)) (.fork (leaf 0x13a26c4681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11b806)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x11218d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635c69893)) (.fork (leaf 0xf61bc3584b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722c454889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232462889)) (.fork (leaf 0xd619431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa25449815) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1b23542c855)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023846f8d9)) (.fork (leaf 0x18622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c821) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5702e)) (.fork (leaf 0x14227c4d81f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43b859) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x115195) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023f44087d)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1111e3)) (.fork (leaf 0x19226444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc3d802fe)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c23817) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394718a5)) (.fork (leaf 0x19626c45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc32855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba3544e895)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b61742d81b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1131ed)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a23346284d)) (.fork (leaf 0x1ca1a432845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023e478881)) (.fork (leaf 0x10f19b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6565234)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21842c857) (leaf 0xce595242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x10e18d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19231c62889)) (.fork (leaf 0xce19431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c678c7)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7506a)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1151df)) (.fork (leaf 0x12622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2344580d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a432829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x10aa13) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec578ab)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a625c49883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b44682d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x87)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba56d236)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642a849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0xe21b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b627c4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b875) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb255d2b8)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc217c2d857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10f195) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023c440871)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x19224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1171b9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e234466851)) (.fork (leaf 0x1d21e434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca35462845)) (.fork (leaf 0xbe15c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1141d9)) (.fork (leaf 0x1ea1d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da394568a5)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1171bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0x124898))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17a2c45682d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b432825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb8569236)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 29 1 5 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21e42c857) (leaf 0x122894))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11518d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xf61ac3182b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c631461883)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c436851) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846c8a1)) (.fork (leaf 0x18624c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x121812))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1b635469893)) (.fork (leaf 0x1d21e434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1722844c889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3446784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6604c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043e841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123896))) (.fork (.fork (leaf 0x10b133) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc78881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ba3344e88d)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x11e23445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4d82302)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe15c23817) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2d857) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de33c5788f)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1b43582d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219422825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f470881)) (.fork (leaf 0x10d19b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5d64234)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1151c7)) (.fork (leaf 0xce19431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8c5)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x118a2f)) (.fork (leaf 0xfa1742d81d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1a433847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x72064)) (.fork (leaf 0x14227c4e899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1121df)) (.fork (leaf 0x20220430841) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec568ab)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4778b1)) (.fork (leaf 0x13625449883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45282d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7)) (.fork (leaf 0x17a2744681d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb9d6c236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21642a819) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21b435865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x138840))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb1d5c2b6)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c632c61883)) (.fork (leaf 0xfa1742681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619430))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc35863)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234466851)) (.fork (leaf 0xf21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca33462845)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1111d9)) (.fork (leaf 0xea1cc2a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1161bd)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xba15426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c460881)) (.fork (leaf 0x17a2744d81d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb7d68236)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0x122814))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239454869)) (.fork (leaf 0x11318d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232462889)) (.fork (leaf 0xd619431823) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18e31461883)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c436869) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846c8d1)) (.fork (leaf 0x14624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae31c61847)) (.fork (leaf 0x10218428821) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ea1d432835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec5b8b3)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5b036)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf617c2e85b) (leaf 0x123816))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1da3946686d)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc7c881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e43a869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11a804)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc4087f)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1922a444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4581300)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x1962ac45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21c434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xea1cc32835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3545a895)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1a432825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e470881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6d66234)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc35863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1a233c668cb)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x79072)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5589b)) (.fork (leaf 0xc21642b855) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1541a815)) (.fork (leaf 0x16e2bc548a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842c851) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1942a835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1bc35867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xa213c2684b)) (.fork (leaf 0x1da2f45682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12c828))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5602c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21642a849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b45582b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346584b)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43b869) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb2d5e2ba)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa324628c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x114195) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e440879)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10d1e3)) (.fork (leaf 0x15226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc357f2fc)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233448851)) (.fork (leaf 0x1d21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0xde13c1780f)) (.fork (leaf 0x1111a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x110197) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1181d9)) (.fork (leaf 0xf21d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2dc578a7)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf616c2981b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1121ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c45682d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1d432845) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5)) (.fork (leaf 0x17a2744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1131e9)) (.fork (leaf 0x15e2444788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d236464889)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x15e2ac5382f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18628c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642b855) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1161a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101c7)) (.fork (leaf 0xd619c32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x112a23)) (.fork (leaf 0x1b22844c889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ba354668c5)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c698b3)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6704e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043c841) (leaf 0x13b846))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf61742d853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b45588d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4d62234)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2781f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3345688d)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c64851)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394718a5)) (.fork (leaf 0x13623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11f80e)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9442e143a98b062b9a1d3c8b110f6233a1d1c49f0a610236046867115c10e7626a84dd014e13f411d41f795b2061c2ad81f686830d241a043998ab615743b9438b95b62a5c3f2438984861ec437d86f4870f2b9c3d8837b950629921bac41d083208ea1b1c8f911e608f21afc96b06bd0d864d789a715e507c60f8894b06bf25bc11e4341868208da1aec6710cde040c1adc139027608ea1a8c913122e08e219ec8ed15bd07c6570894703e2252a19bc3bf077608da199c387071a08ea198cf5f1edd0a5e14b8dcc865f0a5c6e5432d852e3722195c2971b8d09b61368ce2865309b4670432784da337a192c26d19b90c8e1368cda8317062c66a43218316334a188c18b19a10c2e0c58cce8613062c666427b84f632da183c27b19690c0613d8cb285d709ec65842e784f632ba172c00b194d0b8e1548c5485c30aa462942df8552314216ec2a9189d0b6e0c78c3285430a8461142d985423082151c2a318290ae61518c128513301415c828917ed0b5e15c8bf285a72b5444e42cf95aa1c72165cad10ce50b265688622858f2b643be8b830ef50b161e2823685832b7c2ac831d06f10a9e37686ef15e50a5e6e080011b8507de0fb8ad8851f2b7c026838100ba04ba013c12b004e04c2145cadd06d601241b9428787661064186841084f732ac1218cac83173324665818983121c6c0c58ada8313062456c427999722cbc65d426d99ae092c66c41199932325c5938c6e82130424641400b8016324c641826d00160a341548c930232311462a8c6700160aa40c78c930232325463d8c7d18de318c62982c1188509b662c8b2518b504666418c3b163a30f2005c2c502320aa462b828d18920a9c61c82a1185209ec13c828705160a3c136800b1eda3dac5dc400b80162f1a136c26d17a90a3e1478bde85170a2c5f64287850e2ff213cc279181909ee14b8c1a82330aa4146818f05420a8c6358c6d18b2316c62a8c45188e30ec61a8c23182a0464144827b17ea2fdc5f88be503222f8a08ccc0502322ffa162c2a9051a063c63f8c8118de0aec6338c55188e0b066198c2b162a30b215dcc6f18b22c8c62d42b985722f8411f8be2857309ec5f242a998960914626428d831e0a9c61b418f85520ae4146828904f6301c6048c0117ea2fdc5f88be5031e2f8a15cc2a3182d0aa61508c24854f0a9c151829718310a9e1508c268547303c0018c10854330741208c1e852f09e41468c0a84f30a1c13c8bfa850f0a2c1438bea85170a3c1458bdc851f0a3c14b8f6b1ed22eda14bc00b17890a3e1368bd2851b09e41448bf884f30a1c13c8be8850f0a2c1438bda85170a2c1468f691ece2ed2146c00b17850a2e1368bd0851309e413d8be684f30a1c13c8bd8850f0a1c1448f671eca2eca144c00b17810a1e1368bce84f709e45eb827b050e3d8c7b08bae850f002c5de427b84da2f2a13cc27904f63d947b18bb084f7002c5df4279979a09b65698bc880172b3c5dd400980122dec005426b80122de4005425180122ddc005424f80122dd4005424d80122db4005400780122d240054005800a2c0c003424b800a2c040034245800a2bfc0034003800a2bf4003400180022bec001424380022be4001424180022bdc001423f80022bd4001423d95aa2b44577423b95a62b3c576423995a22b545754237959e2b4c574422d80162b2c004421b80162b1c004421980162afc004421780162aec0044215956a002a108cab10015083e557800a84072aa40054201954e002a0ffcaa5001507f6529800a83f727b400541f993d6002a0f9c8ad000d07c6455800683df22a400341ed914e001a0f5c8a5000d07a6439800283cb21c400141e390de000a0e9c86d00050746433800a839b219400541c38e52001a0e0c725000d06fe391800683731bcc00141b78de2000a0d9c69d000d06a634d800683471a4c003419f8cb2000a0cec6550005066e32980028333193400341978c92001a0cac645000d064e3028002832317fc001418f8bfa000a0c6c0070bf600120bdc0070bf200120bbc0070bea00120afc0070be600120aec0070be200120adc0030bde00020acc0030bda00020abc0030bd600020aac0030bd200020a5c0030bce00020a4c0030bca0002094c0090bc6002a093c0090bc2002a092c0090bbe002a08fc0090bba002a08ec0090bb6002a08ac5d9001104462eb8008821b1754004410b8b820022079c5bf001103ae2db800881c316d400440df86660012069c3310009033e197800481970cb400240c78656001205ec329000902d6192800481670c8400240b185ca0002057c2e3000102b60cf80048157067400240a983360012053c199000902960cb800481470654002409183260012047c191000902060c7800480f70634002407582b60002039c155000101c605a800480df02cc002406d81620012035c0af000901a6055800480cf02a40024065814e0012031c0a500090186051800480bf01cc002405d80e2001202bc06f000901260368004808701ac002402d80d20012015c067000900a60328004804f018c002402580c20012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0xf8e1f18ae087cb0f9457043e987d22b8224ec24d09390f9e1f38ae08c63092c395462d848201da1b5c36b15b900be11f802e86d30da456e4335800a0cd20d0c24b034114c62988ae48c53090c37a427384e62b6a13ac27515b509c61388ada84ef09dc56d437186e22b721b6c36d15b9189e4678adc84d709ac559462591a62b721c1c38315bd0de61bc8ade8c47299c573462194d62b9a30dc0091571185e5318ae68a1329b4573450394d22b9a180ca6515cd0b7e120865a8547140c2848af081830c040608ca11932050464b40c18c2e0b7c06082a318ea317416e85bf0b8e0b6415c85d705ae2fbc5848bf08c2f0b7c6378c730546030662c80c118b5185640f8b951045182e1a68355046d033606880cd046d182616680510255181e68d87891a39181625582368c0702fc09f80fc8c0325e44c08af28bff017411d45fd95ca2d7c29845d78bae300a218c4311e6917ee2188f3285bf0b7c64645c78b8e30ba2dfc5bf187d17e60d581af058917de56e803d00be0db22facae1110e270c4a345f38eea2b622f8c8d115b917be12e8b3104c117b6443894e871f38d41c78e368bd735ac3fb8d6c8bd33a144b88e868bcf35ac3fe8d6c8bcb235402045e395ba0dac05e836c8bc30cdc22e84568bbf2b6442c86330ef917763cb8229047a001411d45db9b4e09e46d245d99af235ec6b58d6d1abe2d1c6ab457b9c6a23ec71b439f92f62bca1c5c7e515b503e607d8b2101f10dfe42c881c86e71aec40e436f863a13d2172c373160e0dba170c2ff0b2e135216dc96d12d22bca16ac2fb09fa136215dc103160e03fa154ca69122a2b82146cadb0d160e2a13dc6c31556189213cc2d510ba2b62136c175056e075a0c7c6fd0e020adc01981d683170dfc56f41358aca15ea097c23f0c1104260978b1b0269041e20d841715e1035671a839f1c6d002e13c85d904da062c1508cc704f60b8416d800b031e0a341548ca7192e32a462c82bb020e316464b80d51855041e6198c470212316464b81071875042662a8c4318a631a463d8109191d0b6e16d8c6305ca046463b42e185ca04641708c7b1922002c65445d9836233c213ccd051a06176413c8cf48bb30a84661832106520c1e0d88cee85430c1c2ec82df19220a841708c7c8bb3329416f8c8b1906328c64c8b29192d0b7e1508c7918ee0aec151c28918bd0a8614482db18c90a2616f85d90bb60a8415185d70511176e2e38c308bb316fc62045d797fe016460040079b66001c6da45d59bda00146f745d39bf6174c6fd83471bf9174e56e85d31bf60d4c6fe45d395be22dc6fe45d19d72124475b45899e221474789443188623cc42c48f2e886310c457345cd9e9e09ac7a842e39eae00247ac42e185b631a417185bf051a311216dc2e10b9a171c16d45cd8b7e310a2e3cc2b011630b20d8cce519ce06c457245c39bc20c7c6ef426f84de2b6a2e0c49f07390a7e6b5829f1ad916fe61d80a1187916f65738a7f0f5229aa2ddc317069a0ba22dcc9bf137a2bca2dbc001067e0bcc17445b59246199432d45b18e3e279c45143af95c20ebc5d4894c875f251457041bf95b2144c0df8776874b0ebc1d2823a8b572b6442f87190a2516a67428e8708f2260c570459f845207522c6cae714c62ea453542c587820b1212dc07100d6096a1becadf066608ec026837c8b0b102405a840e8af70c74275457795be12342b9c05306f115c6372823c8adf08bc11882368ad72b741b9828b09ba1354069856a8adb0d6c01d80fc8ad7029c11d4563906620dc01f80fc8abf069c0b6820503b9155613f816d04c1154e082803e8aa31b5c15e80fe80b708c403b405980b6016456c454d8a7a12a426a454789fa13fc11d45438a6e150c57845419212243c11e453f95c2221c4d6891b14fa14d229cc33306d914d64a38ae08a6709bc13a808f0a5f0a0411d4525811203ea290c97f130a08f228fc25b1622097a28ec53f15c9145e0b783dc8a271dcc56c450d89fe05bc26c450789fe05bc26d44e7862a13f427a8b3509dd134612584ff02de08840d044cd939a275c579405b80b6190456f44cb862a10a420544c9810208ea1dac931076912e645c8238895b20e425644319e5e3cc42188a8515c112562ac8494877320e41dc44b790aa1ee441144ad8e5e1a9c42c8820894f200c579449b9a4234da24ccd6b050a35b224bc9d91349125618e838489271cbc413448b929e2b82243c7190fc911fe2c7825e88f73c841278f2288f33a1420f8e8688ef08f4440894e889f2a4454a83ee889b2c6409744499cb239b20e9c1d30471111e761824d1d89111679d844484a309447a2444584a23d0a21bc43715c110e6351865a886f0f945a783e6886b1e0c3c38af288673be42808efa88633cbc2cc8f30880f23c45c188ee88072b744678ba71199094679f82511e8110063e187c104710ffe56e88f714662342100cadb07ea1f941008a9515e50fee3df87bd04710f564db83d487f3067c11c43b98e5e0ee21facadb0fde2e743f343f38ee62e443ba43ef91ea23dc57943a7874e2b721f5c89911cd0f7626c8b4f09b50f6656f88e9174e239a1eac9c113922b841e4c3b108ad07c60f88ae0877b13c45aa84f287771d043a582c687731ee441243b5925e08e21c0c5cf15c90df656f838116a60df21c0c38115bd0eb63dc8ae68757)) (q (ReplayFast.packedGroup 6 0x2e7c31247f78fea19ca3f9c00104711836306812e8fdf2b6c38b87f30d19065e31381970c8d11de57081f106be19b423b47ed86be08f444086548fd72b844438a8d0a691fa634482de8fb320e43ec44939062124a3f3c0c3018a08da3f2cadd0a8a00fc1b547e384721ea409743f589d610240c480a107e91f7e18f896308111f6e41887d98e5e20a23ebc1d9165a077a3eacae105fa10641f447d195c2165c21b853d0a0e0dd23e7c55d0ab2195a3adc3630ffe1d6a3e5c73d035a20723dbc81d1726208a3d9c6810dc61b823d8c54502e61ec40d781d68f6315140b982f30f42075a308c611025d1ea639d873904711e860d582368f0f2b6452387870d251cce39a873304711e76309812e8f37129425182368f0700cc292477d81861dd202dc3c50186016a1b8c36d169a0dc23bdcae10cce2a3457088870e8d197643e865c8b33169c2d986168aeb15d42cc403d841200f434b47798b1616662cc83008c0b12a43024525856e14923bbc31b0ca11dd615b807d01f51dce56e80370ed10afe15882bf10451dbe0ea8b3903ad1db6102820904751dae04483e08ed32b7417f854b06d5016e04e807d00b51d9e15b816703ad1d9601a81bb005d1d8e35982de88e311c44e18ae08ec30d5c1ac82368ebf0224570475d93e227cc11c475b87de1fe41b1475993e2226432e446d8eb226cc2368ae08eb326e456e4751936626b456e8545007e0db2181c30311122b723a7ce931d2a11e473c8e5b1cc90bde17a82f70e8f2b844d685348e8b1cbc41888248e871cec35f881c8e831d5c3a188248e7f0a7412b459d89f6167427a472b82062c4c07e47298a760cec29847278b5a06142754725810a03fa391ce611cf51c867308e748e3f38ec728471d9c1e389216ece0f1c550a5e16e82968e3735c46c247159ae2362a388c5c31ab51c3e6a28d5a8e1b35146b04323864634da0d8c1b11a251c2e67c8d128e1306c468645d399f234322e6c5c70ba635ca2e3c5c30b9a35722e1c5c30b8e351a2e1c3230b8634e2191c3090646348a184c1b10612343a0d8c2e7036233ea2b6c01b003202fc2b64707892227822eec78f04421772382c73b10b21adc40e470393ce279233cc9e70cf118ae528862a8d1f294452245bf953e27e22c4caad131111ee556868e86432aac424428985120c8216bc289190e0b5c2df8c9e85cf0a241738589191110c623d84308ba3174421847019dea3c1237fcef71e051bee77a8f028def3b6477446f59db23b9a379cea706591bc67418e988ddf3a0474c46ed9d063a5a372ce811d2d1b7e72c8e6e8dab38c472346c79c66391a361ce331c911ae61938e1a800f364400346a39b26001a350cd691af919866b38d7c8bf735a46bf45db9a7e3542005c00b1a5d0ca60058d2c8643321c173428986420a24630432198ba31d2171cf4705c50c1e7a38f4a8183030468b42d981823452005c0c100163462150c2d919f903062ed830706520c8406082a11989176e16c8d008baf0b6467f42e39e920b8a128cf3d04a110c679684308bab3cac2fd447b9e1e11ea2e8cf0d08f50cbe784832e865b3ad4196432b9d660caa223ceb1088e174475e4447888e3b22193cddd064d0c966ed83248623376418842979baa0a5a003cda3000d0c2e6d0830a85d7367c17542dd9b360b722e9cd590b9b350c2e3cd350b87347c191cd0b061306c467b42e7993a0b5a0d8c5bf03620c8c1848cbd19360b9a0d8c1b119d116fe642858998ba31c215ccbf105710cc65f782b885c70cc417185cd1ea90b8e1718f5c86630cc42c485cd1ea516261718f5a88f711ec78f85891e2d11ee23d8f26865f0cbc78e85891e290cbe23d8f24865b0cb42e88ec0865b111c766432b8656174475f432b888e3b2a193c3270656170c6f5432b8baa37e2193c5d31c0d0c9619283270b8637a2193c5d51bed0c962e98e0486230c4419285c31bcd0c962ea8df48623174c7014297852e0c442e18de4862317546f942978ba63802003c297000e176c6d84007800e36fa185c32f0616176c6d7430b800e36f2175c32d05d6176c6d642eb800e36ea16ec32b05ba176c6d542dd800e36e216cc2d9064e0304660831085b306c467642d785ae0c9418582eb197d0b5e0d88cea85730b742df85c705b20ae416b85d68b633c642ae8f1a8a6727cc37f87b10c510b4e75684611d5507ae56f8add06c608f446a81eb06790b3e0c4831f059e16c416942a98b0e166c2cb82a8830314cc56d4161848606d40c08160873f3a1474385a9073d196e12086610cb519a612086690cb51a7e42c83728b7700042dd4077848202e404c80768b6b09042da405b8482016a28bc4ff0a2d0ba600082f309460ba2126c24d12f227ba21cc24108711a765738a7f13e2299234dc40f16aa1042206c4131636103234cc0bd01a6136234bc1d91656076a34ac861001229244ef8ab88b072b9c5b38582889b11340994407880e2b7a05bc245016d1a4e3bb8ad88d231df456c468d8fda2b6a33fc7e915b519ce3f58ada8ce31de456c46638ef62b621f0c3e115c1197600088748cb3093c52a465791ce2b7a32ac94d15c1194e4a48ae08ca30004174464f81422b54346464d92962b82325c0030c9d192612689ee8c8f235c56e464591aa2b72321c8f115bd19064748ade8c6b23ac56f4633848605821efc3df15c1) (q (ReplayFast.packedGroup 6 0x1ffc0a781530a8d22ae56d8d550bd620f66af8d749013156c2788b55132d098e2cb808904c51e76637879c900f1ae46c686d50616112419286e51c2e0b4c71686f51c861bec72b85b11cd2094473e88ab1d26111475185d506560cbc48988088f073bc449a4209807208240f0473186b620f2297c27f0a5d169622e80c50f05160e57385a50466160a2f3cd6b1ada179c4038af28bb308e420086bd103917062cb82fd0b810a8e09e813f05460d6a0f7cd7b0bb235546af41958be207bc0ca823c8c1f12bc3bb412f8c7a1cc4307812e85af0b5c426823c9393059c0f049c7885a0eaa4e2cadd0a7614e2113c223044e2bc2316c09b0c5917de2f185f7047526ee4898ee293730c7420649b3835625ca4d7c835146a09aa29fc0890a7d26ae07b80f104b126a65a583e48cd719ac11e49a78ab613aa4cbc55b09e5263e35f86bd04712636044808b0e8d04ae0958b210259260e35f89828993077448284c8930705540a489829317027c2074989809a11324b9c54512e5260e4188733103d25d60018429047525ce01f81d68a732b7419d85388cbb01340994183830613aa172c0c7019e0b9213bc9f10cb909ce56d8277163209ca4b6c2b704b1197645c865c92d71cdc298439b87362bc24b4c7af106218524abc2bd04b1255613c885315b6027c137494f90a61d0a4a6c8530e8920de41b803901f9252e418883703b125260bc81ab0c65251e4a280270fd3161411d43f9832607941fc46479c3e2b7c71f8e410af6382c38e45b38b4a16cc31041978c8e065c0f9823c8d6b1ad43f4494582720254098494381f601a407e49419a3634741108229047524fe24686e3813e10222b8c6e30ae1028e0eb80a303b124f612c80a504b924ee0c484ee927304f409f8af082cb05940bc863281bf037c11d47db90b21f6a49bc06d00d2095a3cec14105cd1cd635b87350c761e721efcae107be2d8c1f049359dfe0cbc2ea492d849608f2446cb5f079120a63ae865c902f2b7c52388f710511c26570888d0ca51bce358861486471a9c41342b9902e341c15c8c6f0e122b6424d88a506450a8640b8d0915b233d410682a11a223492169c2d30de5111e16984468baf205c2eb4297902a0a5a188c8150621173640b82b90b9a362a192c81506491ae640a86b885b3205c16c4925902e0a820d8c2b9102e06c2060c81701811c4640b82b90e21171e40b82b90b8d247e15c88170e11206615c88170b9a36122edc81705720c8a184c81705720c22173c81705720b9a08cc817057204622e1c8170572170c6b045d18016176a2d8c5b10ba110c62d88430865f16c419746f790321bda37ac8190de90cae169832a865b0b4c754832c9233206476a491390323b5a487c6ab0d5a08e2182c0bf08b203fa181c303060a2b82486c13b0072040a0c2c1850c65242e11b82c506361022484c23b0a8e0bf426b490583ae010c0ee490395c208e4478887b0a69240659f853091fb12646bc410182022c1407f48fb8ca62e7c32648f19242248c11c48ef817e04c2476cd6b053a35b2215c42308562bc2475c7b915b510de570845d086d1b9e64c86e7192d0a265708e5d08f20a22474c7b9096e21545c9881c91cf2b6442c869091af27444d248d58112022c29a48d381fa2c4408048d195ca15140d38530919f020c1408260919705cc46548cd807e11ac29248618b2e2182465c03f0a960782464c821104a1adc20048af871e38a47048e12879311741e448ad84a2175422288aa865322c445a82388017205c194800b1a0e0832005c2d9001520665728ecf09663b4240bccb902ea32ea2d8c5b115c9205640a8ae110310b4e169881715b922ae7a682e28fdb1fb457048a98d6a1a1c16f48a780c6018407f48a58c0e33d2451c31d11431564275489f806614f444ec17303ad226e43887d50475225e0df8362912b0c5420c840c828332640a08c969127066c0c8823890832b744d6884081cf039c06e83e09123014c3fbc033005d1a0656d86810fed223e57083030cde14d2446cb850915011e0188047005d10e6343843883df17c40f7862691170c6432845f3806e00ba1f9c3f315b107060e085f28dd7151c1de46e98dd61ba4579478195b21e0438b869090172b741b1880b0479222627584f3062a2216055823a91072b643c08717058d21fe56e8363047a220c323487983120b1a409c8130c8d0e561ca823a90ef1e0411e486181122182263c17d09fe0ef216bcd6b100235b2144ce651cf23a3a08cc28902320b5a198c4c709e50ae61988041057121d67098e2890e703fc01680fa90e32b84042841d086d083668d820d1a3921be742842f1d0d21b601c87d690d716b418e840916d61052434c4ef16a613ca433c0830a8d219668d87971a39218e6a08d4890c305cc12c485d890a04cc2c2835a836706cc3fd83ef049a2bca426cd6b100a35b2290ce850a423a1a424c17309b5211633981c1071506a624581a90a69210e18d84ea8ad315a456c48418606065a41ec093016d20a656f8635174a0cf240dcd1b0f1e347240ccdcf060a374240bceab08e23ab240acdcf060637423ffc4fb0ffd204e5bf8644811b023433780fa902318a411c480f847a0d7c44b8966833339f4749419583320654348480d9d263a8a405c8830c4920267718ef11dfd1ffe27c8af08ffb35246af47f98be2) (ReplayFast.packedGroup 6 0x29f40448ae0934f16b44d34aeb852a2bc238ac71505d52ba65738a7f13f92b8e2a581d695af0ccc1b84ad5910e2aca1b4cadd0a960da2569c543014523ae573891b141109660b982588b47168c2d688eb15cd2b4670f89cb1c412b3e79b85af1e7107be6b281ee8a830d8c2a08adf0ab20d3c18e848107050a7614e8299047523f669882351a651eee56d8d571ac623f211ac7bb046a2b6a566c4dd16621362565c52f0bdd2b262388adc958f015c11d48c990b22322562c9bb1de122fe45e88bf04711e860d787a0958726c44a849c58e360a5a357cadd047600ec4e2412f8d5e22fc0974ac188222c7c20948cf82e60adc4674abf96be115a55ec489157702fc22b43099572320c0a083089563172c572479d8d622ac20b0c16b02c10b9e55c82e70f392ae662c80c918b52ade6a58d5f14b52ad63c88e2c909314f442447ad82e628823d5c237013a1022373c7ab0f5a08e2173c2e702321b9c6414ab395c226b42454ab190722082556c08b0112194a551c5ad013e102c18f8315063a0d6c556833c92ff0254551492d885225fc4964aaf807200a40ea4aad80b204ca555c041007e1912554c63d155129c609d8a708dc716b43714aa98d5e184249fc31d0b5a24fa553c8330c290e9671a83a51c6d2a961758d751b112a8e217869a8c97192c11e43b3876608da54fc40916c6102a284c5090c2d2a66469810308da2352546c375112a103c04a823a951705a426a43e987c201ac1f4481595c219bc54242eb902a0baa14bc815052d0c2e40a830a8d4720543514007902a001a269c59702e6134c5b784d4950f0c742034a8595c22a0c29a4a818896114420445099732142253dcae104760dd417c83e68d531aa44db89a4925b24b411d4a77876629d6186865094e300e43954a6f8e3214ca535c7390d3d201e40a8d4f0bf6358c00380eb100d29a6572849f14cf14f429844f7830e13da033c41300ce1022532c5a30b5e18821bdcae712360dea431c17109fe136a288c5e91ce103ae6bc81ef0bd6218a070c0eb01c2136a12cc59704b1143e2878511047512ce2598ae494c718e4514467195b218dc338479f9a361e7c68e4a5f95b218fc42c81be920f38d44838e3694b712646ba43958f46253206ace351c6e03541ca4a558d22198c02c855d06f11fb60bb817b0fd9294e416883b15e51e1631b87850d25294623689ad0fc907c60f88ae09497001411e47db8f5e1f6a513c0830209228645085590cd7024427a41f18cd607c2396c7b911211b8604186e08dfb052c0ab872d0dfa1c6451349a7830e269a522c28304fa2bc2520c2bd104928f656d827f02fe09ca0c5cadf07062c340c54851905621444124a3b9c6a150471b4a3782722462517c09f090a102240acd97057a3652060c815018228b468840c1818234a2516cd1b1a3a34245a18d06945739341e38e4a94531ab43084a278eba2042512c59b14fa0f92511c22f09620612510c089056e096450fcb4504ad287602082b703bd2246429873d103902d605980b507cd0c3e18786508c1b22ec3064565835e2242105c46b007e03e2103c6b30d6e08e2036c20b040e2bc2034c66505bd0186034806d00c202da276c485004d04d609a8565063a2dbc2764a1b99ea1c2c6928d27041a341c2e94a198c9a1fe4230c46115b9285e2238a159d1e3a442f48e710e41284604482589257246c49549eb9ad60a646b6494995c20f9c58b83e8925729f437b46a190aa20722fdc6a10bf635ac6b68d631aae2d1c6aa4913935a246c4d24803801e005416283170902102237bcae706022e7428446f58192207a0d9c8030365010e26c81dd03ae010c2a342d385a61bda196c32d0ded0c4619686f485d70bac18842d985b234a240ac0c11a551bde48986f6864f244c7724325864a20541938e1c8f2b0c9470c4791864a385a195cea5065515a623c8ae10a421e543c8839e8acf159c56f8a4b0ad120a60ac88288ed72b842cb876a906f20cc41b48cb95ce1ebc34e416382c62522191c8590645046e15b88ca8047046c011810f0e55224605d88909253120419c84568fbf16bc3ef475992561d62480c7ad0cce1d8a394c72915c91d961a487648bcb179456e434d869a27aa0d2c05103490b961728adc8d6b24a435a48fb91fe0e94483892c84ef24bc13b47f991f62b823d3c90115c9197e3d3865f0cfa0b7a2dbc7f915b9128e25183c1063616da33dc7ad0cf6197c3b1437186e22b72165c08b05951c2e2eb870a941b0ecc20a4093812604c2504ca830a05280e54b850293ff12bc258823693fb1ebc18049f98c3219124f7ca7d15cd188e3ae86228fb31ac442987b90fb127b64438adc93d712bc44549e99d460caa4f3c63f0a25279648a8ae68ce31e14338405380a604ca4f1c131161604ca4f0c2d30de9069605d81a50fed275e019810284bb0c242ed849b041a341a030c06100ca097248cc083057521de747844792323a7c223406d80d601c412e406980d201b412e47318f0a21da370c01f003a005c2978730828f32640a38c968ae315c4370480d9cfa203419549d395be15ec56e49cb9c6a2d8471b49358e5e214c41248b795ca151445b44b9917612e245bc53111a21cf456c40cf819e096c11d484f909e20bc411467f936226921a9c81d171220921a3c673171e19fa0a9c353068e2b7c45b8adc829f)))) (q (q (ReplayFast.packedGroup 6 0x27c42ec469b9382205220fc41f0d350b8e41a882484a309441714b0d812a04ca436cb09166a21b2514c63d145114de29b8a4502e60982336c66d1619065e0d4819709152e160e0868c884b10a421244978d76125a195ce8f06552e063ca8e2c96ff0af448648118f5220425adc6cf0de523f60d588fc817302e45ad4b7d814608ea57ccadd06862be25bdc0c9146d2de63d788330de51e3633285348f171e2c3c68af28d4b1c3c4e288ed0d490c8e08c82e7190631bc419832296ef04642e946839c5a17767218ab88ae3346c68e881b1282320c2ee80050c7e277434186a710b215c25b2c03f08be03ea212c42f084a2d925bac5cb15c9285e3918a1696df1af44c787a914dd2d6e04d81328de32bf43784b3f9a8235243868b5a95ff050467a8c6f04ba350438789251a220b9c2e98ab71a961c345ad8b1d056e384c70a8e09146e1a92304ce7f1d25160e0668608844b346c1128d1c894312842c3858295f71af45b74aeb9a82171c4e28af7103119564d68ab3170e195237ecd6b1ada0a7c57546a599ea271440c884d0c972cfc68d43fb9a361e3c68e41fb82b205241fd41f992ee07e44bc81fb0c95184645a86a50c211a8e0ad87bd0df90c963518324800f001c19246b98d461ae2183c0070d71094612883068dbf2bec36f4afd95f639aa55ccafb1cd10b6616c8afe8183030457f430b9b1e0c2a55bcd2715f9201e005880694ab0b1c52a4553857a154a554cab915c128ae5158ae094ef22ec5544a638e76298a3edc6bb0fb527d620e85ad0762120404b831d082924ae4958ae68b83007c00d85c0905305544144575896615d2423c2bd108d278e25989f481b3036457048ab85da29da39ac8b50e69058e25881628b9b1734455428993c60a2238dcab711550a5e38d8296905720ac1f74b738a32146c1ad4b6f935a235a5b0c93911dd262609d898880ef01f403b481990320a5a3f6c8530f4620722e6cb61156d0bae2e682ea88ef11dc3f64b6d89361c3238dc71109321c6a582c04103ad076e0ee8b0503b50a861508afc96d712044354a1b94362bf2580ce4116012da635388551691158e01f856301fa0ac44124b6790a60d4a5b0cb611ae9222e2d6831d0902222c1a587aa965b0ec422d84568f070c542064445862a08ea193c447088a0c9c3c144dd89ba2cb426b4b65844e08ea152c2a5103923ce3d186a1840e1a82343c6871201193e44088f30c8901a6034823888f711ec3274b6395062b9a5b0c5eb1aad241e48382969577121455d498b890a262a52dca5b15b52cf61938ef0920f2ca438d48ff9c6a38dc48388fe939733d456c8d09041a2cf2323cb011396191a5aece290cf92d6e45584991ae92d662c7893896ab0324156881c966712145994b539d0a3a1c5a8c425085a2bc2571c03f15c505460a8814e969f13fc151886689cb05cc26c890509ca143427180de96973634185450f9df2143c77d4b498f4620cc411492d885e24b25a3cd2515f91eae16287aa89cb13942708acc96870254217840a91170c74162888b0f552cfe2ee8d1c8cfb38fc580465b8cfa196a59ec5d309352ce6020803f0c4d2cd67428e87161210b421282269667026c2044b31968a09c2597c49b1a952cae42c89e69653126c3874b279d0a3a1c437892c964b25ec324436786ce38224c2ce151c5124b64c2892c96471c3c4e24b21888e384c7478e291cf22c7e71f8b011cc9099e133826908112ae653e8ab885af190c00282d695eb346c68e8941048a1e3a455cd4b1aaa22ac6af8af4963b362417548ad8936352c6af40df8826019c06f46f19cfa1bc43a789e113d21bec4dd8ef11dfe0cbc4564b1b862e194230cc6190be12c6656d809f15b62914161827091072b64429888290cf234c01c8867020128ae4438a7d0351255613c885312aa2b6c5a2809f04e11e163c28ad893c7399c73c8a1514563a3a3b2c09513c504ae02880bb0ec904562268115025518be04f812a822b045449c402f806a00ba306c62f0c192c5e2cd88d4962b081c589468984721a244804b1390b20dfc5cb882096230e3c7044477970e11da587c71d0e3d2c364b787f896172b7422f836a93fb2b9c54189fc88731ee449a43fb87f610e2581c7bd0c531c6431447eb9a0e1fac56c41818b0a06023f5c91f1605036633787ea81af036406b4b0990de08ec583ce8508523a1a581c49b114a097206bc0d703ad133626689a492eb3a14743886f12ea1482567c66508712ae644385348f2f10bc11d478f8f1e1e5c11e48fd82ce288a321cd6b053a35b231dc17f0341070e0b988fc8383070c0e046338f1e0772018c0310c650cf656f833d1702190a308c63b0c2123fe47f823c945711e472d45d58baa111247ec59b14fa1352403ca2b159e201a12ec8fd1572097215ccab911fa0ae238fca2b0e3d173655c88fd0b991b7e51586de889328ac22441b1957206c2388cab911fa1c422e3cab911fa171a48fcab9123d206655c88fd1031176e55c88fd0bb5046655c8118893723f424d45c391fa2ae42e145d191fa1742005c8fd001634fc6a94251959e0942222cacf08892c065158e5495ff23f469e4afd91fa34ea57dca2b1cad1fae4e087ea8c670114017414382d218ca049c2c30286024a57ccadd08be1f92456cacf086222b257bc4991aa92bd66bb8d410e1d2bbe012838495db) (q (ReplayFast.packedGroup 6 0x16c47e87609447016c511876093f323e44fc491d80b624723b2c1390ec920666ab881881d30c0c24540e581ca03a40eb4b899906050448f4b75893e2cfe2a3884894971acc3db491d8c0a292a3fdc7fb0eb5068670481a08ef72b8448e877a95ef0af40b981d695d71ee430b47d78fae028c5634271810202a4138489f856e227a38ac91b090a2afa105c089056e082a24dcc6f1906050457542eb85ce175c6888b470ba6126c59f8d410b8e0bac57b871487970d3c1e54b7195ba28e429340558a8e0c4c27a404f8902013c02a82c501bd135e0b884ff09ad08ce5738a7d046525b625c86a8900f1cd411c4689900e01821e5c49f079515860b9896c87230e4437e43cb8ac21a221c8c391052908ce3ae830082170f2c48d823281e7146c08580f30a320d6c528823a8e3720e438d473f81061cfa58dc45f0fce24a2582c8a7123201bc205429187820a4257fc2b716c90e6e22486e4853f159411b42959ad635b414f8643052a0e5c1cd426b907609aa4abc2bd12ad29e6189823a94cf1a9c637437b95ce1ebc1bd40618a5e018411d4161845e0582528c083016d292e11b856f02c118764e0861d080520565738a7d1029280e57387b91405265e0c3899684d726fc1354a098d76275425c891293db2b9c3d78a0892af287c4ab4951834e29a2135ca7904d5029e0538256859b20e4353882083ef0b340fb4689834e299a25fc4bf09e90d461a886889027204c56e48db841a2d1a197cf07065d22760be89968753020c081406181060182119c2330b4e0ea2436c2bd107203ea373c8310dce207a41ecd49107a2c72403c27f100d02f605980bd0315201e0b8851e8e9f1ebc418871f903e2e2c41246f5855a1bd238dc6b1103d1c466ba830a853b2004525829c8de304641738c8316d231ba341c7910d051a9602c83d88ce700fc22f80fc8cd339e470a8b888cb71a2c339447588b211d455f455d8aba2b9204dc09b0ab62b92184cc6f061118ce72186de8acf27142f58aea8a532bac38885288aa315ec70545298bd62712293c9ed0c4d137e15b89728733281c313434b93422072148c34b1635068656f8e1f0af62c3a04dc09b0b962b920c7c84d11da192a086c291043a068205cc853057a209204dc09b021a2b9c4918ad912421ea448d8adb0f720f1c5728ad910a62d5422f8485157d026e04d8adf0ab22b9204dc09b0ab22b9204dcad915ce043449189210f522b7426f8e1f0af6382448a8e7112363a6c56d87b9078e3ca4429856719ea24946838d111aaa03040058ae51e0e14ac2e78b5f0a4636041a9881d104a2d543bb8c6f05ce174c55b8d4f1ac617ec075830716961b543c88e2d1c861b7c2728c830282176c38d8eeb163a384c714867d0a522b9c1e3891b090a2afc56e892315b22b6c05c88b506521d7412187190c52063c11b8399013609b402c852681732b7457383c71246246c56c8adb157e270c2a880590c7e18f43fb88f10eba090c314823704da038c05c455195ba221c573856715b22b6c1cc86930e32074447881910806191451a844f0b1a281a294cedd08661bc2293c0e30265139656c863f0b561a8226fcb7115c9107e22c87fe8513117c49441f1851207c2193cadf1c420e3c5ae410d821a2b6c5728b7516e2148c5738a970f72070c28142b9890a2232144c8810e11059629a89510762107a086cadb15ca2dd457387b91e0e148c2958527021a3ca47388cf5124a341c6888d550182059476e81c30b9e2be42e28d810a063bac2d785590a9e14342198adf1c3e15ec1448e9b159a134c15b817309c6396c436804312e638244038b47044a1ffc2158475012a102a144cae50a46059429385c5021a110c22a82890d622d3c566428988a2112c56d8ae516ea148c0b28ae70f722b64429852b0a4e0afc27241c1856e22720b2cadb15ca2dd457387b91e0e148c29585270a520434794855d1ce233d44928d071a222b646aa80c1001629f477585590a9e2b7c70f85cf15f217146c0857b0dee140c4f989f103823a6c15b86331386270463782e70ba62adc6a78d630bf603ac5a583250daa059406482071906050424282b907921c6c72d8b1d08921e547168e43157239f43778289056e05cc5a784df0b1e095446d42899a822bfc3528e290cfa1d3c219817313d225cc1968e090df61c742d8871f04a20a24193416595b6173c4f885c50f722b644298615103a1ea405f8adb0f722be42d7888714fa2be44e1848508ae121457c89c113860adc0b9889f169e241416284df0b1e24e42a88083048e2ab433481650142196a319cae516ea2b9c295852315b629f42ac8adf15f21bdc4f889f3110e235452880c9121e18ca528cadb15b22b945ba8ae70a521ee42ac8adf0b9e2be453e86f70aba14ac29181c1110e23544f88853103a29443d486650bb22aa2528c0bf0c65236e49c80fe8cb7132c11d4633856e2d9415b8a0702e62c1420145d9876211742dac485017e2afa0e0cae70f7229f437b89f113e62be444385cf15b2214c225844308a2115452885d91166263c30787a9057e244c120865b131a16d45b280fb0066179459c82370a82236c4fd8a0502ce1c5c0e086330c6116d64438a7d0b6a19940508aa9083e25425c4ce29163d2e1e29e81730b2e137a41acb09166a00e40ea48158eba1bda2eccae70f72214c495894f13e6) (ReplayFast.packedGroup 6 0x342456c8cf505d529d63dc862087c3166c57683e0814b029405481dc908b2b6c42a868b10890bae10682ea94cb02040f049e782e62b8a1f1cae106ea0f8a4e5c9e715b11da656e846b007e1da2285cae107621f52282c2ef14e906160b5818485470a8c282850b12711cce2cd88488dcf08e41948a2887cb2b8404283e488ab2e842f843a3925e24c439986e685e305fc27942318de2272a028c49f0bf900de028822f046208dc01b84af15b1014601b8050851715141028696820f14ec1d14037888608d434f872f15ba151435d8615057a1cf4083803703ae05ca083c22f0462115422885c90b8a2b7411a869f0e5e151435d8615057a1cf41a0823700022ef408385ad0c1e02bc51786b50116199457f410795ba2b84178828b12920dd457082f1129205b40ee821f043a041a4a3c2f3177107de2d6890a80a32b640dd805103ed207e2a784f909e1131e28b84c7003e10921f5c8bd07d517ce00f802115be0cec19983130ab2062a1a4c1af069217ca0d1c68d03460e2a025c04b15c9187630e8adc8deb0c0c57c404b9242248c53f85cf0f5e20c439986f5103e1c542328b9915ba012c4f9875d07f22b1a025c92312421ccc38f8915090a209413c8945078e29940258ad9126a2b6c04f894702fe2552563c61316e125be0558ac68d0b1a144b7896697fb08d438f4bfb928617fc1b84b7396e624e21f5c3eb15bd2cb62428b2c8d53276445986a885fb0bf427e8acc97e32fc45734bf98eba2ba25fbcae7124208ca5facae7122a08ca5f9c35900612fc63ae8a7f1009137622e8424898f145c26e404b893e156c26384e7113a0d6c0258108834b0d640d24bef8be215365d08644828708dc302814285eb0bd42a64bed95ce246c119452795ba26b42934a87863e2a1a375c49f0dd52ece56f89dd080d2eae3298709011603ea5bdc113169b02fc4694b3195c20ec4043426f966209ba57dc23515f52d0623c8e8e95f7160430b484d846a1ebc42644dd8476151c26e461f8c3e0d9432240cd801e003402c80cd0be51eae2d687aa95ef27644d448618b962b9a2d3c53d0a2d10961ad84250475146653583b4883b121420e4283850614622ccc5a70b320ed457345198a320eaa426c2b710c11c9e57388f113f907ce18e8726829f053c0f944d790c62d3426b436b94320c0c1b547e38932213456d42a98b0e0aa45734639847218e43f142d985b2346c060892519ea2d0468e4a9d8b5e2a72521c51d14851b0606486c08593010416441f195c227040f845db922e2bea2e1c5db0b85021e0438ae08ff7249c1e3891b176a2b8210cc2190ff523464688ae483ef07dc56c4ad590722bda4fcc9f915b91c561e3871492a3156c4a84a298e7628a2536c6b116f519b63368ae08d371a6c5704a4d95aa2b8251fc55d14992016573862117560c021a3c34715b515965368ae6895702145d9447d926211f2135ca3f04d505862558160853b201414e4077846201da1aac3550ac912862508ae68cd719ac46d477395ba116c3b94beb8036005c4a04be9804200744a04be78b5a102a5f2c03f0ecd2f8e27183dc97c3010407d4bdf8b5a139a20ccae108322524059841097bb0dd45604bdb863e22643714bd9820e2d4432ac65515c11dae26d876b03b9261e496898680f304e403c8100970f0c540bf835a86f30e0c015837889db027c27642e182e6152c17047a78a761e9a575c30311a920465758ae68e270c0c20146f98e261be44084b378b2e0bd45dc44f189ea2cdc2784a1f869e2f5226ec2fd09b909660b98597143e0962442c49f0476151c17e8b868ed72414442442d95c20bfc3b54151807e10b20a7c34f15bd05360a78151029a151a5ebc49f0ffe0f72313c4650c4d2e5e4108b971039107606486b108ad021e04383e5883a0f925eac45d15792f4e11a87b90f5e155456d4bd1807e2b72174c31b05d1260e06486b111991b9e3d789830dcd19063ae8ae6858329f45c841f395be120416041ed83da07cc320458b8b36162c3104bcf8d4e2a9a335cb470c0e286a275c66b09d522a62a78557127111f63df88a884e704fc23e813080c32b6c139801d00c12f3656f855906320de202ac05504752f2e18e88a084e72b6c297823b0a3e01ec139439d84760bec1ce4bc98f5e1d125e3c03b027603f22e1c5c31639227611d854711390fae4e883ea978b3a442234bc386060f7a508cbc30d3d1cae15b8a10885b028c1ad872a884b0214080429f885a10920ecc60b053d03de07a80f703b12f0e39e8530978314f45454b0d82722c322b5c07f02010fa61f4856a9297252c5dfc1a70f962b625dec7a90d3d2eee15b803901f123462ad88d0977305cc2a649a99166244a085c91b02162b9a031c06f00c6103a3d2c7a50c510f8e57089a907c5236e2eb8ad91a12344446d4bb79a921eec6b280ea976b007400b809506ea103a109c78904262b625d9c41d012a04e405b4bb180b218fc1604baf86fe1cf453449c38a7a05cc3b681a703b511864e18460975316b420a4ba78a8e18ee11d852f0c752e961ad81008b9b120418e80668b870b9c2eb8d11168e352c2e185cd05d512be18d84af134d2e8e2d6805b11fa242a5cfcae50ab62d7c4a84b9b86361b8a5b3c7a916cd2e661e380bf08be1c525cac58f10912e4e2e5858c97232b9c48d8300971b022c03f87f89717))) (q (ReplayFast.packedGroup 6 0x1cf44f348d18b9e2b92419c5fb106522f600387cb169522ee25988d0906724fc00340eb81d62d2a3e5cd4f0f751ece3d98cf5124a030441987cb060e36042e78ae490671e641838d810b9e2b923e5c7b30f9633d449280c10f2e286c08c8c8305ce31bc00585fb1a9a2da46a047cb8b9e2b923d9c7b301820b642eb8d0902320b9c6418c6f0f9620e439788590d4e20823e5c5cf15c91ece00588330f661f2a419cd4d0bf60c1c4198d8090bf17dc0b981e09067173c57248198232175a216cae1066e10b2400cd4f1a9607ba3e5cd411b020c1c3cb87990de235043d1894d11b51efe56d8d5709322ee23d9c5cf15c904d60c381348f3f2b6c6aa85eb1771021609c808502091e666ab8adb0016126433047978016353c2fd40eb9a9e358c0754785990605040d847739aaa2b6c00586610bf617ac6a08d4c8627127c189476b94263b721b3c3671c151d9e59a821d043e2d4a38ec8fd03ed171e2e58ae485630af4158871e86ff1ce41bf45678b8e159a0d0c1a115b91b3e2e783528d1b0aec56480fe8bcb032c26d45678ace20622bfc57f08ad02660b6823b06b602622a6c3630a9a179214cc2990d191b2e354876a8d6b1c8c50a41438f42050a354c0cb09a91a6611d835b008a1132338c303110e2be232dc6bb15ed1946240888c85f30be42a28b7c8c9b14f40d385fc84c705c429782628c8f39745708723168115ae3f3856a861f127c1ab82ef061d12fe25f86508c73083456c4327864e191c33e462d8b962b9a308c4af180101462ad80508c031cf42fe45bb8cfa2c04568871c8a6f2fac3cf82d6885b2b84235842c851b2b6c42f8719051911f603e8afe88b71efc5674429938227e2208c17f09fe13ba1f4c9ff11450c5e3c28b8f0ce10ab606482ad103904c62428130850b121405f876483f720041428ada83cf3a144bd8e86834b152c57082ff1516116c3b9833707d1054e573891513d903de7108adf0d861b54588879081e308ac2154037806e20e467a4037806e218457240bd8276026601c8104806f02641e38037017e1b2c242883905422164572888d08ea16d4570892112461ea460386cf15c21b4c365845f15ba248c48a892108c603c407a8839106612141e380bf0dae0af411a87c10f7210045e9862d0dce18e456d823f15be054c2e480bd060614f43028ad505221e8205ec09f15be03c41d780f715be1e84295852d062e16ec1bc8ac1017a1e5a07bc53701ea03dc3b3829f046e0c5c2084099806e249404c8ae510720a840d28d071a222d1c419883f1a3634743cc81d1017e1b4c36586d70d9e0af4242888d15c2079c02d87a10b8a227c302856f119e192c29e81fb095a002430041fb8f4220cc68e8d1b04561b5c36782bd02e6279c56a889f0c0a039456e80f501de15bc5a484ad1552098434c842908f9079e24280bf111a2b6c3dc861115b61ee40fd85cf0e5a2d9c4f38add1162079a308cadf069e173c2ac8bae893b2a5c32d447d893a29120f3cae10a7a18fc56d88591a3634743cc864f07f61ecc4ef849f0c0212b20d2c6cb08fa06940d382bd0a7a05cc56a81dd01ea079c2da83c5028511f65af85cf046a156c5d7409995ca026411a8839054200dc365853d10b211f2256cae1075e193418181c288fb0f042da80f50f96070204cc8390542026456e80370d962b9423e853d15be216400083c10b6a03d40e0873d0f961844200447d95ca0d5c0078013006e181429e86d70d9e02fc00a800f09121784570817308fa14d4181829088fb166c54181c3135602c455e4099806e02fc22f833f090a0f0422b40378da61b2c23e88bd006e173c5724037895a2de4572899f006e154c57286cf0d522b7c24483550d6a1aa456f83550912056c0ac88bb12da02644ea8ba29177000447e82368d6b2cac20087630d6a02845d1403795ba2be417980368aa722ec5314037817e0af456e85e3006e117c2a9807d0f42279a2a9c2bd0aa615541ad47638f861d8a4cfc931125e267c2e78b711779289e09c8a26917b20e4150447d95ca2b6c3658c0d0d9e2b6c23e86cb0dae1ee445e4c0d8542173c47448bd90be301c2e78b67125e303445e8496981b2d7c56f85591811178e56e803f0a8a117c1a185e2969315bc4a088ce965710045de4a5b95b2341c30386f8927f2edc5a547eb96562b621bbc05906ee0f623adc54f0aae2bc2387c49f0a19187e181861e8af31fac3874565896616bc2bc856481bf037c27a4313862613f427846c7924e0f1c49f46c38d861b1c5688e2c8ba70b9c2e9465796ca2b72327c64f15b916ae0f18656894f1ce42d5421991ee23d410c84a70eb517962f28adc90ff1ac45a4461995ca151429845e586c6186443f445588aa1792488ca5b163919fe488867e882702cc06384128df334445a341578296055c0ad87c10df12eae570848b08c22eaa5fdc0fd0bc62fea29fc08b0a7d302e2ae855b15b21cbc3494c098e7a29a2603c5cf1039107e231841e932f265c27884ef03122ffa602c63f13be29241ec4c03835e29a237ac6530ff21bd25eec2c316c11f5e07e89430fad17d65738ae115062f742fa4c0191fa08da5ffc55d0ab2272c56f4bdd8cce08ca5dccd631af12d761bc80de96471fac5914af395be387c2bd8b5c80cb0194038840e8f27346c68e87930f322bca5d0c3b117b92dc63e0863885d7) (q (ReplayFast.packedGroup 6 0x2cec57240298052015c2264025804a00b422646d1846e1e8444f46c78a8e200235acd0715b204d448f889a8b8f171c2c646af82da299234ccadb1aae1264483465590b2320a326ce091641191e2ee88af0e1518b624c883c8b3f357c2cec4991549111e6a08796872f0e5c22343138ab20c4a1d4c139075115ce2f48e711cf109d613c885304e913de1ba83b1082902ee05d869889872fe457344bf8ab61baa078cd1b1a3a0894078894089772d9c56c449395be15642b944578f3e35045db44239c261932104c1a70411107e04586d10d190f26412835316fd0ede3978882876726dc07542dd9c2a0b721d2c7af09250e5e35a8646815b0edc1d940a7815a029a1c7c55b09ed0e1643e8758837b06f439e8ad8852314f448240d1808a0344099403d834e151401e427d947623fc56e838f15bd035606a83a513a5097e1738a5b19e900ee22f803a83e72b7415b803f0a962fea09acd070e1904b62ee870b15a238a204ec4891311024e04f802680bb2b84491878c8093173c0244053809a0e12024c62d063a127c3b680530a8e15642ce881f00ba024c12f86a701920c742ac849f0eda014c2a3834f090201242e485c5029a234c159841e80bb1234026809f069e0e1402e8397025a0b0c16888ba81270c7424f876d00a6151c2d681351146062456c885901260d3c2ac8c0909022954024809d028a097c35380c907922b841bc87eb11be23840f985c90b8a016c0a680fd08c2117c409830305220f8411b409d812612041a7825f0d4e03241e4831d0ab2127c3b680530a8e012425d84c30b9217140a680fd020610fc045849f052215642fe8ae1069e07cc1f081c30f42222c04e891516d6286212fc31d0ab2127c3b680530a8e0d3c24080490b5a04d456c8c0910b2228c0c48a5510420af413e85ad026a2b6442c8559069e3024410883100b6301c11a82bd0ab216b4049834f093e0c743b681f3103e0f841628237052212fc261825f0b92171452280bf08e909f60b981458a7a167a024c04915dd024e22986bb0b5a04d456c88590ab230241b98821162608d43e187c10d8e15642d686bb063a127c3b680530a8e16741898411103e12041bc89d9117e269423680930d5e02244898ae081270af42f7827d0b9222ec1cb804d070901c624f855906761e9a029c0970b5a156418e849f0b3a07cc40f848100a60d3c24f831d0eda15640f980830b9e172c573805b012616b409a8ad910b230244fa8ae10902025c18e80010946200c14883c1097e232456e89150606130c5d4886b057a01c412b8a830f5e19542458b5508e2115a049c23707c1014e2e480930902108c0a2841500a60b12049c8bb017e024a45dc5c515e1014e068805291372cbc452853090671ce4537452588ba1492400c49f15991f7629e849f15991f2e29e8ad4854b08d413c82a48f671ee437942e785ce2d1c55b8a2d0ba50dc63d1894c807700ec1b84799938a2504594479796da2a942ed879589321dc23c8cb4704191e16594820c8f07165c510477395c20ec444d476d8ab213c2036c76d0f061db4210842700d9182e5638adc8ae70c74246857281ef2d2c07b457395be182c2b982368ee33554594438b95b6214c1c5474f8d7612da23fcaf1148a11fa39bc4851735161e3d785cb17e1042e48d8ae70b0e042a08cc119168e2adc5168b768e1b20646888ab714b633d45bb46398a622cbc67a86070c7117462e88832836320640d8470b9c8a2ae2378ce4515f91b7e72286de8d871e5436146ad8f2a38ba335c7910d8519363c88e2e861735dc18545db9aee2c7216cc2d91a99175e16c8d4e80170b6400540c1818235322bfc0c11a9d15ae060800a84bb0974386453184ba352a173c2e70e150d1617385d6823304643854013802615aa0d2c1a515b903361a280cc8a1322cc2ed447d8c9a2b9218bc31715b110a62148adc80a30144572445588aa2b7222dc55b17fd0f866018ae485830b04573422f94fa0f820c2c22f03090a0e2c78282885b2a244d7415982b22fda094c1270252047c08e8b188747142457343778aba0dda1c4c92308b50c8e6028ade82af27cc0ab425581a22fca118c4b315f506d64a88ae4822f22d451440eb9166235a058c0b104aa03ac08b82311b022b9468482d915b204ac0da80b104aa045c5728ad90e9e1cdc29d8050836b320c08c88db0f2e001c5a587cb156220c43d783430ab6127c19188250a8a1f7429889ed036a10b2191c96b0a750a865338c82846302c4572845f04aa08c41e385b48463268411842558b9e2b92118c3a3022d03ae6c08d0905b22b6c6aa87730de2001c46d80ea822f342416c82a10f2e36040038b4b0f9608c440040b195ca234408b8b7901621cbc3d780bf06860c8c2eb80c11b021d144a689690f321ab40038b4b0f96296c3b888bb0712172c3938b2d15c1045e46887af01621cbc19185d701823604637874f129a1e143cc866b117902c646887af0162286c08c82e719062f3c63740b195ca33d449280c111a236043d98e0b0f2e001c5a587cb100202fc49f8853056e151401f87af01621ebc5e740b1919a2b843828b9906861a1c05887af0e0a2b8454186bb14d626b441187c9120502c622f8b650ce611f45bd825304aa045c1a489b3157e15fc4ff8237046602c426a493f90a633d4641814104ba31bc15b87af06a6) (ReplayFast.packedGroup 6 0x78c3e749a5813e09ca1f5c3eb15bd235e18181a8870f27cc1c345fb9aaa22b22f9ce711cb62b840cc85fb11ae2c9a1a0c3410bed0df62f9837c91cb151c24f86eb170e13c2471c93b058d15a656c886f12ea14842b480190c6e0b1c60588db83121baa452c8e511c5057672d812d10ea396c57081990bf6057429046cb8a7a05cc36588489143320c09a8d0715b22e2446d88a51159015624f848d063a15644508055153d267e10f81da8bbf2b6429081e70bbd0dbe2ac836e9173156418e818a8ddf06243cd419795ba26b445c887b032d11de432847707f518264f485738c1215cc3774107820e2b9218cc0cb16e5076618c81d8931327a44c446699cb619a4570430b825a11244f086fb0b6209442c1832f06162b123c8cb1f0f2227124c4c877065a25b659e87010b6225b41284981865e160a4b6c58312cf0cbc219495193d21dc42c1494d8f5e2f3a29bcaa50a6e153248ac5eb154904be09784010de5203e4f48771958a0cba334c1990bf61e5c334400b8426002a2edc2d9001516762eb800a84270f3c2eb417182e2007400c8547042515362a6859d0ee2176a3c8c0d50f22190a342c9150d0a203a185c9e9033217ec3cb830a927f355c56d84990ad51b7e16e85ba8a6314c428886de922f1e4c4c083fa864f387c19348d18eb613aa386c87706170b742dd8e78831f1c440c7830a84bb350412e42138032007410943cf868a0f3c12f46ad826a206438644319dfe10c2197ceff065d198670a86ac8b633c1c2d846338c66198236fc6df0cc1112622486608dcb18cc37246ed8c661bb2298c6df0dd907be29881ee8c732cbc0f741f584f207d4468425d8c720972106c63904190dae3fc836a84c7008413144d182fe13423c2c7850af10bce1798adc894b00342524639836218e2488c3250aa1243e5a585d10aa11e2e3d0861889ef15740c48842888b111427b41479a82051c4768b228c631e2c31848e391c6144a034c90f00d123660bf8954900f0e1440346b5890212521b5c36b0ca50cce35a88d880a70c745a1833300a608ea25fcaf50a5106c60d8825e82fb007400c817d097d015604a8054888f39c423c8198841b111c10648ff95ce23fc30b49078ab23022481ca3d09ed23fe5d685028bdb2b8453e85ec91bf0c741bc48db8a62357a3f7c8530fdd06b60d681bd06a523666af891090ff214c43f454988f21822175ccf50a62350412e82ea83e307c4570449d893a2b6a065c54909aa136c06585150475084e01082130c750a361468ada8a1714ec36341fb83f62a92043cae10762165c043850b0475235e73c8791163d22fe45f8ae491a3016434848c98f72214c36748bf8ab229a23eecd1b13d21d9c0cc442780ae0752141c42705051ef618187dc851b1ef414647999132259a0fdc47903f62b823cbcd4110de2c1c0fd87988f2b350412f8d491a0e2b6467a85d30f2d07ee0fd89eb12e9134613f84d086171c443ca830a915f028445748bd95b222ee1cf81e7148e1a4a3cec72f0f3922be242816491370ca446c4327864e3992445c4a3046d171e0f3887686bf1d742e341f186be07c230ecadd110e28e430e4759952a1a52137c17f04dd09763cb888b0eb2229412e439994160e6216bc86505ad222e2ce87979aaa357c56d8aa5031e1e5a12fc34504bd1a76573892f0d39220e5738a9711051eee2eb87ba8f371e6c11b4883922a140a1d0ce5b0d050cd61d0833490fb02244394721890a1d92193c3270e410f4e5a9824f073d0a9e153823c85db0bb411d43d195ce2a3c0a9409d817e02721e7c20d0df1057673c815d163d06c610681b0866f0f3c1e98bc1066d0f361e883cd15151bfe21986fe8f1b3b843c645519c3e2b7c36a85510cd5208e56e8e09104521ae6888ab68dff26ec37f478d93763bca377ce7f1d29198673e86ee8bf739f474a456b8ad619822eac56b0bf5002e00585fa8b633ca42d844319e5210c22c1cf290ba9098e00c8262894b003c2c1403b8f1a2b82009c03b15b900460088012876f0edc56c426f84de2b6a038c07115c90976298825c830b12940c2415982aa0562323c647096914c61738530898f29c426341b183622d1a41ec4490dd9182e232845f0c151c8656e8e090e4120c65738a9702a5186e524861a9047384c5798e64871f127c2d6831509fa0e3a406c80d0d07382456e8adf1c3e15ec34140df84760c5406f477f98de2e22390ce1315e5137631f877e867f007c00e8017017e13720f3c5a903ce0cfa2c1c09f090a160a2a5c45f15750cfe3c5856885e70cfc17944b59c3e2b7c5c0872085e700fc2a582f316150cc625a83308f371e6c421411182221ffa401c3c3078e1bda193ce151c520c9a3d3c3b1090a2a320fdcd6d03f635aa06ac021003e03520aec15d02be09f23cfc17b031a09f23c8c01700320352390c5dd0aa204b223ecae50ab6127c23e44f383421c82235c5af09e50da64da842c85ff2b7401f846b05fe1da45ab83688f1b199c48b87f88eb32db42ce45bb8b763992386cd110f211c2e3d78ae68b3f355c2cf8ada871b2b7419c838d00751bc62e788228cff274445f867e8cfb19f437841df8d62077a323cb810c8d04b6709812c8b3f2cbc2cf454d965e2db2096c6ad02590ece2a68adc870b22c41c24025817e00920efc927076500b64ed861a804b009401481df03aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2e744a78739067e022415b873d15ca127c0b9853d110a165c05282570576130c53f80548223165c5ba41098282320c2e1847d1a0d02b64298b9d104a2b942d780ad0e9a042424f81d082132e74429881d06a6209415e80ad0eae20ec416875503a6032457285af021202241058a7115ba08ec459844f0c4a16dc2f8830308da26544c8868d07be2a1c09f813d0b2a16442ba88d082132b945ce894f088e214c40e86bd15c22fb429e8173093e246c41280ad0eaa1d343ab8373057a03241a98a95152216bc084824b076e082411d4109821214f424f8ae1123620943aa874d105a2074064855d1706291c529836103f212b404583c902a104260cb853d02e6127c4298825057a207435e80c906a6253c09d83c90072234c03e846d04121a4c163805903121c640848239074e11a42398349022200040a182370aae1e8412389c9044e13ec4244111893e210c1de87a10236088c088419796ea1b1c44e81510b36164c2c78303058e22a438c8a99047200fc0cb41d38192020c53681390d1a2b74459844f0be1074618a84e709fa238a0a8c49f0dd6227443c40ad90a62e7441282bd103a1af40648353129e2b942d7815110a62e741a9881d0d7a253c223875d05822b8419f8447173a253c429881d0d7a1d741608ae106a6082c56e88b301920224056851d0696266422e85250ef22f0c59c40ad952e111c5728b9d10a60d4c4a7881d0d7a1d741608ae104162b7415d85a5104a0af40648a710b5e074c4298b9d06a6111c4a7881d0d7a1d741608ae104162a5c56e88b3104a0af40648a7115ca16bc12187190c5205cc1168041006602b444a823b0abe0b1c0e8834b13320c0422a820f089d08b6136876f03aa06bc16380ad0442225411d41d3876a08e43bc800104ee0c7c04487a702da095c05281ab0f4202b4599415183a605cc2ae8151010604e4221806e82a308b400d83c900720a440a289c300fa06bc0d5815083a7214c5ce8373104a0af440e86bd01920d4c4a78ae50b5e127c0b9853d05aa05cc35e80c910a6111c5ce85af010629b409c83a90d1a2b7403781d3116609142cd84d5087a0c0c3b2823c83a70a4c4598245087a1d945868059037e144c1b1871903a62aaa149c55117220c0457087fb0956119c237848f052515465c883dd15c10b56116801b079200e41488145138601f416387a10e321fca15dc447173a1a72116c53d16ea1b1c2cb8ae1123608b423689ad0b762b72116cb750b2e2b8429e86c70606163c2c9859b02e6127c15e81a90a6a23543e482cb0cee19e4347862b10960aec1088a43045a211a15dc551007e0b5415d81d5047622a404088888b7700fc3ba835c8aa30c0c56e840311662104164423d961a2aac02c889682a31bbc1634055973a214c15f87390e7a22cc2238a970b5e14f402a83b10f4e02fc3008895049615740a8823c873f31bc1668c8285d31bec12441e783ce0ba41cf4539829a0f72279cae11cb622ec25a839b1251111e2e58ae485270a4c3ff43ed9ce221dc5e2879709e50e5609685b103320e521e1c9bd0c910dee2e58ae486bb0adc01f87b0867310cc19742ff835e227a174c2c7148e18da0f9c64715a21772074cb3b03a9014e57280530bf22b7415b82ff01d20ba43b6805315ce0f1c56e8ae513da02fc5418af9076216bc1a1847d15b225a41b882e503e50bfe0b9897285d32b841d8805285cb1b3444740e98786014a06ace1f0aa21b545a580d515ea18e205cce8516120fb4208405395ba014c074845f06722af2048c44702bd014e3b685bb15ce2b94074855915ba0cec23e8ad905d22b6c2a2803f10a61e8c02980e905fd014e570837b11d620c4541891b096616bc45b89b906de228c246831d055a02e4172809100ce014c1ae8a190a7116ee2e58ae4897f355456d8b1f0b7603543cf84be81d303a456e834315c909262d88248872b254412840e995ba152c17480e915b62b74572876d08fa2b641ca803f10a61e8c43f82bf112225cc22f825301f103a656e845f05d226044c18ae50eda11f456c82e915b61f941818add007e15141b686bd01922b7c3d18999134626744d085cb090a27b4573837b14ae1da454280e9035202344bf80b911f61ea40f1840693072b9456d85cb1061260656e898315c10ba657282e915ba117c2da492993c2229e0cc86fb13d216c45628249930209420f9cadd08be2bfc0f9824914790ba657282e90b962b9a174cadd0686229c56e82e91251057e43a8e7102bd24a647e80770da103a657c899901d1229e56e83430eda11f456c8b7912d21db423e8ad9072a2b7406485ad114e2b741248afe914f117c51e81f280df0324358810080d7229c205842f00d601bc346848a91cb261436f8b11163d202e1e3891b1251107e1ad841e8cbf2b7422f803f06722b5a23bcae1135e11da262c4c509e10be656e8af9007e0be231bc1e70e2e1a4c31b852081d726b4493898f01d518d609c88e485e313fc178423d95be2b741b1845d15ce264c31a86370c7a08f41da80050dee1f5c50380411015130e57383b50cbe130a4c9c3b108ba264c4cd86f711fe282c50385af167222543eb485d80b218fc42e49af937a1e4a4d5c61d18dd1db62e78ae48dd30a8c3b6469d8d3a2dba2fdc81b08ed0a9e37482a68be717ec552415f82ba057c2f9476d90d21db40bf8a788f9f) (q (ReplayFast.packedGroup 6 0x198c0d48a470cc6062429183bc8353016431f818912760ef424285b50aae2c341fe823b02662d64431418d868a03040a08c8303622edc5a5890f1a0e079c5c4839b0a9a278425a88a680d3127c404889d0312137439040058af6010c57288531b02111c54a8a91152e2e742d7800506e224d43db872f107620b46a082bd107203242278c6f068a030406a80690c7e07045db8b4b031a0c0c43d88810d421c640d4849f1dba31bc74d8d81079605f42738e1f0476082c7048ab5038906a61db878711ce0a9c52982130e61063649a8edd10a61edc0648e9b031a075a034c4331dba0dc46a08935107231bc1a280c110a61edc0648e9b1b0239c477585af1906050424281b1111a17445db8e5b169606a40c68e0900d219ac3f087d31aaa35b43fe8aa50616247c23e8d0680d3127c41c82bd0e5e214c034849f0e5e214c3a583bb03a20a1444e4069880601043a483a903a222741634005888e2a5c5ce8005110e29f40ac86f713e6029439d87a9043201a433288ae843302fc223800514fa1bdc44388d515fe086457280a50e7a010405642198806281a109c9cf0499082e2e2853b123217240a6880083eb117c24f831d06de1204582854683af36041b88d41126a20e46378345018207045db8b4b10a61edc359863f0e5e15ec704881311620ca438c81d70796238427241d79c3e2ad40e288e707761d2420141c5868a350406085d5060e1b542198e711dd605f458486e513c21bec2d882510b060cbc56289e9033217743d38e5a8383097c23e41a99b020dc46a0883918de0d140608c83028206c45db8b4b1cb6174424284331dba0af439786071ce23bac18188810336382433581c1048a1c8458689450e62341c0fa8b890fc215340d441c18d8e14f20d4cd550615066e51b850a831b127c41c82bd0a76117c51b850b05f60d9411d886d162e218a06ac0c9088e2e743518a39110e0564242888d1552066c449889a815b14f40e040a5800a111c53e86f713e6221c46a8b9d02b2010c5728853152e2a4440e882506a602fc57f8485111a17b45548a2b0f92066c1658893065219d432786450b1223d447c8986800b010c5728853088e2a5c5ce85af014a02fc0028cf5124a2e7442980a506a631bc173857f0baa010c05f8ae50a7a10cc76e8e9b1b02111c54b8e711dd616bc18188810d8e134c00f886f0106396c57a8aff1c120c1c05681a70bf2341c2e685d301aa18e41cd8b4b13c21a0c37d819913d22b142188251065e160a056c2450a7a05cc24f82b710a6227c0ee878f015a026c2fe400583ae0d4c63788250b8a14f40b9849f08663b7415b8cf50af63a6c6c08e711dd6069c0d785f91a0e06a40c681770a42001404185cd15fe082c0e28d1b0016065c07f8e5b0b9214e2105c943020610ec0314005800a069c6838c6f093e10cc76e8cf51b023bac0888b750a8e250472d859b06de235457f8196835331bc67a81a71a0e174c49282e70afe127c2198edd1d3639c477581a9034e341c2fc8c6f0b8a14f40b9849f08663b7415b8cf51ce2007c43780830b9a2bd457f81971cb6117410541a982222dd42a38e5b0b360dbc46a85350352387c57f87c907f638246a086390a9a243c5a5812d0892057c4f089e90df62b142188251065e160a0ebcb9d10a602fc1a9817315ca14f415b81d703ba227c4f380430b8a127c2bd8e9b1b02111c54b8eeb0bfa15642ab8767001608462ab849f00aa2d3c5ca88a884170f744468725090605320cbce9b1c122494173857f0baa174c31c86b9169619ac70f8ab50dca278437d8683033227a4562843104a20cbc2c140ad8fc2016c30882c6814b2b9429e8173093e1cf4300889f014a0c0c04d88fd00b6288c16287770da1029657280430af62a5c77584471b023a6c15b873d13ce227c0b9853d03ae127c300855903ba17142ab87670016387c704847d1a0e10cc76e8cf5124a39c42da80bf032e0cdc1628e5b11fa355402a869b1a8203042ed83070daa0e6c4f086fb0b6209442c1832f158a27a40cc86831696115c5dc82d70df1015624f8b4f04160402005ce1f1c1211f468384331dba33d4738845d01ea396c63782e70016084c18386d50736278437d85b104a2160c1978ac513d206643418b4b08ae23f402d82c50e6e1b42021cae5088e2e744a780ad0e5e1cf439c83b5056e015457080430d7a263c5f681730a7a279c1488add135a21ec0cb844300dd010e2218b9d008604ec01c8615014a2d32037c49f0d620324037886704171ccc46a404388862e744a780ad0e5e1cf415b8739076a2b94108808300fa074c29f8b75093e05cc29e859b0416010a108cb9d0c2a015457080ad056e253c39c83b515ca111c54a8a91017e029407c80ff17c22bfc56e88b3135a26a429e89cd032e28ac495852708aa281410889fb0432150438b863084170c0c4c641d3856e2b7401f854517ca028c1a08696832f04e45ba849f0b8a163c4548600814b2a5c242805515c202b439782b70e7a2b94417883f136214f424f89e7113e07043008add1166113c30f809b013e2e8a02ac0ad0e5e0adc5ce894f0e720ed439e8ae5152e2a442d7808900aa1ac4379882f107e117436b86d3076202fc2428bb5017a1e9c08882f902da22cc22784df099a28c42f840558112015422e8bba80ab2b9419f8111015a1cbc1058add088e) (ReplayFast.packedGroup 6 0x1f7c1ec8a47164a294a036cae110fa021a032c04315ca019422e83b10b690196032873915c21cec478888714fa111c5ce80bf041608cc03389c100b9019e09d8039056e2434469846511a901964298b9d16aa02a467a8925056e2b844438a7d1cb615ec04080431d362b944298d81088e2a5c7388eeb173a16bc032806715c2214c2238b9d08e2301c38286b30e2a2052033c81d104a056438286a10d660d4c38c89f31066055c3148173102a31bc4018d4112ea0b9c2a580c10ba22edc24287151c122d2c23185c90cd60e6c0368485056e2b84443831d06aa10240338123121a1ad4045805f075e03a406a406d9c3e1a0c0cc89e9065a25b443b8e79163e21d40528109080601041d4806d058e1e54114809f0fd1029667a82e7056e346c2a6853d0ba607740d38d0680cb2b84572806508e2270438a8005007204ec4694065952e020407d8b09015233d44928c83023215fc2ea8043090a2b844438e5b02823a6c57288531b02111c7388eeb173a16bc46485c90b8a20940528c6f06120f1c38a8b9903de38245a583250cd60e6c086803301c603b4033831d062a1a0c11d819912fe01944f483af065a25b43e488771cf20a1404a80b71a820bac1938d0701e2159a086c485056e0ea411d831508262ccc30787a1015904263b58a0f158a3bec1744067890a019c5998a2f047627fc209809b01bd03ee05482b715c2221c53e804315ca214c54b8b9d0b5e000c01c813b1192301c41283c911a619cc04588d5087e0ebc0cf80d503220b2413d86c081ab01f42428887080628d451880d5035e06ac295852d0f42242c18d8b9b108602841fa840d031207344bd820081ab00e405640a995c203ec08480a9027611c44e088d3007102a63518b9d03ae010c5728853180e24d4416844f01aa23c41fc80a882132e744298b5481f702fc3518ae510a62e743db820b000a064c054c60b0e290206054801900862b9408680a90032010c57283c701021ce439d820b15c211742da4081878e010c572808108ba16d2040cb9d10a6209440e80fb015202045728ae10ce204240eb86a30e8220b43aa844f07f21892084c44701022e74570815900862b94429835318de207452e80fb015205046c08a971ce22a542d78cf502a203ec7048d81173a214c1a98c6f068a0b9c2bf85d5060e111c0408ae102b2396c02183c717d2050474d8ae5152e39c47758221040a0b1c68387190fc21a846aa8457190604242948b4b0b6a1b0c09686df08c617242248e790ae61d9c4c4415182a2081c38c862908b605b40748cf515c219c472d83c70af6007400c850f056e2fa41258d811dd616d423284030a7a28d43b5855f03ba177c683852d032e0c74275415182da03a4704834519ea0b9c2bf85d5060e2b843388e5b078e007400c82b717d200841258e9b1ce23bac64181090b6a07bc2328b4b080614f4335812d146a157c0ee84491a0e14ac29684eb063a0c6c70f87a110ea057402d84bf13d2054473c832d0b8e25b2086c00515c211741d885b481f702a40b6801915ca214c5ce81fb04262b845cc8004815305b45728853173a2b741118add15ca2e640408a7d15ba2b9422385af021a020453e8ae500862be41818add007e151422f816d056e214c2d7852b09be078410c8789015602a410e8c0b019a02fc596854b17560b141dc85c502c603ec3ad8247138d043608684eb06361514300803f08be23243be878a84472b8410981fb8e5e07ea109c353017e2332086c4b30ded020600e801915ca16bc088849f0a8e2b8408684eb09de020410985af15ca127c08684eb003a00642a384ef12760444570817d0a7a05b415b802110a62e7449189210f520b1c412874d0a561322109c00515ba14ac08d410d95ca007400c811115c2214c5ce82130e5e075c111872f0042007400c8ae510a62e742d78227007e2b9400c801d16ea163c2a385c502da0adc2748219021a1d6a113c1510e9a24d2111cadd000a297449a87b70e8220b43aa8753089e16dc58183f884272b9400c801d16ea163c0888ae10086171424f816d056e16bc1118081043a22243ad8213000a2b742958ae284472a5c572817d1a0e2fa467a89250df216742bf816d0a7a007400c8547093e16bc1b7811108663b7415b802100863a6c4298d81088e3bac5ce81e70c7607746aa8457037a2d2c488835318de174c45680688433117c42983b90c05084e1e380bf08e903a602082b701d22872105c8f1000907ee39e84de83cf151401f81d483af20ec49a41d192ee25e41fd41c584be0e7c09a415f88663b747758e090cd60e6c4f086fb0b6209442c1832f158a27a40cc8683025a01242f940699c12387c7388e5b0d0611244f086fb0b6209442c1832f158a27a40cc81fb02bd00162bd804315ca36042238a971ce22a5454885af000a11c44e089bf137a1e4c034849f18de0d1467a82e70afe11f468385d30c722d2c29e81730b8a175415b8e9b1dd602fc24285b5035222341e283c10bf2151c72d86d113ce17f40ee836f11fa38242ab8e1f12221a0c6aa8767089222b40cc89e9065a25b443b8e79163e21d448a87948353020c09c80fe80d32a5400289bd152226fc0218ae510a6111c5ce85af126a1edc397882d14a610d4064844f148e28cc32c806914fa1bdc5004069948e093c238849f0b8a14040e880690f0e))) (q (ReplayFast.packedGroup 6 0x42c5ba858f0b8a13f405984f1115201bc47e82ef0fce26b42cd88d5056e084408281df00661eaa037c9ad092210f4037891281f714f40b986a91091023e189853d056e233c0478acb0d8e166c57540f5990605040d840ed95ba2b7c2bd8e1f1c1239c455a86e50c6611e41d040d583a203544be879281d3173c57240e387ba136c26c859b11ad037e2f782570b3608d428140d583a2245a069ca25018e08ba067c42105f60cd2061c53b073902de4e0868c815306e4243402d94922a6c016408f86261a22043cae7000a204203ac07515cd020657389310f86185a03dcbb7121d01d60028a7480e72b9c53e88f10c4501ae57387b9000a246c47f4017802e2b9403580c90ca101ae23e8ad910a6005c0358ae50b960d3c25987b9000a0e941aa8489143e02fc2f083c7035623fc038c53d02de076c05583dc80d701ac2e58ae480d711f456c8371000a16f40b787b90c42166c00b806b0e7a2b9429e81db0ca202ac06280c313fe136a035c7b910a60ab43288ae4802f1db400b404f929e00140278ae500cb12cc2d34017800a1ee400b8ae50b9611f456c894f009e007400c8110809f1d7449888fe802f00143dc858b08fa2b640448065002e0abc155893c802f11f456c8065011200143dc858b129e01ac39c82b702da1cac053804f076a005c30b406b8f7211f456c894f00ca0224002858b10a6209415e893d014e013c00b8811076a1c64581817504ae255c14c40658f7200143b6837b0746253c310892f12620ed43e687a90f49013e047807b04ad005e2c0857d10d100361c88393052900160028adf152e120418e85af009e00342048123029e2b92006c5af152e001456f831d00ca005c035800d02f20fa4572406b952e0f0400285af15be0c74032849315c9005e54b83c1000a16bc56f831d00ca01c454b83b115c2013c002806b0b5e005c401859b150605ac572800d15be0c7403284810ab2053c1f4818b06f2048c03a80cf081501c62498ae480d7001456f834f15c9013e572806b0b5e2a5c0028adf063a019405f8481002e15641a7814f031615dc1bc89ff07d21e9c27a8ae101a62d74027823b058a048403980750816200c2cd8a8304b501ae2d78a97000a2b7c18e806515ca15645e5834f0aee27fa00bc01715c901961e28b32809f2b7c246828f128a08ea00bc5cf000a2b7c1a785af152e001456f84b317960dbc18e801700ca013a00bc5af173a2a5c0028a5d002e020452b8a9515b2214c56c8adf09662f2c2ac831d09020de411d807115be12cc1b78bcb0ab20c742408b5d1146053c21f83b115c2016456c81890192021c1218c090d9e20942898a55057a07f40358a3f10f6221c52785bf13c5021e1e283c1092501c640e8c08802f001456f84b30b5e2a5c1b78bcb063a005c56c8065009d005e56e85af152e001456f84b317961564040831d173a021c05480710e5206f44298a41002d021e0028adf067612cc2ac8b9d00e2021a00bcadd067615646048853002e173c1a9401781922b7400b81f481532b7c56e833b047612041bc408791221862040c4b3000a2b7c2d7808106de2b92040c00515be0c740698ae50ab20d3c0c5404f95be0c74027814e80db1f8c1fd405f893e05f4273805e80cb156c258818280c70d5c307405f808e08ea002cae50b9e001456c847c808f0d640dd8046800b2b945af8004808715ac2ea85eb1a820302002cae510a62e74040800515ba117c02180c9056e15142f1803f06da015c0d683b90159015e33989430bfd010e5ce8853000a2b7422f808115ca224430a87b7057a151401f86970bee002e05f8a26800b2b940218065000a015c02f8173056e15ec0408e9b10a636042238a971dd62e745df881d015a0a4444f88bf0e721cec584800b0416021a02fc2b710a62e745df89e680af00145728853173a1cbc603400581922b944298b9d00da001402b81ad01ea02b202bc04308ba396c21d845f15ca17240408a97056e019429e85c502e620d467a84331dba15ec6c084471ce23bac637805717d600e4557820903aa341c02f8495032d015e2d78a9715ca010c21d843f015214f40b982b7093e018c07180ad03aa14ac02b80de8153117c2e482b70a7a17140b988350af63a6c6c084471dd602a404185cd020600cc005400595ca019429e81730b9203242e2849f000a0ec41ee841d029a219a002c06d0192001457040a98476104c36340a5856e00e421388d2800b05cc15b804315ca1c542da80050bf20a42036c0c915ca01940a0804310a60ee463780a9173a075c49a882d089e214c1dc8c6f06e2350439780c915ca019424f80431d36111c54b8eeb152a2a442d7863f00da119422f845d087610fc57080a5063a15641e588a300920edc3c3818907ea22941dd8a55139606cc3a488e1032901b642983b900862e7449a82bd15ca020403685b5078e001409d88d3007102a664184850362223457080a9152e010c57280c9090a22345ce81d7126a20b442983b918de0dc46a085c91d36111c54a85af1b020d1406085d1176e2d2c22f84591cb62b8439786070b8a10cc76e88531ce23bac05b849f1b020f2c1b78d07076e15a427c8b890dfa057a05bc18d08f902a638a80050276234c01c40a59b020d1406081c10ba22edc5a58e090cd62b8431f84331dba16bc03487fd1aaa1b6436e809f1316) (q (ReplayFast.packedGroup 6 0xac045808900ae0f04181806280af14d43a3846d0ea226c456e85e3007e015c2d18a3c802b0f0400a800f00b6027c24280bf15ce0c0428184b30b5e00140fb831b0eee2ea451e895b0606031c1eb8653083e122a022c0230782016c2e782b7013e121405f8ae708fa2b64570845d011202f40228ae1001e0004493893113420a1c3d4852f021616b413a8b96808b01145e983750dc20bb41f34045813e121457385ad0a06001418d89028057246c00082b7017e114c23e8ad90f5e1f043e18bd30802263c3d4802b056e027c24280bf08ba02f41ba86e1047622ac1868565141900ae02280bd121a117c56e86e70055011615b84851596246c1e085e300de0c344d684b90c1a17b4489892d12a62b02015c553013a2b7a011c3c1056e027c24280bf15ce114c5a28023046a0f0400a800f00b60adc573891b1722140c25985af03ee0c6c3bb841512b60c0c1eb8709155a2acc32b402395c211742e28089095602f42d68023124e2e6a011c235013e121457383010a0612cc002831b088a28340bf84eb0836105c094875a8027121405f85cb15ce114c23e8ad90b36020404f80990a7a004448d8a83056e173c037805b02e6171401580230b962b9c040809900222a0c0b9806f056e166c009852f04ae020c5ba4023818a18140e1807100020f0417980af135a008c11a8b4504ae022c04180450c5e1134168813b00c9008e0b982b70f5a027c344851f0ac204ec0458137095a09a4011826680e305cc15b856f0d12147c0a1813b04ca04da032c17906b501163b18bbc805717140b9805b00de0adc29e809f090a02fc573847d15b209e442c894509da04c411d86890a5e095c04580db005612a417985c902f100ae3d086af03c2255405585af04622122011c9710829004e2e2817300b6173c15b853d017e114c23e8ad9007204ec026802b008a2abc56f80130c0a1e7432d884901fa13b422c82c305a21ffa008cae7013214f404f859b090a02fc229847d15b22b8422e83b10b9e1eb4426876916f2008c15e8615133a1aec35e80650276027427680d10022113456f82790c0a209430087a917b60dda032cae715c2213423e8ad90b9e0af430a86bb056a02fc2e285c90f5a117429e877302de01940a88bc880cb2b8422e877302de2b9c426847d15b2173c15e861513421aec15a80bf090a17142e484530ed21eb41d8853d00fe2b843d682bd056a11743b9806502de2b9c426847d15b2173c30a86bb017e17142e4853d035e05443a28071093d01960b78ae7109a11f456c85cf0c2a1aec5bc80bf0b8a172429e815102de2b9c426847d15b2173c30a89a10d7e117429e809f104a01940de87390b32021c03881db04e21814087801080ff18bc226827901ba039c4128437060606f44cf8bd880472b9c23e8ad915c2173c2cd80990f5a2de405f84850b8a17241d8845d0faa14f404f845314e21dcc0b7807f035e00cc3fb802301fa1f5c0f0811306e2087c13885a116c101fe570859b08ba11f456c8b79017e29c43b9816f05ea17142e483b110e214f4242815d00fe1e84302807107ba032c5e487db0a3609e45b0415d8b362b8422e8b79017e29c43b9816f0b8a17241d8853d086e040420b813d17ad054613c89a517ad034e2d2856f04c502662cd80bf14fe2bb453e8ae1056e11741d88a211662034c04c40818b962b9c23e8ad915b6214c3dc80050102064c47f408188fa2b642e58ae715b6057438c80050f72214c2cd80bf08a614f424f818b15be02042e5859b15b611f456c8ae702ba1c640c58adf093e00143dc8347017e173c221817d037a1cbc0b181e902e6137c0a841638e5e173c52c8adb000a1ee41a3815d0e32214c4c787a913c61bc416f89f70f8a083c0e68b5b03190206408858d010224bc4d083b515c206943d482bf14ee058a0c9c92f126226843d48c06831b0c84423418b893e11f456c8453120e05f20c1c7b908fa2b6442986b103be1f640d682bf15ba279a0bec5c50b92110c05f8ae708fa2b64464812082f314f40b781790b360c6426d41798a7a169c38783030e8d05d64028503096616bc374416b95ce1f0c3e087af046a249c35889b10cfe2b7c0b5808e824711f456c817303f601bc15b80bf0d3e127c091871b03ce0d74014850a82470adc05f86730ada0d6c082c2a3020a048c0bf846a82db05cc3c1416b813a28241c6416388ba131a0aec7b9000a0e2a062c1af018a1fda097c839025d054600287b915ba253c1da80870a0623fc259859b0406212407d853d02e613fc1ad84d510ce0c0c35887b3109e1b5c41f86d3099a23dc322412385522dd2090cb4f1091011e0628046822308d4344410d90b21d0c28c410b84c215540b38375174208dc057894881d72b9c1c288b313a2244c07585090d7e1f045fa4109949a2f445d54103893e14f40b985c5020a040c1e3891b124e1b8c5f18ae0820702fc15b8103135a26dc3af868c8207110c2e780bf1166156c56c85c5092e040c02d809f026209e438e8033169a1e7417f4105827604e4454858f16e9040e0ef88670f7a0842037c53d056e171400d801f0bc60c4c24f88fd0942170427e86c716ea2b7c570830301660bbc2cd858f116626b408588d509e21f9c454806f0206110403b86e3046e077c4eb41038bc6128429e85c115c2006c00f86c706060c4c56f88b3093e) (ReplayFast.packedGroup 6 0x1c8c50b857306561e3437f8433049101de1a1845f025601c61628aba80df165c484406b8b962b92030c28d040d015e0de872f13cd015656c8adb0e2e2e12027c4a715b1013643b85e907d900ce3db8bbf03a500ae15b86ca804f1ee4429881c802b28dc00a402387821412010c13b0cb900565e384d70185004e3e0837e8003218400040118502020c06f40018002013c22584430b96004405f80130142127c00a82b71746008c01982550b3602645138b3e802b00542e587af0022004c4b288ea802b0004229804d0022114c05f853d088600040108027135a013c2e285c90b9600ac0ef80eb002a01bc1ad404d917e2b7a013c2b715ba00fc513885e8043013c0b98783056e172c00880bf0056004c00c802104fe013453e86710212009c4ac8af911fe133c088404d804205cc0278019003a2e9c10f827f0f06114403b82b7093e171422585c90886173c29e85cb002202fc01580130a1a141c181859b0b1e24e40138add0ce605ac0914027931a2acc4ac80de8003013c2e2844b0b9214f4228802b002602840d7852d00c2000415b817300ee2e8c03787a105e6009c09d813d02720d6c02b82350209009e0088451009e000403b87a105e626b40d780130142112c5d18061037a17142e484430b9e02fc015845308fa2b6400a86b103be2b7c5e6804d011e08d4152869f11dd005643387bd00a90006296852b035606bc027844b0886173c22885cb002202fc0158013014211f456c8b7913fa16b417880010a56013c296801115061ebc2d682f10b9e11f456c85cb11d62de402980610b8a112c2e484430a7a114405f802b002600544ac80270a7a0a8c1ad84f1061e02cc3d084d9171a071c0e480f8804f040404580270de900060fb8585048201e4000823a80c314b429581ab035e013c22584510b96004400980a100ee2e8c3d082f301d62b7c0ec84c50699015e09d813f06b61a24565847f0b36022c28a82f71599013e2e5801100562b6c3dc8005102201ac28184b30b36013c0de817c809f2b6c01585cb000a20443dc85030b36004403584b3109217142e484430a7a02fc0098453009e2d3c45f8056809f2b6c0028811096617f405084e309c22a02018c127024a2f72008c5cb15c20ec401580110f720014281859b102211f456c8ae108ba12143ea83e50b9e00c411d804e80af060c56f40318a7a1ee423e8ad910a602fc00980a1007204ec01882bd14e206b43e5403189661ee442986150e9e20944ce89a30d7a04cc30087a900b201342ae85aa804f145c17e8424802b127c05f8013014211f456c813b106e185435d86bd004e0274226827900b2209429e87a90c0215741f54011890a02fc15b8ae108ba022405e85c515b6173c015801308fa2b642e4805716f206a407f8031002a004202bcadb056e2b84044825880630adc0378b3701a608ea00ac7af00a629fc1b488cb15d223fc0ba89f312c22a4c547895d15be263c45986151056101a008cae1017e172415b845d011202f456d80770b9e00ac00980a108fa2b6420c80110a5e005401884ab0f420c042d6823b13e227cc207898f02fe2e8c022841b082e04a401987b715a500ae1e380bf0056218448d87b914c22b8456d845d0112121415b80bd006100ae01580bf002606744d083c7014211f456c891b125e249c57087a908ba12142e585cf180e043430a827910a604c41398adb027a004420c801506b616b402b402b8b962b9a014cadf0ab2237a009c5cb15ce11f456c801300562b6c42987b9000a064c28140018f5e11f456c80bf090a018409d803900a6114c29e804915be22cc00084b30c7e2ef44ec87cf14210006014844d00ca2674038853d096602fc229847d15b200040f18377181217f41e4807d0f4101c63d48825088620da032c94b0c29018613c8859012500ae04f8013090a02fc2e58ae708fa2b6415b85cf00462b8422e83b1011202f4018802b125e249c49887a908320d2c29784ab008a08ea015c47d15b2172c57380bf0b9e016c00980150f42008c570845d076200ac15b8089017a027c24283010a0612cc47e84930fbe1f4411b88b3105227cc11f85a5131e08e45ad82de80570adc5708089017a2b7401f88cd010a29ec0e98bd30055015e05f82b708ba022405e84850b920ec402d87a1013e06044c5856f083600cc2a1886d014501162d688d880632b8404482b7013e2b9c5e983750dc208ec05a8ba880571cbc38d402395ce246c02d80150f42173c15b8485017e114c23e8ad90b5a23f4249823700661fdc018805715f2008c18084b3005619c443d806f020614f436882f1159a04bc1ad844310cd00ae573891b0046140c23e8453056e173c02d80150f4223f42498237006602fc3fb803100ae2be42d6809f090a2b64022802b00de1494030402388fa114c15b85cf00b600543d088fd092608dc01980bf0fee00c402b8af9047e16b4573891b013e121411a87af0802008c43d898d1596007c037844500c3042407584ca80af16b4573891b017e2b641818057062a011411a87b90f5e008c030823b07b61b842178baa80af2b9c48d8485017e1144181809f0dc62ea41eb8971175501162d68ae71236027c24280bf0a06001401583a9153208ec087826e8057246c5ad89b11586256c0b24023846a1ee451e4015856e02fc57384530046011448d80150f72)))) (q (q (ReplayFast.packedGroup 6 0xfc00381bd0159001e23e8ad910b22b940e08ae10b961c2c5aa8013007e117c158808d0a8a2d7c5b180071ce227940a9895b06d5001e572805315be0704570876d0b96171403285c908fa2b6442c870b16aa0604009845f0ac605340be816f0866127c2bd8e1f1a0e074c2ce80b10daa001c76e8eeb01fa3a6c31f85d71b02019c23e8ad900a62b7c57281c115c21db42e5818110b205e4009803f08be1c2c1588b55128605f40b78065086615ec70f8d0703a6167405886d5000e3b747758cf518de174c07e8e9b0c7e175c6c0831f062a0c8c4a08639169613ca033c06715b6115c0868b4b09e5019e2d6899680cb11f456c885915ca070457085cb02f2004c22f81810e162d8c0ac80f915b6019c0e08ae100a62b943b685cb01f22b6c385815908fa2b6442c81790026151401f8b5f0b9217143828b63037a1ce43d4872701860d441038667120212cc1b582bf00ca034c05088b70146230c463855d053e0cf4242831f17cd019e1588b5503062d9405a8081031216cc01f89430a8a094c26f81d5014a14b4295888880272b7c029857b1c3e11f468381c115c2074c2ce8ae50eda172c05886d51dd62b640c080fd1d3617242e2870b0e0a2d8c72d8d811c12004c4438159032a21d458f80f915b61eec5a58683156a15cc29889e905a625b40b1873901860d447388e7910ee21bc583876702e6019c5d3416380a61db456f81c115c22b942e580fd1d36396c2bd8e1f1c12074c2e285c90026065443a8b1f1dd611f456c8d070b3a02c436a8d8101f21eec5a58683156a14c42b989e905a625b456d870b02b22164382863f02c605bc0be81830d66040c0848e711cf221dc4ba88bd14921a4c26840f98e16056423e8ad903a203e40c5401388fa341c56c876d10b22b942e5870b03a636040ec873900261c7c0ef8b4b0f76001438c87c70db61fc20efc05315be2b940e08ae10b9611f472d857b1c3e382468381d30b3a02c436a800710ea2c7c76e80fd1d361a0c55a85730a6227a4188819683b3070472d8adf00a615ec70f8e0908fa341c57081d30b3a2b943b685cb01621b540038875163e3b7407e8e9b15b21c2c3828d81018627b400287bb16961a0c55a85730a6227a4188819681631db46c08307016238220cac47d1a0e2b643b6885902f233d40c08c6f0ba60774385870515c236040ac819508fa341c67a85d316c61db43858d8115b2042c040812515b6167c2d983c702ce03c44c541958306081c061823903a20afc0ca867b0b3e192c05f81a8800f07040e98ae50eda172c23e8d0715b221640bc8cf5030231bc2e981dd0bae36040038b4b08ae027c24281d8800f3b740298adf03822b8457285cb01fa3a6c2e485c508fa2b6442c817903a6396c73880071a361d9c1cd89e103b6014c56f81c115c22b942e580fd1d36396c00289ed01d620340cb40078eda360423e8d070b3a001c56c885902f233d40c08c6f0ba6014c07e8e9b0e1618fc2cf80050bd604344f6808f013a03ac3d4816f02fa22f40af41dd95c22d8c3b6870b1b0227940a983d1110605d404c811d0b3d076e2428adb013e076602d88fd1746003c36841d388fa341c56c83cf0d5a31bc64181810b962b920e8c47d15b21ce439d80c30e1600143438072839b11f456c885b02f1059623e8d0715b2067c0b28cf5034907263b68d8108fa0cca08ec47d15b2206c08e41c393d2070a0e3c70b08fa2b6456d80050fdd070e1698196823b2b8423e8ad900a611dc4df811c83832b9400085d88373000474d41979dba3bac2198196836739745708479107906c656d8d570c5906962e982a116ed067e23e815115b1059e04f84850b0903a655280e91b0103fe15b8167136502be1408256815702ac057850280df165c43980ff126e01ba0cece1f1c1203b4048813b93c204ea0cbc6fb032d04ee37d813a832f1dc4095413b901e04aa033c0bf00cd047e09d8634823b17ec5704031823e0474018412b825601ac2d8415f82be2b92091c005024506562fa805280af015c57241938f162b920c6c5cb11922b9a016c857005902a60548ada8027004c573412f841a04ba0c5c76d11e5060e3b68b14818b0d6406240638782018a0c0c76d129a2b9a01dc03b00a505fe216805282fb1db442841798eda2f2457341758cda014a0b7c76d05c505ae029869b15cd05963b687ec82c71db4589415d8eda2a9a0abc8e5064d05463b6837082871db45cb413f8ef6014a06cc0d900a502c60588ae68087010c49f413d95ba0d7457c41378e3224d43a682c680f30684193807882673b745728eeb0866005437d8e09072903de5db85d101ed04be6838ad9123e0972095c25100d6160a030c06115cd009e0138ae682530d7c5734017802e2b9a002c00515cd049e4058ae6824b0e1c57341238d0a2b9a08dc80715cd04462f68ae6821f1274573410d8eb22b9a085c83315cd017602e8ae68213161c573410587122b9a081c15715cd03f632d8ae681f329bc573404b80962b9a075cb9915cd039e38a8ae681bb09ac57340db83862b9a069caa915cd034621c8ae681971cb457340c78d462b9a061c8f115cd02f64748ae6816b14cc57340b3896e2b9a057ca8f15cd02ae5398ae6813b248c573409995262b9a049c7c315cd023e4908ae6810b246c573408193e62b9a03fc7c115cd01f63d0811a80f3) (q (ReplayFast.packedGroup 6 0x4de035896c824701ac091411b80d6046a09ac06b11fd04c6035888280bb01ac02e410580d60412097c06b02a5040e0358102825701ac5fa408780d6021a075c06b01d5037603580dc824b01ac4f6411f80d6280a06dc06b01b5034603580d0819701ac06540c780d6031a061c06b018502f603580bc823b01ac2c640b380d602ca04ec06b0139044603583ac812701ac049410f80d62792047c06b011d02060358080821b01ac4f7410980d6140a03fc06b00fd03f629881b281e32cf43808967025500ee078817b007503c66378c831a0e126c0a3864a81d335043fe80e90a9a35ac6b68beb10ca0a7201ec1a715c2022401f828b007a0f8a06cc57b0cd1035609a83ca80fb0edc290856914920c5a007c00f0f4201f41f087f70f12016460540d391722b7a05cc5730a922b8205acd410f0a04bc43a879102ad02c629e8bc102d21792057ccf5124a341c56c825f0df204d42b88c6e81472b643978d070d5a19540e24099856e251c339896f00f902360fd817281173b743c686ff067204aa042cadb10aa043a03cce7116120662036c42b0dc1019e096883c80cb020c057404b8892144441e403b9a0e2b6424d806d138900de173803718dd004e56c872f0f6a2b644298136801339c470f84b50122112409d400795ca172c775804b08663b7401d801315be014c2bd8e1f08fa341c0e08ae103a6167405886d5000e050457285d71cb61db46c08ad903720194003809f0b5a2b940dc8009009600ec738876d0e1611f456c801302fa341c0e08ae103a6167405881411906175c72d8d810b8a1724242803100ce00142f58853031a05940a889ed02de31bc67a83c701d60f4c0f7816713162d2c078815e80cf001c04f8485006202fc57285c90b8a012c29e81b91dba00ec7388adf00a615ec70f847d1a0e070457081d30b3a02c436a8b630eda1c2c0a08c831cb6360456c8d570f762d2c033855d0a9e2d4c1cd89e1032e27a40cc8683096a03ac0e48c6f0cde05ac0ae82e50ff22304462870f16a22a8a033c76d1b0211f46838adf0382074c3dd8b4b1aae001c05f8ae516be027c2d681b91dd600240258433093e3b7401d8e710e162b64009817d00a615ec70f859d01621b540a08c8314d2047c17885f90262217413c835302de13cc63781c880cb2b6c6aa8457000a17ac0c68b4b13da31bc07588a10d062a940ce400980963b7457281cd037200ec73881c11cb61db46c080070282320c67a847d1a0e2b7c0e985d700261c2c56c885b06a631bc0f78b4b001200146ab81c9096a014c2bd8e1f0b3a02c436a8b810c6627847758adb0b5e209415e8433093e06740cb89e903322d7c000845f0ada02e42a540099dd6012c76e8ae5039a06e401d8adf00a615ec70f847d1a0e070457081d30b3a02c436a876d1b02001c0a08c8319ea175c009870b15b2216c1a98c6f03de2d2c4f680eb01da278472d86830b8a00242198e71033a065c3ee85c28097004c56f805308fa07045708b630e162b9456c8065078e027404280eb0b6a11c4025885b028601e4572804b08fa2b6456f8a4903822b840328085078e16d421d8053000a085456d8067013e03143ef86a480f304a431088b503220e62025c76d00a62b940e08ae100ca02141e385b508e203ac04e8adf08fa2b64385801316c601e43b6805315ca001c0e08ae100ca02141e385b508e205fc641847d1a0e012c67a8b770b9210ec23180eb1c123a6c3858adf15b200ec738801302fa15ec70f81d30b3a02c436a8e5b1b0216bc0028adb0f76027c4c58167169600c4078868301da0f4c2cf819910ea27a458f82d31cf221dc775896c80f304a4310823f116a019c01381910731019e01d81c115c22b940328085078e16d421d8adb013e2e8a032c76d0e160704570803b1ce211f456c801302fa2b7c029857b1c3e341c0e9859d01621b545b1800715ca396c6c0830113da121406c8eeb000a31bc2e285c915b61eec5c4809f169600c403286410cce04fc3fc80d31d3607fc4df89bd00ce070457089ed000a2b6c04f8ae500762b7c029848516c61c2c18080650c82199c3fc847d02b2049456c8a4910b6085403c8059018a2e8a03cc03b0026014c23e83d903da06fc167851280cf2a742dc80d507de0f4c550824f0b3e0e6c3818b51096a1c1c5f38199150e27a446182d30c9a25b2032c03b03822b844f68005090a2b6c572809f047e2e8a01dc70b08fa2b64009817d03822b845b18ae500a62b7c4f2815307a202644ad803b00ca04940888109065216e431e881680cb2b7c029857b03822b842f48e5b0eda360423e8d0703a61c2c5b188830f762d2c00389e502a6256c3fc866f18de2e240ee84b51c3e167405886d517021bb457280011d363b7403281c115be2b840e9847d1a0e001c02989e516c6054c4ad87f90cde31bc5c481dd011602fc72d857b1c3e2c7c43a8aff1c1101964f08609032d004e3b68d8108fa341c56f81c115c2074c56c873b0e72030c4f680050f762d2c6ab8adb000e1cbc029857b1c3e167405886d515ca06e46418cf516ee2d8c0a08e5b002617a41e881dd02ea02644af895b12c62e0425a811d0dea00ec376866f02121ea41948c6f1dba21ec203829713c2122c46380788027070423e8ae115b21cec39c80c313da0014572872f03b5001e572847d15b221642e581790026) (ReplayFast.packedGroup 6 0x3423e8111000202fc6c08cf5124a31bc173857f08ae2d2c6aa8043064a00543ca86c315ca127c2198edd0ba63a6c0028eeb00762b6c006847d15b2009c00b81111dd6000405f8d8119ea249463782e70afe115c5a58d5500860c9400a87950d862b9424f843302e614f476e82b70ba63a6c2cd80db0042382409d8e7100c2021439f8b7500062abc091814e807704c40848e71078e04ec70482e105120362014cae108ba145c044806e8043117c2dd40179b02003467a892518de0b9c2bf84571696005423e87951aaa005c3308043064a1b0c0f98ae5017e008470482dd01fa1b7c05c80011d36070a010c2b708be15b42dd819a802f35046378141190615e401d8ad8802b2b94003800115b60444002834f002a2b8422e8017017e12241aa8a1f0bc20f1c1df8135021227fc2cd853d01620f345d24015801a33d463785d315b6001405f801508ba039c09240159cb6000405f8d81001a33d44928c6f05ce15fc22b8b4b1aaa010c19280150d862b6c23e8ad910a604440028b93024a04bc04e808f01ce03ac73887a908c238240a1812d009600a40348021029602a40db86c1034611ec362402188fa2b6456d8005024a023c429809d0f52050c01480bf01ce11840978e7101d612cc72d8007091217ac0ac80531aaa003467a8925008636042bf845716960c9408880c307f206442ac806b048a1fd40d18347031202841de80210a8d01ae0008e9b1b020fec2a0864502ca24cc743813e80d305640298adb02ee05ec4408521033201a406183f903221504322406988fa2b640008e9b038601ac085402995b6214c00282070db602a200acadb08fa2b6442985eb001a33d463782e7022236040028d55154a22b415b8d1b1a3a2fac1128141017e08ac45086810c962b9409c833f010606a41d4830515c2118c0e781cb012a17245c9801500d603e200acaf1085612cc2c7829b01e603841d5400d801a2b940348adb1b0235540cf80bd1a821ff429b801516be06d200acad91a0e1cbc0c6877e801b01a40648ae5002a2b7c6c08c8310322b8406a857f08ae2d2c56d83cb15b2355402183250d86396c71086470096031c6a0872f1a0e12241a781410b92063415b80d118de1dfc3c2874d001a055c05a8147138a38244f5837c801b2b7c5728559093e3bac00085c501922b841e58ad90e5e2b6c4298489069e388472d80bf1d3604446c080b913d20cb40788a17063a00a40698a5502c600340c48717138a0ef4375827d169e0ea41b38b0e818f067c56d401595b6067c0638edd00023a6c0648ae11b0201a464188191a82030423e80a30ba2115c5a586c31cb62b9400a8e09025a012c4f08add15b21cbc56d811103ae02fc0a08d55031a31bc2bc80f7021e039c73884610242184c45a80f507fe085c10d85a91dd6179c0cc89c513d21c3407840f795b62b9423e8ad9000a03245708111172612cc06880c7002a214c08480f708c214f43a087550e26036a090c0c3002503d60a5814902aa03d207bc0c915c22b6c00281110212166c572847d15b21cbc0c68b930966172406385c5017e048207ac47d1a0e031c03480c915c22b9400a8add1b02320c40c8d410182028c22b8b4b0ba21b0c56d8ad901a20004397818d000a04443ab8433065220b43bf8e9b03ae214c6aa82390c2616dc1f7861b11ba00b406c401595b21cbc56d80bf0222001422f80eb1726063415b81090966166c00a40c788fa2b6c088800501922b845728ad9018e04d405f80e701d6030c56e88b50c1503265728001017e0ae205ecc83022203d43568c6f1a1220e449a406995b601a405e80c900020ae4572406995c201a456d80bd0222001435b86b3025101a623e800102ce31bc56d800515c22b9408880bd02d2067c6a08d81068a0304093807b01ee115c5a58d550ffa10cc77580c91dba215474d8ad903ae1cbc31f89350d2a0adc3c3882d02d639c4034815108be057c5528bc70c85049e07b8d5515b6067c6a0816718de00145708ae502222e4c05e81690ffa03242598b5f10aa36041e5848115b20edc5d881d70e5e24d434a82b700fa1e1c416816b1ce2049c55288ed0fc627ac2f386d90dba1d343aa865f0a8207e41e141279b0231bc1a28d41018205a422b8b4b0ba2396c361839b1b0231bc1a28d41018200040b4845716963b7472d8ae11d362b6c088800513c2070c0cc812d1c12117c09381090b3604ca0b5cadb000a1a2c087806113ba0b6c3cc40f79b02059c637834515b6067c6a080c100022b84572811102d2115c5a58d550ffa17242e28b5f1cb6215474d8adf1c4203dc0a783cb0902156418e805915b200a41c1872f02c600343c0827d154a191c02581c301722c7c43a8e09117e06ac2fc84a3163505a612f847c82472b6c088800513ba211434588990245059e56d8ae510aa044435388390de105965f78adc82c72b6c002824511b6068a023c047123900060008ae481b33bac76e8e1f15be39c472d86470012112470580d90385057e00f801b05f6142a0aec67d01f90216035808481cf01ac07340ab80d602aa030c06b00c1056603581c682a701ac4b6413380d604ca008c06b002101d60358074804f01ac013407380d601ca094c06b0251037e03580de802f01ac00b400580d60012093c06b024d054603584f2827f01ac0af406980d601a209dc06b0615))) (q (ReplayFast.packedGroup 6 0xc2578008802739e44f48877065a04da006c0650475002600185ad00062474023852f02c21f9c02d86d10002000c00384a500b605843b085cf00be061c2ad849f01060cc41de84bd098225ac28f895717f90016000810d00a9000600380011cb600a2000c055002a00cc02080131b02009c68382d9002e028c03d800d000a2edc5a580ed03863bac56c872f000203742198e0915ca39c476e8683001206640d8803d00aa214c03e40278006016c57281610ec206d200bc47d000e00fc0198041002a00f4000857b002636040068e0919ea249406085d5060e1b540148e5b15ca0014683802b0d0603b40138017000e00fc0208015006600f4000857b002636040068e0919ea249406085d5060e1b540028ae51a0e00ac07680270052396c341802d0006341c56c8cf500262b9400281a50196227c242809f174500b6435854d17d62fa403c81c2802f005c0d8402b808224940608d811696014c3df8bb7190621ac01b81a50165009e020803d000e00cc01f801500060014738800d0052396c4118e7915ca2d7c2e480010af6004c6c08e0919ea249406085d5060e1b5429e8173056e171402d8edd0d0603b404889e113d2127c47e808b0da221dc011886f0ece20d400c8ba6802f1be45f58be900f2070a009c5cf15c900360018ae5005e2b640b0853b00190006001800115ca2b740178ad902c201da006c00d03760142008c5cf15c900161c08ae5007e010400a80550066017472d8d810026341c16c800500ae01ec0088bb71696191c0258ad9038602e405f882302be003e00185c909460d0c02d849f11fa064c3d0800d0da2033400788590089001609c8055007a000c01f8033000201040038013004e0fdc1f8849f0502020c68385db05b200442e28d81021e17242da845f15ba38242bd8307103e1b54215801705662d2c3df800502e6037a013c0030502025c5284013800617140b0849f030e156c02d85c9071e16b405f84af134e20243cd804707ee10140a6805f0a5e2942008c47d0082000c0038055007a016c6c0810f15b2341c01580a30c0e1cbc0d8854d004e00140888013005a0adc429803503ae02fc24f8173002202ac1548353105a212407d80990efe2b7410383ef009100ae02a8003000e010456c8d0700b601746c0810f19ea04f415b8173124a01a40d880050222214c0438011055212cc07d802b12820182034c055000e000c6838ad9021e097c02b86f918de019440d88650b3607c2030c54d034a2efa02bc057007901765728001017e0ae202bc0a3015d015600080bf15c20ae45724035822224d2018c03d10b200ec08d402f8006016c25187a10006128c2e2805b0686061408385c9001a1b443f3854f005e016401880030b9e128c02d81850da20d0c3f3800d005e00d4046845f10b20b3408988d2806301540228485013e09542a3800b062a033c0188af0808b000c2a785c5090a015405d804502e2302a02ac003013e1214018806c80a7010440c80c102322edc5a585cf1b01013e01e8925068a26ac67a4049807a00cc44c88b11765010e24c800280833504003c033000d00fe0198e1e807b2b7c019403b8126292a019c00315ca0122014c16d000500560008e9a801b000c02d888a8017000c2d0828280072b942e7800315b62b94000800b069e00341e38b9f15b200545ea8ae0802b044404e808f16cd003656d80150222001409a400b80660054001800d15b60444002813503ca00ec0148ad900162d9a01dc033002a2b6c0888005026a07940208ae50006000456e8b9f008612ea019c03315b22e7a014c111000a04d41e38ae50a8a069c014811d00ea166c01e403380822b6c00a803b02220014000845f15760f1c09a400b807e000422f8adb10a6010415b801515ca000c08882410d56002c02180328077010400a8ae50006000456e804315be2b740018117002a2b6c57280010222001401d815b00e62b8422e83b10b69010e05f848507aa0ae4570810d0ce20172020cb5f15c900ee56d885315ba00540018111000a1b9c3d487190206068c01d83b30da61b24410403b8d9a1b5c41340298966156c2fe4015802a11f456c401580062b6c088885315ca00541a781ad117d005656f80150c7e11f40068173056e000c56d8ae50a7a214c0008111000a127c014800315b62b944298111037a1b3a014c9e7015a035c07289050bfa2b7402080ef0aba045c027805500521214446402995c2041405b809b01860ca4181842903d609142a380e2802b003467a8925000e350406082b7002a2b6c57280011b023554641811916ee115c03d87fd031e03a400b845f13ce03fc1a181af00e1005e70f8b81017e2b7c5728e9b15ba38242bd88750cfa03f40e180b9104612144468e5a8007000c00acd0708f9000e000800315c22b9405f82b880072b940018adb0041000e56d8005022204742598ae5001a005405f80171cb6000a010c005022204740408135018619c4503847d15b21cec05f802707f2064407380eb0c4d005e0b9853d056e1174044859707ba029408080a701f624dc11d4003801a0054572853d056e355467a89250086360463782e70afe115c5a5832500023a6c23e849f15b21e5436180030c02015c2ac8add1c122b7c70f84b5084615ec43a815d163e02e40e1400395ca127c00a81730a7a0adc05f802915b6) (q (ReplayFast.packedGroup 4 0x13bc40f855d0aae06243f58485013e04545b0805904f20fca002c0030002016c24f80271716008a000c03d0006016c0048ad9000a0adc0b9853d001a18fc42c8001155e241401c80c5037a1e840a286050d221a4c2d684f68003000c000800500b616b424f802700c60c6c267800700060adc0b98065082208ea006c003000a05cc15b8485004a00040038003000a05cc15b805b0b5a127c01380630636133c208800c800b001c01f8005002a00cc020803d000201540148e5b00122b64303872f002e15ec68385db05b23bac05f800f1c12013c30e8a5b176e1ae436a8013021e17a408f80111b022d2c0d8868300ce208c05c89e9065a054c1cb81a10d321dfc42c80310e6a00ec03f812a80270154000800915b202fc0078eeb005a173c0108007007a010c0018041006600fc00a853d0012005c24f85cf1b0217f42ab8e710af6341c2ed8e0905b22edc35c86d50052396c0b985c51aae1ff438880ed0d0600ac00c801d174e06c43b388230122004a016c00300b617e43d0831b000616b4517402b8086010401f8033000e005402a803d1a0e0b645db8d570ffa1c44341857b0bb6382435c86d501da39c42fe855d0b9e36040d88823012239e44f4832d02a6013443b877f14be25d2013c00311fa1b4200bcadd00122b6405f800e8013) (ReplayFast.packedGroup 1 0x2b9424f800300022f7c01e8003000a0004005801f0036171456c872f017e16b42a3831509e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000440000000000800000000000000080000a00880000000202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000440000000000800000000000000080000a00880000000202000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000440000000000800000000000000080000a00880000000202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 87, 91, 101, 103, 123, 187, 230, 234, 250] 0x4000440000000000800000000000000080000a00880000000202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
