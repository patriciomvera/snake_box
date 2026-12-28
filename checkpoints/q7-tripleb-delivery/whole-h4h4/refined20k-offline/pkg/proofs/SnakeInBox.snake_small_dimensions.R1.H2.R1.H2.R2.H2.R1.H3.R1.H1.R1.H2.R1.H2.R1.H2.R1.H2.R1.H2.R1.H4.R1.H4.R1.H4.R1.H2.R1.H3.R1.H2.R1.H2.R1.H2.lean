import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4768d1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac32863)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6588f)) (.fork (leaf 0xe61ac32863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc0d7a2f2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1151dd)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122814)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b616c2984b) (leaf 0x128820))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c841) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b435865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622bc568ab)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xea1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22e44c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc7d8830e)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0xfe17c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a224447889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021c434851) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021e42c839) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021fc3783f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646a899)) (.fork (leaf 0x1d61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31843) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19e2bc4888f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc35867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c23827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1742d84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13224444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c678c7)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1b432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021842c821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x87)) (.fork (leaf 0x1a626c49883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac678af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e440879)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc2d7e23c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba35469855)) (.fork (leaf 0xde1a433847) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc21742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1a432825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a232462889)) (.fork (leaf 0x1021842f821) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc60881)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61d439853) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb9d6c236)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd219c32849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd9dac248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2022043f861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x1b22644b889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c48821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021e43a869) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4781f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcdd94242)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d633c6584b)) (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1ec3583b) (leaf 0x144681286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21842c857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x104a07) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e80c)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc217c2d81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43582d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac578ab)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x420740c815)) (.fork (leaf 0x17627c4d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb8d6a236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21a433865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda19426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd8daa248)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e638c59873)) (.fork (leaf 0x2022043f87d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x1422644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742d81d) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac678cb)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xea19422825) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc39867) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x4f01e)) (.fork (leaf 0x16a2644a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1ec3983b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a859)) (.fork (leaf 0xde1ac2582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc4087f)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xba16c2a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x85)) (.fork (leaf 0x1a625c49883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b452825) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043e879) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c578a7)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234467851)) (.fork (leaf 0xea19431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xea1cc32855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc758723e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x10d1c7)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb6d66234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1161ed)) (.fork (leaf 0x1021e43a839) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x124818)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1da1b43284d) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xced96242)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x79072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432829) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023c4778d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12689c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61b435863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xea1cc32863)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc157b2f4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc217c2d857) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15626c45883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122894)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438841) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101d1)) (.fork (leaf 0xda1a432845) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc8589310)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0x10aa13) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16228448889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c434831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba15426845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd85a9248)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0xf61ac3184b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x13225c4a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce1bc33827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xba16c2681d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c678cb)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469853)) (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f89b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x10218428821) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4e01c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f44087d)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2781f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2444788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21742d81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1d434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e859) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c32829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac738af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12581a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043f841) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc578a7)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467851)) (.fork (leaf 0xda19431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d439835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xbe15c2781f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6565234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021e43a859) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd65a5348)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c631c61883)) (.fork (leaf 0xba1542681d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1942682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xce595242)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21642b849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021f43d875) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c440871)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11e88c)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xc217c2b84f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2444688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e636c69853)) (.fork (leaf 0xee1bc34867) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd95ab248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043f879) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c4f89b)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x1722644b889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5563234)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43284d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca19422825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf21dc39857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcd593242)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5602c)) (.fork (leaf 0x1aa2644a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235464859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2bc4f88f)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe17c2d857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xd219c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1be35c678c7)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738a9)) (.fork (leaf 0xea1942a835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7)) (.fork (leaf 0x16626c49883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1b22844c889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce38c638a7)) (.fork (leaf 0xea1cc32835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc758730c)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101c7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x110a1f)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x116a2b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133836))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e434839) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10e1dd)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2fc4f897) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcf597242)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd219c32863)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdedb624c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2924544450d83d60a02282c71713a1140e3af8b210ec11356429888689a707642cf858e89a3137457684de896722ec4a48932896329e43cf8a4d0f891276461825a89370ac42f1448f85760a2a239c3210636095a049c0930cfa29ea238c4bb098602bc274825e883f0cb420f446f84e21e6c37186e088db04fc26b446b852e077c143446984e21b8c38e86e088cf074c145446585162b64142446387fa0fe412f4457801227cc5228a6688ab20244058a88889f29cc047829701a1111e4c1898504b511162ff81f102f60a0221fc87913d2221a21bc4790b2510c624585c50b0d10b64a1894b151110a647f8428876b24e449b8a8887670ecc1da82568853240c1304423936a1d8a20fc32504ad106e3b48b1d0ec5105607880f304bd104653c85c7014208b2203cadb0f610fee2e3858687ef161c1fac3af075a095a1eeca79046e2b0c119430f861e10cc539421b94f6236c10d88de87b30e8c1d082568627229418943d786ee0df412f43d59dda3bf2179c2f31aad0f4e1798d5487770bcc6a943b985e63542163c2c718d90ede1638c6a87630b1c63443ab858e319a1d4c2c718c90b461688c5e873f0b4462e439b85a2316a1bfc2d118b10dce1688c5685ab0b54620436385aa30fa1b0c2d518790d7616a8c3a86b70b5461c42e785ce2f9a1acc2e717c90d5e1738be286ab0b9c5f042d385a62f2216cc2d917710d1616c8bb685b70b6c5d542cf85b62ea2165cb9b05960b3c5c6434385962e2219eca7110b50cee536884480af29bc02b430f8cfa0c3a19cc92d166624c219bca7501460c5e22d80e4862b22ec189c94912550c463b48b130ecd0c3e539803f01990c361d4825686171bc43b34309800e20243f28832860f099c33c88b10ce50c160738a7485e7352c0008d4c805329d4072802901d10b764c3898904b50b5e1a4804306a1029e34880a714f10b5661a8271186d0b466298c5502831bf40a08a78859b310c55d8c44859331bc638816b82d61c6453b42c798c209e4631400b97d6002c16f82e7183a0b1c5ec8be717ee002c60f8bfd180d0b1e6078c0d179e2ac45e8400b85e60c141738be905be2f6c16e8bcd05b22efc16b82c9059a0b4416a82c700163bec77c8b4e8017002c5ae42c7858e2daa16ac2d516e90b461688b82859b0b345c942c985922e8a16bc2d717610c165f58bfa85e72ff460542cb85962ddc1328b7885970b2c5bd42e797ba09d45ef42df85a60b745e542d385be0b9c16982cf05962e745cf8b9717162e345c38b7b033e2de2173c2db17590b7e16c8bba85bb0b7416d82d7175d0b7616c8bbc85b72e940018ba685b32ecc1338bb485af0b241698ba085930b341648b90859b0b441668b8085a30b541688b7285ab0b5416b8ef91dee2d3216bc00b16b50b561638b6885a70b241678b8e85930b341648b7e859b0b441668b7085a30b441698ef71dea2d2a169c00b16b10b461638b66859f0b241658b7c85930b341648b6e859b0b341678ef51de62d22167c00b16ad0b361638b6485970b245b682cb059a3bc47778b44859b002c5a942cb858e2d82164c2c905963bcc7788b468597002c5aa42c996c60b1e5378b5e801729ac5a8400980122c3400542c580122c2c00542b180122c2400542af80122c1c005428f80122bf4005400780122b840054005800a2a640034279800a2a5c0034275800a2a540034003800a2a4c003400180022a44001427180022a3c001426780022a34001426580022a2c001426194e229b4542425f94de29ac541425b94da29c4540425794d629bc53f4255801629a4004425394b2002a128ca030015091e4b3800a845321b4003421b90d6001a109c869000d08464338006840f218c00342059076000a101c70b000d07f6382800683f71c0c00341f78dbe000a0fac6a1000d073e34f8006839b1a5c00341c78d2a001a0e1c66b000507063338006836b199400341b18cc2001a0d7c65f000d068e31f8002833f18f4001419d800e18ec0024199800e18e40024189800e18dc0024185800e18d40024183800e18cc0024157800e18c40024155800618bc0004153800618b40004151800618ac000414f800618a4000414d8006189c000414b8006189400041498012186c00541478012186400541458012185c00541438012185400541158c120022089c5e1001104462ee8008821f158c004410d88ce002207fc317000903ee18a800481c70c4c00240e1861e001206fc30d0009036e185800481b30c2400240cb860e0012063c305000902fe16f800081770b3c00440b9859a002205bc2cb001102d616480088167055400240b182a20012057c14f000902b60a580048157052400240a9828e0012043c145000902060a1800480ff045400040798222000203bc10f000101d6086800080e702ec0024071816e0012036c0b5000901ae059800480d302c40024067815e0012032c0ad0009018e054800480c301d4000405f80e6000202ec0710001016e036800480a701ac002404b80d20012021c067000900ae03180048053017c002402780ba0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1f2c53c47c38f8e29e2003c00710651d463a88a76877f0efc53d47c1800220f23dfc2af1409182e1588a5a858b0b1430540d181a229ca3dec2750d451eee4708a7a8f73237453d4457929e115a3dbc00105c11ed646f8a7a88eb09c408b43bd877a29ea1e0c3c114f50f0e1e18a7a878f0f1c53d428f851e11d21e2c3c514f51c3e13c870e8f67099c03d40d581aa29ca066c0cd14e5033e0678a7281a7034c53947ad84ca00b218cc005063115961578564832b065453b47ab831e29da037c00300dd062e0c58a768f53064453b4193832629da370c2710dc108c61188a78846708cc53c422f845e29e211ac23514f11d3e3a78a768e931d2453b46c7858a2992362c00914cd03960728a748ce7099c33946c38d8629d2279c6c514e913be3638a7486c30024309435789de13cc54342db86c20d5c6158c2d184630845fe8a7301f230346098c0117d60b6a1abc35717fa30045f582da8f4f074c3d1c2b5051906360c68a768f43173c09f82d28ed329d4161804d01c91d86651877519491d7624282568bf300242fc861281d303a453a430b8eda0c2a3acc41b03fa1dc4130475792162444544474d80a6097a34dc69b173116862d08ec08e97168475f435786ae3062340c681178919ae3358bd28e8f277c4e6473b8076016c1a5432b864e0cac4f889c48e6f29e405182c30459144e4e989d70a2515661108abd0449151e2ac8547150d1cd667a87db19ed1cce70589051c191c8e67a87dd19ed037e1a480df06951c7e3c181d104c2001412f47199a620ae4697470d9a06341467a8cf719d22b74670470b921a2a22384c7c514f11c1e0668a728e0b0c042704703827e137a380c351153a0d3237fca79046a08b426f80650c591bf64ea86628de7180414646f1827a206453c46ed945e28cc53d82ef09751b964f8862f13891b7e17785af09751b7648088fd15111b6e17584e9097d1b5e53980d5153a034236aca790146173c116428982d20a5414446cb8aae057c28f42c18e3a1c8c12d42b985720b0453c882d14e91b2614c82828d830a6414186a183e607c412b469f8d1e1b0a34ec6fb0ebd19160b482828c7f04ac10f42df8e621ccc12d42d5890214a425d42d38aba18fa168c2650c8902fe396872704b501fe03f80bf04ad0b3645888ad04b503b653a8305155e03b2163c92f166e24aa005c2cd0d3a0b1c16882d918a20b540058beb05a62fcc5fe8c0480172ff416f8c071836002c619469d859231ea166cc8f191a1a7463e82cd18fd1a7616c8c4d073e0edc1b1c2c918f10b661b1869d06ae306c16c82df18111a766188357182e30346078c2f18462ad4610435785b22ff460242db85962fba16cc2cb05a62fd2165c3570d3a1a7c16c82db0d360b2a34fc681178d1a763358bd48d372e5432d8b968d3334f40038d3e8d2f35dc0028d788d2b361443f8d868d271a4c53a8e3d08be38ea349ce3b12ba38f2348ce930a7a3a522d0cebd0b423aea1accedd058a3b7a173cee500123b9a16fc2d317f20b9c33582df17b10b4e1ac86910d020b4a348c66b17ad1a065e08a7301222f0a33ecd6b060635a233bc08914e508b61168a788ce3127412d886f125519be23b84708cdb29e437d88190f9919ae5e780a517a112c653c86fb103212c2334c26104ea097a199c2fb06660b82333c6f10ec91996000832305ca0b82331c9cd166a271a330c9d51395197e0a080a50f8208b232ec76303fa0704130464b91b229ea0fec75f03fa1d8a324c38f070a097a122ca79046a08b404d825f0492091454346479c1638341ff891314f5190e0e8818a861b0e941864237846e29e2320c9c7164a273a06cc3e901b20fba31fc30109ad18f653b81690a62063a31dc97512ee096a31cc1d503ae095a31bc35105ae130c25d80fb015e097a31ac5230a5a2a1a319c801100a29cc53b803d019d18c620a825f0072035a317c87110ee096a316c4e909d6097a315c499092e095a0e3ca750d8e071c361462987ae0d2a313c283051a2b7c3fd462591b629ea311c59d0902164a310c22d046602a430fc23f04bd187604780cc8c3727dc3af4619921e2454130447f88fe271210fc21f154e088a30bc4eb024a12fa30ac4eb024a130219dca7b0436236c178833a8c230aec0ad84648c1f1cfc0c88ac7031515b62b685690501183617c84e90c13138456084da8b070e542c14607928a253c544451b8b8e146a2fdc8c50d5e24aa24ec8c5093900be0178a728be71d9c58787648bdf26044bf825a8bdb32a465f424399ea090c67b40eb81d629d22f5c8e314f5144e51f85128bcf29d415d80ec8bc71b9437045e19d4a0abc75345df95ae0a0a2eeca75056a03b2286c2b30a190ffe70583ff1c19176e0768a748bb32094414830481cf0e542c540a794ea2ab407340a5814a029c53a45d79bbe37ca2eace47051e39222e9c9f113a116c676385b08b97167c2c545c995ee163a2dfc7cf14f116f642882608a2f145c76845b18a2e3b3a2b0c56114f516b638886f708dd16ae5228a3b1511158e23c85628b53164456a85868b4f29144118a668b4b1c844e645838b3a162a2bac7930dc1158e2e284d28ac30f0c57383c48aa327c44e445438e26203c29cc76f0ecd14be3b787731511149673c84ed1cf514764488b13111d146e0ec85928a2f3b2c1588ecc8a2b1e9c3d2825a8a27)) (q (ReplayFast.packedGroup 6 0x6be0d7876692f71f4c4bd499f8cb229d2049c093019904166118c21020a042c12f49938dc2096a4c8c2ff0c11262e4c58a74838b07142b2498b857603924bdc7d9151125e67018e1680fb01f43d9465d830a055c0d8865c912305d4140484f909e22424b8c9d313ae2a224b4c2c1138d259e42c89e9112125964f786c492c713945434611853218424b0c7d704c10af615e8a8692bf0ad453a47158e221c5412d495d99a633a24adc959165e19444f8888c92b319444f8888a928f213c130494189ca152426f493f85022b1c143493d94f21bbc3ea87c892531c5c39786c914ed249e14982a9050d249653c85cf027e1cda44eca75056a039244dc89d11362a22474c8e914f1248e298803d069124864f686c4923f07ac45a491d9002246e38987fa922329dc3d58ab90329242e53d82ed07f20f1a482ca7701be23043d5430d82f605f418649018e521c9412d416582ca095a47fc0a501461b0a47ec451084d23e6159828c8b57221c44582070cb907d620d87730ede16aa0e7c1cf03ea001a47ac47d08f6095a479c72b11e327c44e248ef86962b941a745e38e36178a476c8010e421fea474c6830fae239e2df8b1f0f891d764b7875c91cb0a8c54348e3935626b4130403b94ee06ec01d818e91c31c844ea89d08ebb21043f6448389061d7230eca730542187246fc2e30f6d23763fd81eb103629e246dc5c70b0e23660f781ed04ad235e53982a10106033246ac1b70376118a469c13908e92336249849104ad232653b853b0252231e0c58ac5031923060db81bb04bd22fe04783be916f0bbc29d8348916b0acc14c815b05191bf639086fc914729dc150811d0319223e01981790f5922263528672910325e44bd825a90f3214c3e0487790fa24aa21ec93b087a29ea436ca7301aa2aa4067486b8b9e04f426b486981160342433cde71c0121966f38dfa90c737046eb48619b2e36aa1cdcd971b610d561aa839a90bf33ec687474b99f6345234cc3a919c91a5e6678ce48d2b333c675438f871e32fa164c2c919351a4e6418c9a8d230b2464a468199063252334c6050d3233f2302c3a90d2e339a1d4c3a90d2a33421d4c38f0d2233021c7c373075232aa1b9c2c906e6325a164c35b05923212016c00f001a0994027847300590e161c78899113e0e1433445758e4a25c413886f70dce15d21eaca5f10bd0d0e52f88a280b3181402c42cb8596304c1a1868118510d6e165835b07aa30522d0c6930b4117862f0874a90bb1a4c3a5485b9cea3a12428ce771d05212e73a8e82908b3974734483d9c560f4a41dce071c3920e67048e1a906f381c70d48359bbe37d2419cdb91b9920c66dc8dce905b0ee46d142f39a360bca414cd1d05e5208e6798d06902b33c4683481199e634221dbccc719b5002e0058cb6873f002c65a42cb873e0b2c5f8439f97da300a173ced505cd0d8e76a8ed885b30b6464f434585b23272005c2d90016328216dc345190d0b664088363076e0e7c16d82d9189d20461a28c8a90130d1464442e79dae0b9a28bcec90a2d168675c85a08e973adc2d047199d6a1d2a34dceb30e95178674885e08d273a3c2f0467d9d1619f2335ce890cd50f4e71c83d2877738dc1dd45d59c6a17543498e408bab175472643b99ace0ee21d8cd6507610eae6b183aa8737357c1cd42f39a5a0bca1bfcd2b06fd0d76694835c86ab34941aa469999c61a5e6668695997a1a4665383a999260dce1648c8086b7309c1a142c98d020b241d48373188e30941ad42c9859231ca340cc1107ab2fb45ff42cf970e0b3a1accb85059d0b9e1ea82e706b23b8a173c2e71dd50f561ea868106b23b82340c2e71dd117862f08ea30d223a6a2f0c5e11d5919f633e8ea10d223a6233ec5e11d5519ae3358e9f0d223a5a335c5e11d510f4e1e986931c890f4e2ea8e5087770eec3498e428777175472743b987720eec33e8d7487771a5c6c143b98d2a36421d8c3b1077219f46b943b98d2e36021d8c6951b1d0eae1d583b10cfa35c21d8c6971afd0eae34a8d8c87370e6c1d5867d1add0eae34b8d7c87371a546c542f385e60e6c38c8d3a87371a646a4437f87a60dfc38c8d3886ff1a646a3435d87760d7438c8d3686bb1a646a2435587720d5438c8d3486ab1a646a14345868a0ec416d8c4b07350d161648c7686870d0c1d5837f06ba31221a1c2c918e90b3e1aa866b0d020d1416783430d35201e01f8a72900b25ec373879b0dc11fde7188e2f0fee38bc21e8e308fef24ec53d445f92ba117c53a46218c4229e21fbc5c307ed1fc62e383f6822f09c40b88139022d1c2e7058e0d0c8e1c2a3f6c00110de215441e47e982d21b22333c76d0ccd01ee133808300f51c162e187048667000419947e584e211f408f81168fbb099c04e807a8ddb28b4376461b809a196c30d4591872a16742c18ad90b21190e53b803b0c85178e13885e28fa3099c050807a85c30004172847b05c11c7e138816f0276045a004c00914cd169e00485a68c27274c4ef89ca865f0c9c197831488cf0a5c23345f78ef6072c6118c210da61c7c0828a7288a7154c00484530bee184a3e7c3f3155e0fb23e6c92d162e24ca0c8c28315920a1a0c7ca77031e2adc0c846a38cf609d43f489110d451f2e2c88ad90b15029e05380ea8b5b26142d640bd84ea02f23e4c7cd14f11f1e3e48a788f8b) (q (ReplayFast.packedGroup 6 0x2e362c48af90b1d2e2e4a88b898cb2222a5c3c6b10d5e17ba427c949109d2e1653a89510d852a7e3988981138910fe42c843e832b29dc0ca8a9f03252e0e3e28b1b0f8d2e06275813713e92dfe53a82b501d12df60b1816704ad03460688a7296f727ac084c0bf1389040e4b18103021218b25bcc0e304bd2dde53c8cdf0e6a33a467f4b758b5e023c113435b94e62ff41ad4b7385d623025b8c2dd10f61f024d5c4151355187e11e861e96df168c2c940db89ae036c26f4b6d8eda1bbc3b34b6b852e29ca45cc8b9117a096a3f1c8bd0d1a19ca391ccf519ee1c8c3f18a8887430e84171831b05f92d860be800d065a00cc5b04b6980660d225b3c0f501ee0d5c20a45218a4e14825b2c0c50192037c20a470d9a0a1c3466f8ce896c70e542e3862296c31eb412b4b5f88be2544014435986b21f8413047e799ea1f9c67b4b5d94ee0a643d54b5b881a126a314c5290c511ece04f87b296b310e4543473b81be1cec12f4adf95be3992571cae307852d5e09e89f496ab153c26b4b538a9e137a5a8c6b10d5e096a574ca4f14410fbe1f78ae907d92aa653d83c715520f025a7c43d12592d3602480a69697028c53a4091812229ca5a4ca770a622cea5a3c797145e28825a2c79f149a288259fc0030812097a59dc03d031918a618f862896730bc416a4b358276135a599c03915052cc605280a309612cbe090821c96530bbc31b4b2790ae1f02338c315129221d43384b1f961a2c7a556ca79046a2ab41184b2585420872590c12109752c7e53980390876034a58bc2b910322c5c53c4b1d8072097a58cc49d14412c5e051822c96271c4c3a74b1192da292c5104b0d8d5a270c5394b0b8d621272584cb010052036412f4b079b4e371c6c98860960329d4078809901d12bf60668069019d07466518ca50396074412f4afb88b62bde05183e895eb063405687aa95e3050437d84da95db03d407b8a8682630464098847491bf0e4c17f88de952f207c48e4a7190e6104a537c4e905d612e241eca77025200d40b3818c86b70b2c1ad8a4718190d3e1a38af1069d0ef653d883d077929b653d808f152e16bc41ecaf5077d1a462d183be88272544356892a871f10f422f8413126509e613c8260859f29c46488a73059e2ff434885ed14c20e3a2d0ca6f0b411fde3fb883c8cd729bc33545d58fee1752404ca7110110d564d28354875726941d5466994e229b43348d14876326941d8482d934a20b21a2ca7106890b6e53882da859329b453882c885b329c416c469994e229b434c460594e229b43024aeb94da29c43484ae794da29c43348d0e94fb29c4536838e86e729c4536837286b729c4536835a859729c453682ca875329c453683a919d50ede00583b690bb29bc42e45e194de178233eca6f0cf9211653e884487771fdc1dd43d38fee38b41e94ae194fa396256fca7d1cb52b6e09e847495af0ad42334ad58a0e14f44e44ad38d4e23144954ac985fe0fa2563c16f02e6095a562c17b02fa095a3f5c2431a051f9e3f587e704c12b0653a845b01d20c1404f804f04ad2afe53b829902d2063255dc81f0e561fea068c0d31536034255bca77007a0a844644ab59b760e146de4ab3806623ba558c65913ee221a553c2b9103229e40ec83dc84bb33d412e8cf6954b0df401c834e95330c8c1948256952f29ec04785af0779064614b8190952b058c3644a9394f2293437d87c89103220412d8a9190822652547c2b5050d2a365368a7106e61d842f6434b86962a2e1bc837b150d2a1604780910c492a0e53980cf154e034a112c089047e0892540c12915011876539803d08761872540c03d0a76065a535c2b305150e7e3e18b270e11002e538839f1502324453f8a6b00152a061a2800a94ff06fc63e4a7d9ca6125472a4a71988604ac6224a6f93e23a72536c2cf14e529ae16d82d894d31a9c344867294cf05a4532c54d0a3d298e4a88a1c94c31d8463f4a5f8602153426b403194ee00c42958a5d825206324ffc045005e1eb22afc55f0a9e2722221c443084d242e4ff890b04bd296e526897d1441296612d80bf05a31aac32982d094a30be41fc87ce948f308c07c8c20946710bc2134a318d4e1aac12d4a2984b617bc37c8468944b25cc5104a1f93e2221a114c0310f59068e0d1819f0d85084e11482130f7128764f88659017e16aa50dc54f0a3d28664f88659110d0bf617e87b6812b18b4268407d812a01f2368c5950b251b3e36886cf1511285e3b686ef062128362e285928a431484543489185662242004ca47001128263b68260940b1dbc3b14a0386520c8c0f4483f907e1f023efc13509d613421acccf50fbe33da165cbfd05950b3e1ac803f059d28066cd8dae8f0f328c3c38ca493ff29ec04583fd0ac106fe65181bf194927f6705840f1c1927e653b825f118200dc48849f589b62bac26f49f39cc239ba4efca75014603924eec0890c5906be34e86fb035d1e0e65187831949276e6658cd2840729e437787c904061d9a4ecc1290439272e2cf8592938703cc53a47e199ea1f8467b46199c16186470649c1820e097a004c9ed001126e617f84d6935b0ab415f89628b7716ec27384da83d3079c0f4825683bb076c0ee82569357025c05e49a791162cbc446477b99461dec65249a59ab20bc46ad496389ce258a4d1c29b05262a1a4d0c415019d) (ReplayFast.packedGroup 6 0x61447189b10a52311a628c5c70b0505b621d8b6882cb05b40b24c4f90be0d52626c25f007218a2625c2ef0b3a130a199c481075a0b941994c4984ae0fd43e84c478b3a0bbc24084c2849733d41258cf6988b167c1114c43856a05a414c85ff0519089609482a1044930ae21d8c2a988304943d44c3f97d629d46078a4706e522e612d88b90f81045e0908116987b2ecc4e242378c3e08da1adcbeb06b530ee66a8ce917c930e616687cc97ab028c5ea4c378f0236ca61ac0a107d130ce24085fd074e272a618cb030b1930be3c9879504b52cde24089688c9729ec3258b370f7114760ba88f8870b0e1428e4add8c022b7259ac8cd06022cd2322c29503be1912013c02b004e0d32616ca73185e03cc6168414985f2a0c01c862d1852097a616c62d185130ae53d82ef14d930a617586db157a130a13cc409121e09e2176c25f05da11c257bc5cf15ed2bee18085cf15f5309e6dd86491b7930961ae8cff1a25307e6dd86651b7930564f88aff138a1cbc320853d182930762c2857d0505306e1c98256914328c45ca488d9142223260cc07104bd305e5398a8301aa10f45424c1594ee0a54539803d02520632029c05301d5304e08f84ba98230efc03683c6877304f43f2435d87720d721aac3b906a90dfe1dc837e90530ee441442f387720bca605ca7315ea2682604ca7b145e189213cc27904bd301e21e88730f9a29cc4578c05887629ea601c04d0f59300618087050156135a2d5c9510b552ffe0ef8297050522462ff889097f70fd42c54bf994f2209437d8683073d2fde53a80a316fd04264f8810895d322ec57443f387e6019c1f44bf5852a23e25f9c15502a219645e246e792ee1b9a03dc1e5075e027c03d4bf1824e13ac2604bef8e6637da4edcd030e1a1cd44ed4bed93fa1864001862c97d3167c2e183a703be164a4c6c53d131a125425d4be7887a10cc21d892d115e29ea5d4c65117511e2665187891949227e6dd889f1b792f961218cfe8b37166c1624be38cf628225f0c8750cae221a266c4cd1cd92f7e32887710ec519c60a6814b0d6219c25eec00504c12f6e3cb8a9680d301a45cd4bd994f20ad411980a904592f5e16a8529015f02bc26149ab811226aa34ec6530d392f5615a822c8c43025c3104b55827e2d525e9c24104762a1a5e8c09704412dae43e8b6a860f1e74183495b94f208f409b8aac8f371e6c3ce825a8e1f1ba43ea876d0e1d197632e895a979f29cc14b8bcd94e603c45cd4b5988822d6252dc79114b512ce43984b2979728ac5124b6b8d562aaa567c87306250ee669082a51a3d0b661dc82d90db2326216cc2d919611b666518ca5159e32421cccdd31ba20e644598a7a8da71b4c36c826088db1714236470794e610ec01e8706837b06f40dc8a869647004c00788cd0b8a04f426d406380d22dac03180bc95ff273c59189c489b329d4228802885a70b4c2ae830115fe13622efc6a1173e11d20dfcc7f0d2629dc6568caf037e324434042858bbe0a123daca7b12761ed25e4ca530d892f1e5268791145a28925e2c0bf0ebd2f0e32c869c91f3074c47c4bc193e214125dfc29705052ef61cc88af14f52b7614b82828d3b209434e4aab91762534495425999ea096467b43c594f60f1455583c692d3167c5c6482393aa25a2408c823102233d467b8ced19c22b7466f4a6b852e077c14649a583d62a3a422c17514d51aa635286a905b91c7e27484eb0c5a10545cd463582421c7a1e9cc0d17d60b2a1a5c63506950eae1e9884486bb0d741d54345868a32c21dcc2d919650ec61d889a50772369246ec3b11b411e061d88d9e8efb0ffc53d86190f021df438542a5854a29ca440ca2b11011e663cc8721100223725d6c63b17590bf600a82fc9727054c5c94bbb829e052c43e8b7a83bb0a5c0ee8286975722bc5a34ba382a62eaa45fc8a9174516be53d85af117d2ce64208b3895030a8454049298e5624a2514c5290a7614f453b87210cc5247e300891e91131e5433c8888911f0cb444747038b8a1c0a4aac15514510e8624883a091bf0c9424688de8ccb2264324889f04f100264aa800888f711ec1d282ff0cc92ee63c986e30e361b823aec8ad0eb91a4e404869290d321a45394bb794ea025c07447e38f1e1f8a5d3cba714f12ed615c82b5073f0e7c53c4bb390fa21ec12d4bb18a6e14cc54343bb9c4e0eea5d7c6590ebd014602887ac975b096c05f86f50f1a1b9a17ec8cd05f92e964548ba48dcf1b9c3704bab829e229c42b8b9297531dc43b24ba7856a0f72363ca370d8d2e9616e8ba28e9312f4261812b0a7a1d22506c1eb14192e8e517879115d12e86514825a973f121c2448256973b2e7453a47e38cf21f8a5cec04d0bcd28a60a8814d0f1a28a2550ca7501d22a8407547f78fee21121c4c389071a2a1a551c37314fa17b40df8c90844329d40748aa30bb5018e031806504412e6e53980890dad2e664b589e911c12b8670985d595c2388c2ea4b6b80da01cc110406980d201c411046218042006453c82b50c4128263b88a088cef206c3fd457b8ad215ec33b8b99052e29ca33bc67700e22dac1104b998cee1b5a4d5c021003e006430f89aa972f008400f810514e52e56439895112550e366dd838d1b792e4e31d88410f810e266de83891b752bce6dd8af31b792e3e4598b8e97230b1c5c7c39514f5)))) (q (q (ReplayFast.packedGroup 6 0x254450c4bf3904a2fca2fbc5ed0bee32923a8c45b0ea132fe43e887b175932f632887649573130c55c84bc997724dc4a289328c4b16cc2ce8624995b0aec1464cab8e6a33822fbcc7f0bee29da369c0050da5315e63b8a7491b732f453a407f874e315c46d81ef00fd325e0f58601186131de05182c301c92f965f28a7880bf017c0664b0390e62c5a14fc873162d06e60dc829e913f113418e8cbe897f0a4414644b9897e2c0c25c48979b7636f444f889698cf02fc631c855156116de2db858a960f29dc14c8c2c95e7323c5798b0697d318045f44c458a12090c67f4c35992e29d25f9c6f517e5103623c8c5a880b382c7068405081a2a1a043c08713e930b653b803d18cd041e0838102983f14f455e45f78bda2a342fb8ca2982b0ab41454b7981ba2a0a5bbcd1706fd131623c862d09892d3e0948c449593170c12b83f51591294e53b8b4f10e627ec5298b770e5e2c5a5bbca77169e29cc01e8295025206325aec87312e6305202dc05b16f12d3e29d8a76967b32b46454b1793922cf44e2460f8396183a568c163077129a615a846494a711e46404751875e1d42073c5a301cd27761d78c34931b14ec262483d8cf220f24bbcdc5191d259601e8b5c928f29d44fc8415198524b66588b4f0691248e1c08bd291cb1a042f641e583c6079412b483d8f1e29a23a8c09f07d108be568822e8e6f04e439b471f8bda335238cc98d13911a5e40f8bae8cd717b434b42799c1638344fe82788b6319ac38c85b08733218460f839884f3245413c45cb9b8a323c6f5419594ee0a540ad819486b300141ac450999aa1422287ca77052a20f2284ccdf16ee33a463b44ff9a260d72265c5ed19aa33a2113c61f044d13260518bd8898f14f44e6424594f2171c12243f3892a25f42e5438590e63052152c2fb0f6d07fe2cf81290a762e7c25d41f9813e0392086ca5312c9034640c8a1680872a0c539803713ba0342013c10d09fe143c2a585410a1214442858c6310e6010c0fc8026821b29cc53b8511054204a45a4402794e6170c55e82a3146e167c26484eb09ce043425d82a508722a74543829d0e3e32ac01381ff0f5a32ea152c3490c6e00cc1fa83f283f329cc6318cc50a1621cc28788fd0b8613fc28489fb128e23844ba897716a224b421e8349006631e44b4410d89ce29cc380838f021a0b5c38f829d11c9010e4fd850b0a1e29cc2a68cc518c60a944a488730a9e1cac28484ff157a131c26583850086167c2cd84bb087a0b5c1a4871f006607e465d43858572206458b8a7915a2028c11742a590e623844ba897711fa07ee5a88ace808729cc38089231962201c0218a7317be2af41c2871f0eda0a943b381fb0ea1251e4b988e0870b2af461684eb04ea251c1c24c2d94e610cc55e84eb1859318e6628a750e561ab46314cc594e6142c2888bfe8f5719443b1429f853e1eaa661c0991541223e026888e938304044e04cc1945e296a016c033005932fe1d38433084d32f605180e4997728dc65cc3f51395166e4a4887312650a8e15184410b352c8614b87a6946f167c5904a35946e28d4544468b8d16222265bc97d14962d1a65ac5970b1d32ce4308398996310cc1a4484390862652655ca730e021b5c07d841498b30ed462c46558c5e1952127ccf5049e33da654c09704bd100e090847481fb026407e840301792f565ea8a789093212441f489b9b76226c6de4ca78a2a2aea426c84d107d23f61d3843311f9328637a86e08eb30c2c130864d0eb10fee1d383fa993f20643fd4c9d9026209c4b84c9b92d6238264bcaed01d92fae0f0879f052a0a0a065c0cb17d51b9e39386f50dcd3256350858690f3210443c4c938fee212a643c9fd04be102670584091c1931663038934967f382c70689fd167e18625f5c0e307d51f0642088550f812bae13a82608da31cfc63845b98b721b42017c02f190d226670584051c19225e44c82608faf1f5c3ea897b112e098234dc69b0b612a8e2ca8599150d015e32d8056951b31645f58aa2859f2fac62c82ce90c731645f58a8c87330e64431466997d631643344835873220d22ebc3990bad0b265f582c88d332fac62c86988c0b2fac62c860495cf2fac5754a7d97d6316457347db97d6316453e437397d60dca165cbeb059517b662c85ec875331645f583a8876f31641db400b98b2002c6638cdc8a2f1f6c28b45b18fb616c2647c3991bb5323662c8cc4991731646614c8987323772262c1290b3e131232ac9570caa221a643c0410f5925863ea8960806b00d40164c85823e11d2641c03518053206094859f097504be0978474924710cc4914c7b8486337a63cc5a903c60fd263bcd0119961a5a59dc53d13aa2cec53b4b558b9e2d5263ac9fb0a9e2712639c951125f21cc4974c718cb227c43b1474b8e960d72637c1410ebd31b653b803d18d131ae577834698d329dc08f8c678a760632632c0ff0166097a22cc81b0f1623b21b0c45906c1318e53a89fb0a9a153c4a8865910e6207c2d5c1c70b55318629d834698bf12542f784d698bb2bcc6d347db9d861744762470d99de1c32127c7db049e29e262dc1df12d1316665c81e119751fae53c8ce119da1faa62bc3a70b8e30c66188586957b130c55e84be8097012c12f4c558b8e30ca629cadf1ce1311e437887504b526c62cf858b098204841fa41858332) (ReplayFast.packedGroup 6 0x1fac67789da96e30a645b84b8582821bec1164b55929221cc42c88868f9f01cc03583c087270e4c17f87ce817b0ff404c80f101790f2617783c8920b19645c244fd94ee29cc01e8afd12090d761ad880919322cf466a83a909fa0d720dcc1b914ed123617f848d16a931ee4ea89c6988329d40788cc28f531ea453b44b9810612e2241ca75181e291c57341178906045a22cc45902b629da0e8c1d10ec229da025c91115ea012a554c4631551267e4cf8a76806329dc150803091ab29dc23188d518812a3e14b81d3151d1c1e539808f05421c1a622c339126618164378b5086bb0d6c4048c99167a1a042f68c45199618141ae8c7b0e95299e2988a669a2314ac5334d0f958a2c82686c1650a62147a2abc31f0aad162e2e2858a996b18b417b84e098cb049c27584bc81ab020c06a4b25889a018a25cc1291649087e45988af19fd02ae090821e810302ac04084b8815f02bc25d46e98dd232d22abc5ff0aad1b864c286e08aaf12042ab8c648de70aec3794c6582ea14a428f43a58d5a1162198c3a5066120de4578c648bcb175c41b45238a460dec38042a38bca0a8a15ec8010dd61d3a155c2ab0579342633d8cb49937268c14646399766326a1b0c5cd06c1018e30f806304bd045e12b8639022d2d4e09f8b529a0f05d4301851e8bbf046c09685de99e3274c4e84c0192a2311c16347e38d5e1f8a2f1c17919e1159637085e30256130227cc4f90ac904ce09982388b6b122c2da4b2b8b86300246dca7500aa0b0c46d428f81ee0a3a3e3c13516a51f0e3e187c7165629e2031c08900c52e664398b9899ff07642e3858a8b8317041b046cb94f2171409f822c8a5b14c436542a38a5a0a8a671c6930ec22cf234fc81b0d3d2fee2e38bfa83c717fc671417182e2078c09d8402966b170c59a4bd194ea03c45e8444d847a113246dca7508b6236a678c17104ad1136093821e884f11342134ce382ea0aec5354bb794ea03c45db4c3f99fe0dfa2dbc4951389165e2cb85b683f329d415d81f891631fe44e242df915a22c416f829e960b00f421980ce91cf239c53c4abf94e62ff461f49f98036006400e89f894bb11e42e1858a92cb29f434c8735189d064e53b852b14ee0a540c9489592ca29da38cc71913890cc619882a4832704a40c947d7912a1f5a52ac32711f910ae21589628f0729dc2958129157d17de0ab861886b3276c1ac878316790d6668183590bed1b164a58a55104e1b124cfc2a114b925664cf8b848bef340c4ed825d16090d8e53a8c0d0bed0b9e1b182e68383256432881c0999302640754b158b8e0fd42c94ab18d4232b24c9c4471689009e53b8027090214ac640477994f220643c587788fbb21644ab8ab08b5729d440f89510b551f5640f8ce283df07bc3ee477994f21bbc3ea8778920324044c945bf962a16fa632ca2b18c9146e37d81af0ece1ddc130450b8b460e5428d41c183821d92013c0270a151cde3508299051907b653c85c703da1cda662c6ad179a29d265ac78b12c21ec263cca2b16892c160e88b3c93bb171c4ee493d8b8631e41fb47798b7e2c5449e47778eee1de454449758ca618ea2c4cb050b1121e64ba8878995b0a640ad8cac995f0b2c3404c8d9b922fa2581c3a71919142e4fd850b0e562c0a379c6a10de5142e0ef8a7714e60a644fd850b10e633c458b45b58b6a32d2646c5c30b0d142e2858a52991703fc17a83ea991333143e74c6592da2d1262aca85043931166658cd30d2a3112624ce051c2d2f4e023862c9543028c5504a7d999618146278c7b14f9248652a8920978b03c407a80f3199119a64a686ad12610e1e5e983870cd129a65348a7896e32df423246b9904a1ae43538a310dea2f125b0ca4f14492cd6009800f1669177e00b80130bbd2b760a7815316e120b60ef8adc8c6b11f40ed8634876300440078b6085e70bcc1d84829905220b228bc2f310590d8e28b8362906b322441a4c43991237c25f4cc891bdd0d161a28c8c85b30b64646437f9a320dfa55cccaf191529660f48c488e932ae43a4496f976629620fcc1f914e90436413810c8f8325bc3e04879914e21e25edc1eb18852e4e0ec8c54924711e45f4485f8d5a2f6a41ec14f17250bf600882fc8f1b11dc0af852b14351b9e458883c8a131e3437344fd924614220ddc07318c900d60b38034806f00dc07981bb008e01ba1aac85f06a913ee27d84fd0829341653a8aed01d12d3653a80f3169933f604187dc8da7308c61086d3020933ee2cf858899070ca46414bf582b62fd267cc15d02b2095a53eca7d06a9320e0ae8c82995721cc4e2423590321e2c3fd4065845a019411a4c3b99fe1d2a491ccab187519a6491861e86bb19a41ae4cf783d60ad43794cf58b3e2e7c2c44cf39292259a32ac8590ca9201637b880493b3167c4ec436b86ce0dac0724cf18e5e0a0a675c5ed0d29339e4a48be08d832df43604ce5856a07ac49f485f8d32090c42f4ce38ca61d7a5d1c94d146224c254dc87b17450e7e53c8a570d1e209437d839e8f53064c54d87a8837f06fc6454c8f9b8e323a66eca73007a0a640674cdb882a2a8244fc601113d334622f82c6999f059c3f84cc981ee3322636ca770532058c6364ccd8d5e2eca664c479154611c264fc72b193d32ae6558cfe867b0c0c19e4cc794ee0a640ad860d13f1331617c825e9433)) (q (ReplayFast.packedGroup 6 0x10aa642c9fb09b9012e0678afd00950c565a88314966b157459a4c7993e221cc4e445918b8611e42c84a65863e29920d1c14f14ea20944b7894d034531be4f8829e98cb33b46814c4f8b860e543e54c2d8c7631ea544c5a303be0e5452e482f902e20bc544470f8dde1c3a0cac1eb03292ebe4f88bae985720343fd474d8f121d321e0ca7b072a168c1e04c19887629ec21e88af12612f6653c85c717a9273e4f48873139d16964ea85a496df21fc18f8b168c43170c5b743498f6614f41a445878c4229e21a4cc6b069106562e285868247008c00f8a77024623040ca43498a7a1ecc1a4410394f6023c2d18102970721cc479474b8d32090c3a548c790e6231a5bfca77025230b25b3c72b16c327ac4e245ab8cb216aa597c59d086d29962948a64943714a450d4a538a7a14a44e648b7887600f445b44e194a6138256dc59f165d04be4398d328237046c09744f582422b6a278cb6709e213d457644ef814a028c53a881f0d5a25620dac1c709de06d413047158e2a3282590c2bb02ea106614d828c8497092c627424f883210f43e6424b849e092a582c54109ca1372575cc2b14f52b762a6848b0e092b5e40f82b910320cdc53c47c9973e095c1fa82a585ca0a9221bc5c3086d06b60d68a768e131f240e68708920729d43568951038d1f9e23c89630981193609d84d084971cd43f38a790006092c12f441b8c9a1dc420d46878d0e240c47d4acd90022e1c64f40518066014244ac721138d1d363c38aeb03a113ce53a865912ae209434784f28cef1e7c33b45c18d42164a0a4c8730e2e27c438c41478292051c2a385c089f72bf43a688ee87f313ec57642c585360b1208aca7702b6225205dc0bb0222045454343ed87f20fb2565c1f1190929462e1839514a127b64f089ed12f52ab623b854f0fbe29d430685d5082a2a8602380ec951b0c9c68345f988ba17e20dbc1b7024a065a501c7750621025623b809492bf1ee404880cc920b171423c8b808ba721cc2e9490196fa1b22286cac70a1923fe29e8529138d231e4be89e9138908be117822c915727ec44341a38d1e068a451c1d3089921e65478acb15ad163643888788b1316242c647a98e2e30e233fc4810bfe316a33aca77024a06dc3d446738cea19fc339489d82be286a431c863151a29da410c30103b9201e5f88ae518c91ed63da82f106911f8612187e114f11c6e32d865912be0392311c5ff0c450d161a28ca305b20b6c63f8c7d159a32922b2c71b0ac91f6e0a6890086bb1f6c1ae405180220142059ca79026e2ab405989f48e731f6c69146e1915e31e234fc8bb16c101ce0a580728d171e943704523863e148a2efcb0514e5172600785de89271a7c53a4171892605c2296c31f0a5916fe4548cb68b0f17242c345a7970629e20f7c3a303dd02f604580bc89b30ebc0f9807c883b29e42df87c883af075c67e441791561a2a1f4c8c315b90f1667181be811b02341e0432b803a00640e8431d8046007c0e841dd8b9e0faa0d3c141034e1d920d6c03d1145060653d82e907f20f120bfc95313ce169a03fcaa114e901662e7860c80af0c9c1918329084a01fc501831d13e20c8c194841d084a21fc195849512e625f42e781ad14ea028c15a889d16fe136432d80570146173c0d983e880af015c02c8181082e27240ee853d02fe20645ec83dd00e218b412f82eb157905fe20b82b50146173c4b984951a7224fc0bf813d00ee08e436d861e83bb028c2e789f103ba1d7c0a0823900e218b457882f90c3d105e397872b1a710fa63068d1d0fbe30620eec92518de1b520d6c32b1312261c501831d13e20c8c194841d082e1094210887f146229cc49489c9035a0ae440f81dc835b29cc50c830312a219642e788ff07d223dc48286c3056a03bc5478a7312522c84539826d035a033c5828c71100e29dc39c82d1194d0cae5018425065624a453944d994ea028c26c46df825214ec36f45ed918e29da081c10314f513762708ac309b9002641080088b5f17b4651877519490b8e53d82ef0b5d041e045862d1579040e17183be8203040c08381010c5921a607888689a2311dc30183351a2134e615a865583d20a02039c9e90ca9019e0398067047134de4f4896b15fd34d64be8d2e9a671ab44a882c69a6327a45c38caa938f271c4e447b393aa00f453b46cd810a1eca170c2ff05c11b0e36180f90d99304653b85311129016e608805b078d08de11b8a7883df02140f74c97874e325a473ca7912f61e2c4734d2f93d221cc57f4d2d802e00441fa85c707d134ae0e9816f0242234a694cb3d0ec206fa472cc9114ee31f43b088e49a4f15042a58aec910313b44404b578b8a2d5a61cc96b1871293e2e88a4f0b0d03a653a80f7089203a2370c71b0dc132d665a825e88e3097c17584709a4b29cc01c80f3019d348e1ae84fe8f8f04ac17282d48bab097c31687c689ab252426a423d9c2a1752099c23d0265348621e83389a3f0bbc5eb438794ea095c02680ec870708f411f838707060e2c12f4d1d827e0b0c11c4d1b8cb6221a68cc6b10d5e111c12d849d0fd92f1e24e8bc69a2f14ac6094cc994ea03c46644637982218da68aca2d11762c4222bc81d08ad344e15c8b8492031bdc48049c79682271a677c2e308e60a9261cc9eb13992b8e5d98c3880a32b1c02843c194f62b8c1e04cc399a6) (q (ReplayFast.packedGroup 6 0x2ff4223891c8c7f348c1ad88088b5f29e4670824318c90d8e60682cb17fa0f143408cd50b5e0d8a315c16f11f10b4e09f82d28c0b29e466f873518c9035e078808b01ad0ba617483be86b3078c6488d23193229dc1ac8bdb19be33b22f1c8010f16246c053452185d61c0228dcce114f2002c12188148a2b002c66c88108a1714ec0db44b999b233b44ed445796e62a02226c78b193e2ff4223c6ad14ea303c52382c887831e4c3ca8ca087070b7437142d599be29e4005881510221cd46658cd680e701cc31789e90bde2712115c477106508964be8bba84072ecc4e8419b8336134209dc13b0fc9032e17580cb069907364388b26835f14ac0b2851e830b122451b416d85de05b208cc015001a079425c411793a61d1a087c80d11cd029e05386ad14e9040e05386ad14e9029e053897d170503ae33a8414814f29cc07580a7111e29ec21d839500f6023c08181e50bc6095c58f83c10232118a053c481014e1bec40c80eb14f61abc35884470f3e0e0c395810f0e1227dc40c879f039a080c0d7818504c1043e0758a7b0bfe142a075c5ff014e03ac53988af022e029c03d88af111e20dc35786b1132618ac2d98529156e043c13886f90d161f1c12b411794aa0e0c3cf86fb10321c2441b852909021ac435789931446289c2d9844708ae27dc08b8b510c0a213465d872b0a35045e3cf881902aa1f6c392812b039a13b4260410f96a2346400082f1146e095a075c0eb130626145a840eb915e03ac053879f070616cc51040eb8902029c2ff81d90b8e164c1d683af0d5a1b84539810f07062eac4fb80a70df620642ff81d914e6113435786ad014614a40758a730bfe07642e38593075e0e9c1d683cb135614a453981d9089a045c00e82eb0cdd045e37d881908be29cc3cf841504be00e4541843d071e311443782710fb61c9412b863f0c3608ac07640eb822e089432d80eb161a11c2112c9290ebd045e66482250cb6140c53b410f96c6045a053c38314f2171c5798b4316d229ec35686af0d6222bc53984471756076403d80a715e62e4c53c40a796ea15bc1d6810f0b8e1abc358844703b22dd41d6856f0b0229cc45786ad13ee17fc3d287ef0fea145468c86050eba21341788b390e622f5c090852906162f7c12b841f098614841308701071e09d407d80a6821f2884515844d021e0e0c35786b1088e2eac53c8a7303b22dd42b788af144228ac22683ad0b021ab443787ed05e2233c59c8529126604842618c8f08be095c20f8c2b014d043e5a882710dee1f6c12b812b0c7e08fc20f82d505d6187c053802f021e059453b4c2b81f61c025bac5ff0b3e12042c94b6995e60e5453c85c703b2188a5a1c92503b229e2579c97d17050e0e1c18a7285eb0bd407083ea95af1d9c3b2865b15ad1cc62408a77004e345c20f8d0c8acb29e453a80a3056a13245844521875e0fd420f8b6887070e0c35786b119421ab453a8a4d14f20e0c5a8800100f625621c1c7311a621ab45798a77168628443988271148a28ec2ff8481070614841d383f516c61bdc4fb854310e6174c65d89708a43293453c85d116610e0e24085ff149a29e42858a7a814f29d412f84150082029a087c241047608fc240844908ba14842b284bb00660a8c1758a870706097c20a810f008201ba5b1c88f14e92cc60ec89ca95e729343568a7914ea2f6c3988d30955329e415a8b31046515660108019052e187c04481d30ab104b653a82b517a1046608c812d093211d2549ca7b072a2aa24d4c1270c3e2dd238ac78b0ffa30aa331caf312ed17762ff8b628b17167c23c81d90b1516f653a84150bb912c64c38662839b27dc53c84b11526293437d81af039a080c2de89a88dc7096c37187149a93168c6a44d4b914a166a6a4c5ff0916164a647c6ad179e29d24acc5ff1a1d21864bb8c8f18ba2182171ca7b08760b8a344ca750d4e1a244ac4d478b3e29726a2c01505ca07fa330c96b0cc10c9e19385fd0a3d188624585ff0c41350e09b84eb09b535060f483b904ad18860ef862097532f7c58d8ba888df1bd4237420f8142083c11c490d9c1624347064621872a188236fcb170dbe271269fc2eb04bd34f62cf8cfe81df03cc02480ee8dbf125436f4cfb892a33ea247c15b091d34ee396887d05a10a160b482849a5b1a842ff87e8943321cc50c4b8b90e62e2a691cc910ec2328a5e9ccc316ed23f602b88fc92bf29d427484eb082a11440768b0117a524864bd895f124112fe15684be9a0f15042a58a8699fb0a543d34ce392a22b4a623c45f12a20392339c8c50ce50236231808d04bd124639589eb13a1014e029837487ef005c008849107ed22e642b88b8859f303c53a8a73148e0b3a5f0c85913ee2f82419c2f709d21372418c831106631746d9466d948219b242ac95110aa311c4434bc393ee2f0a17dc45b01460bec6964cb786b61a023ddc2f10f75329e20a84f105f21822652c0f1013203ba263c9eb0e56131a5f2cbe509fd2e2e50c89f1040e2e2a651cc9916790fb606383ec8993132453c4ca1976617bc5b347b7864a1eda40bc8170a71246e40c891a941b0cb40b6495f903a25ea2f5ca7b0bd624ec4af48a991660e9c3e644fb819e037c27d41cb94ee17b40c581cb18e11fc62ff81eb02f605f428c87f0886b11e450642b7949622a451042a985520adc543442b886a) (ReplayFast.packedGroup 6 0x249c215458f863e0c0423b87510a9a173c2ff81eb0b1e12843f6405394ea116c02480a300a508ae18084770666173c2a6822b1a8629cc6038c4c8feb05f44ff47f183d617723f7c7171a2229da199c529063e153453983328fdb1fc43f2433389b20ccc56287e58bfe120428f45d3937e26f44da85d28fb724ec21987cc81ab29cc14b80d48faf0b7447947d583b22cda36cca7501e62a821adc47715790a3e07f828e84330d6c59e8ab90db232da10ac215043203323e4c61508e11f1e53b853b031d1efe17883468f4b098447188428eaf1dcc3ab87be8f2733ac61284ff0f03090c36f475d967a29fc165439194f60e444854757933226743b347518a9a1372056cc11015a2d223a5ca2b115e2d123a3c5c306021d42394c7290fa9039e2e180e6857b0af453b47318eae2822147c35701f60a3a0cac5ff03291c963058909120e0982388c5c503b235220b8c1710e130fd46a3431780aa0c5a37ec7d712c11be64a488bd11f51b8e4a488bd12551b8622f8af68dbf337c33546db89822b9425e467394f233841218ce9187d19be4398a1e843f167c10f432994ea1ab419442cb85962cf455c86d9195d0ede2b98c991572348c63f8cae837f0edc0df41cb8cde19cc408860503951b36337867310221fac0e542c98ae60b22352cdcb17d11a566e58c428d27372c41a468b91ba20c2340c8dd1b6919de3c0883086ff34041bf44ff9a0213fa1a2c34519b1002e1a2800a85b30b6466b467385b23362337c2d9001518fe43186948c67218c66a435b86b61a4a315c35b10110b2e165869287071e6c1c1430d8c060c34213408d811a29ea1aec35d0e9517e63c58acc8b932df46a045af82aa215200ac01519dd051e23b8a1a8287050c0a345ab88e61f222d2c713101e1ffc3fd41cd92fe0732237c71108dd15de4578cc08a7f29e40518ba689eb1a9c339431b83aa13d2152c31b0549146e1ca8b2e8a2f10cc60c451590d229ca25cc9730b49113615f85f8888f12245654051864201420acc3970d9904ee0ac813a878b0cb40be802e86c700446a2435982de1722194c5ab14e90b8e6c9813285ab29d46078a4707510b3e2fe8a54853f1aa433b428588a231da12ccd93026506fe40881be841b0a6414241cb96ee0bca0dfcbd305e506de24a89730db504e622d8564826704cc63f82db05b209640998c7f05b60b640db882905aa04cc09c8a77007a1e0a09cc133036e145c4148d0b0f1629dc14c8c7f05b60b6401e820d10e620644f8872b170614ec23f829f06b626244c381bf16a22adc09486db19b204e464f8be719220b3c0e5870d0c6610541b1420d826606dc28b8829041a342c43981df18fe0b6c16c8a7713e21cac4e4835b0dbe0b8c29f81bf14f604e42878ab718da0ecc09782ce85c733ec47942d59996335c661835b037d096628d88290fd631fc16d82d919b20d6c0df420d94ee0a64685827f16fd075e3958c6e836f04cc63f82db05b214541ad81be826704cc16c835b101104ce00581b703ae332c16a85171052342c12c8ccb05aa145c6858133105208341e9425999be111c25c41d794f2146c28b88291a1616bc66c844d03ae21cc39082e3059620241e28d2318fa27c463c8c6f08f2056c36f853d190229ec54082eb025e23045e78a74836f335c40885171052330c0db825885d300cc0b98329180506de1ad8809078a348c63e8433007a0a6457e88d702b60a6401e84330a7618d454081b715321cea12cc5af1a160ba40eb8cdf19da340c12c82cb10120f141ac8c7d14ea04bc30e8a7a85d3342c39085af05d21c84223835b10120f146918c7d18f231bc23c815b0a7a32042ac845685d3337c6768d0304ba09641658809078a348c63e8c7918de11e40ad853d08ae320212cc25904ba21cc6858297181e303409786ad12a231cc53d8b91087a023c2d182e90c61075e1e981d68ae70b2c40442e390e6303c09786ad12a22e44171444d83a618041ad866e888f0d6c4008809089a34a21e9c175052e17fc47c420d874a29d4607868117b60b2c66c88e50dc5075e691868107a6202209cccd90dc504ce66582d50a2e342c10682d50a2e342c3908829199604cc3908ccb10021a2c37089f1046a33643868cd5059e2fcc35486a50dc904ce31f862b074a303c37c81d70a2e342c2bb8573027201345c78873056a074c05181330b7a311c4958d310c1904e62b985770ad209fc15a81d3014604e45fd41d783ae1bf43158873056a1c840e9804d0b8e028c0998c4715d60b1c69884468dfb167c5cf8cfe8df30b2c5238bf518fa0f1466c870d19aa2ff4431463f874a18fc66c86f8841b0e9453a41398272234c10682388c57074c14b860119ee18ac0b983b303ae33d237cc2cf0dc73354386468b891e0a5c665868b145e22bc52d859f08f2201c223468b85c629ec2be83ad07462b1c47c448f92e61bf2223c4790b8a04fc15a81d31246028c02c812f0472187c02385bc85ab0a5c665851505aa074c223868b0dc61c5c370848f18fa0d6c1e246e383a60a5c60682cb10120f146918c7d0566056c14546e19a4627c416d880918fa0b2c607882518e21cfc43989c88d17074c14b8879181a0b2c40488451a451a060f18bdb1a4631f416d466f90120f1469188b518f9111e39a83a5181e0b2c4048d2905b2002c408881519ae338466588190f16))))) (q (q (q (ReplayFast.packedGroup 6 0x7e40918a79074a29cc2ae8a7500aa116c15d80e501321b64316816a846b1cac11a416b88f21c12091c16b12fa27a4091887315fd048e53c816b14e629dc14c815b0a56048c53b416b82d629e41d281f884f733a4319831d0e3d07e65398a77053200f4464416b94ea29cc0b58451057611ec4af827b158e07e40d581a508f2134213dca7315d629d40b58a7314f2170423d82e901d6045209acd9d1b5e198a08ac72114ea0aec4af86d908a2310443988af08f2170c306860904be0c0c09a87df128227ec63a855b110e26244c3894f022a0ac437983590536095c04f8d0484db167c403416b94e62bac030ca7314ea0aec36c85c30afe056c13f826d04f629dc247816b08f206ac0d2860d0fbe26e412f8415158e1b5c030807c8aff21cc45785c314e629d415d86d916ba11e430681b90e4215fc4c4898716a20b1c22f8c4104be1f7c2af853d0a1515fe39085c308f218345398a7505761b6463a87df179e097a285c59f17e10a9e14c803d0a1506e65398a77160e0a6401e853b024a012c1c7894681d7196407541a18e4232aa0cdc8af0eb624c20b0c2671765042639088c681d703ac43988c51186042432b82dc81d703ac39588c6822b1c844398b510abe148438a89d718b103ae53980eb0cb61d4453a88730f2e1c8440085c30afe06a44928c751312261c5a8891a81d729cc0758a7508a2196c66485c308f2183408a40eb8b8611e43068a7314ee29d432d88730336117c557892b0bf61ac416e80eb02c231d43ef84150bcd066e539865b199229cc2e184790c1a0452075ca7314ee00f429d8a75089211741c78c0b01d606e415380ed12c61f1c0d0819a8eff008c0108c268ebb055c0c18896833b06640ce88968eab006400d8c268ea31d54539865b14ea0a142288a790ea214ac1d38a7b146621fc3ae475194e61d4453b815b14e61d5453a865b08a2332423c85c30d22331a3aec97d16cd1a4653b853b0ce9170655b8a72822b29dc4608a770a7604520d4c47907361a420b5c16b14ea21cc23c85c307361a444fd85490ab606a456a80ed01ee03d45e2841515460b941ac817307ea17023aaca710ea91d6e517843714760ed23aaca730eaa1c8446387508eab2adc53947518f2e1c8432d88730b8611e41cd869118ea26244c38b510eb623b23a5cd9300a51bc66118ae683a32f740e845a98b860e542d4469194ea1f7c20a8690824729ec1ca843b007a14ec09189f911a905760ef86f0805b057401646f18de2196453a8cad14e51bc653b88010dd62754311431d863a1b4a374c03d08760bbc45b8aef18c114b6245852c800f1ff440687d3000d1a9635786e28d3f25cc45f46978306067437443278a9e14a4193469194ea0aec0764285850a29d2340c8611bd519ce64c875c884f33842138a788cab117c4a889de8c4f180c39a8c3e8c4729dc3aa8b12802f21cc4f488c708fe314200ac395002e121c00a46038e3e19ca1b0c5f106c1176e4bb86948b171c84678435f8b160d7a2e6ca2d0d3d023653d843b010a0232029cd9b00a5073645381cc884f1c7c213458f8e3e33aa2acc8f504ae1bc409084748a5722bc66040538d02014a290c9e113a6272228cc5c308f632521e3c9e9153d0efe01e8a7283031224609412394f60bbc2ce83c6811b29ec177859d077d00ee53d803b0302048c2d1808c8a0f20744068a34826f13ac23c81370b8a136a27cca75012e03c42ed44c3973e130a063c0c701c20d32242c4950e5e14644e2435b8c5a0d6a229c96d0e9510de4578a208857167c592442799d210661218c2486a70bbc1a943f1811e1a421f5ca770a5619d204ac54f01290ede4f48b5481b3117c4a88949169603621cdc4790c190d7e3028ccb19850d361f58af907e10cde1ca8622866b17a420c433194ea114466d40d18e260342186c1f3158905e66ce839a828f0cb40bc8146846f0fd421b4209872e306a0e4c9e7179106be0e484f883271734226417f94f232a411b41038432348c63f406399220eda029cc8d0d4a31746d740518d5a2aaa018c05104ad004600885fe805329d40518028802300440f5402794ea013c19b4011863e018c3ea879700a600441868013002e12140bd8d2b080605044f5872b15ae009c0318011061a05ec02987d50062217c2f18a750f4e08242e78aa88063187453b40278b8e040c013880110be178c3138a7504122aa2013c79714f622bc3958a77032625f414a8331035e1e143bf8b470c4e29d40bf802714761ebc17883b51811004601880630faa0044539403182fa00c4539401180220034687885f14e9018e539806315d50c3624085c71971018e539831f0a52018c294831f061a1f544578a730ab21ab42cf88a307ae1c041758c4d087a0ce2031ca7508b62d34031859e86670ddc29040638ab20a5c0e988a300c60f5c290428d82d20a54146433182d233f2186c603066a0c3421383a6861b10cc53942d386ee0bac1a6422b95660d7c1d840538602153418f84770ea20ccc31680530b1e08ac30185cf14be050416987ef13e22ebc34b82b9061a141c25183310fea1952186c3010a9a11dc3a883330c5a0c7c029858f0456180c28f81d30602153423b8751066618b418f80530b1e08ac18683010a9a11dc3a883330c5a0c7c029858f0456173c52f814105a61fbc5d782b908a627c434b860314e6) (ReplayFast.packedGroup 6 0x6ba0f6c1bd0c7d07a63ce84f483c711f418d41d182c6111a0dec2190c6506e65db84f908be346a0cac0890329011e53a80f3008e03b20d0c36303fe33e422b41998b3e0aec17481df14d616240b783b2832b07642cf8226832713dc576415d85762b1c535415985922cf20a3c7e3176504ee2eb8838810b02140eb40998a760d4a042c099172602642fe801714f204ec53a895702ba021209dc2cf0131043e0cc8d08817b252442988928133075c2ff8099017a223c2458531113a0c9408740998bfe005c04c8a79091602f4447813b0f1617342c681fb04e224f209dc09914f229ec00b848b0f1617342d4412389e203b204cc5570132153c245846d002e25241818a770dd620044ea86230cdd02f653a8017129a02f400b8a750d5a122c4398d3314f62aac0ca40bd94f219640424099813202f42ff852c821f17fc55840bd94ee200437589d50e421d3c4b5857513d61d4c2488639199a1e5448e4099973229dc2ff8017091614c44a4889d02ba10fa04ac3890562226a042ca750d5a124a02bc10f14f1005e00b847700ad01ae1778a0c80af005c042854f00d629ec02b8175012a078c4b985d310e622bc2e18d3311c218340dc40958cfe005a042c017010a29cc1e94085802e015c0358a7b14f2114c33f406b802e01ac46f8147049101ae00b85fe80af0214159801700ae1ab453a8a730146026436c80e9111e01ac02b81a1014d01ae24680590b9e04fc0f485d516a6250468e80f109ce01ac4d186d680af005c05e887314e6021404a895103420acc0ba85290a2e015c00b80850fe1015e53d8d3300ae0e9c54681eb088616e42a28555066a06f205ec0170bfd025604282b3002e29cc04a8a7b0b8e21cc0918017017a21cc042809514f629d404c82b3014629cc074817503d61e8c590829311fa14a444782c708be01fc060813b0a8a2a8c1fc8b150242130209dc017111e14a404281a102ea147c295832503da2962091caad16a62edc0918cd0817b005c2ff40998aaa064a04ac0170fe2021600b813b010a074453c81a1049a1ab435786b102b209343568a7314ea0684042801703a204ec15d86d90d621abc04c8bbd161602540a082dd177102562a78a7b09a2025425184a10f9e02f204cca7b10e6149c2a787df14ea0aec36c84630b3a170c2268aad194e31040458099173a0e3c2b083bd0412128c18e415982b2230c1c141598a9e1f7c5398a7505761b6453d846304fa16742e1826905260a6c176844d194e0e4c0ac821084fb29cc53a88730b3a0bb4620838f0a290936042880103421e5c48d8a78827702140d085e314f102160e88a7b002e05d453b8a7307d60a644fc846302761e3463680848277005c0ba8a7307d6074453d8a77053227e4231827d027622dc042c43b065a107c10480850ac10926350851a83c714a454641d1834222bc00b887314e6074420981e314e9084662083870892258c18e41d1802e05d419341bd8556326a0d0c67f002d048e53a82c312bd044e108899482130c5c53a40618f0e1e240e8403b8c8e24340d0401780c20424124803b022629d408480a300761c8412489e900c207ac2e38c9710e611fc6558d31002e29ec163845f0ed234ac1fa83f282271c840f585c7192e04bc00b8a7a80e30e9c1ca812f14f500ee0848a7702b601840f582b30b8e29cc45a891f05320cd42fa8071021229dc539891f00760922038c47918a227e453d812f14ea028c68e80e9022607ac2e38a75014634740ad83b908f222d415983ad075e15a41c380710a760a9c2384113822606f401e8910807729dc01d812314f5092603082d70c020924097859114f50926539810905661b640f585c714ea028c68e839b0c3d044e0898249049a322216bc10900c2171c23c84d2853f1cac2a8422f8e42275c4e341f98c020e9c23c851883431ddc3be40bb864602ea084c109034229e443989e90bf22bfa0d9c59f0a1611c201dca7714e6056c29d843b072a048c01d41a1956e29ca091c87313d2056c4b582df139e22c419c8a73087a0a5c1df80cd042e2cea084c1a104de29e4084812308f2170c1cd83a514ea0aec53986d90b3e2f34403825e8343018420641238e4231ba084c06108f2042430081df16050426030859114f604bc53a806108f229dc2e18a7303be0aec09d8cad02b617d42f48691194e351c03d83ad070d026e04d83fd07dd02ee01e853b05ca32c2030c0610e56231a030c06102121e8424a838480c321cc030897d16cd0186030885f0175045645781a081d705cc56388f5137102ee55b8a7280c321cc08a87210212018407589f108fe29cc05d81b3024502ee539843b14ea0b0c05180e90db2173c09f894109be1f7c091862d08c6013428a8bb7017a022c22e81f901760f220fcc39704120f6c47a886a822b01843838a7680c329ec45781f914f604240d08a73021207e453d80eb00c20a1423c8a750146016419887df0356013423d82c3027e07a408a86d480c329ec03041a194e60684097847b0e4220043cb86a9053e23b411780a50142222456382dd04ca07a42ac41a1825e10cc15984790b9e04fc5148601074e07ac21a81a113f6137c253805705ae0e9437f422f8566173c09f822e86b321cc65d412394ea0b0c36c80590146173c27c8c4704be350c3ef8303115504260fc810902450c7623e864c8247)) (q (ReplayFast.packedGroup 6 0x28bc2e180db073604542ff86010bea17a42b5824f06b21f3402f893905ba10dc57f8a49147e27ec4f089ed08aa1f7c0918101052e041a091c8af10e61f3451786090db6137c181812b02821ec423488d107d2228208ac00503be0642084c13f0b860ebc10787d0820f2a0c5cd8b1c81b7027c00386e710e603e44a888af0b861bac4ea8973020e17fc30080db18f6017c304871d1101041e00281df032103e607c83af075a041c59a8030820f03e41d3809f1166001c0ef85c312a221cc499893b020e125408a85f50bd2048c0808108824718241818a18822b00140c8410790e6041c2ff89f115fd042631a8a8300660fd2083c00503be064207cc1df1a8d036e1818873104622b441e409f88f2027a05dccb310cd027e53d85c303be146c3008583000e25444398ad30176284c04f40bb94f6170c0ef833710e627c457f409f80be0b72045c405055e1c2a042c101019d01fe198821880e73a1c33e405f8d5621da02bc6fd109d01565b582dc80971a9c371404782de07c414040379272202c363402d945e25f43cd82b6800f001453a82bb000e0a5c2324007800a29d415d86d9005a17fc43985e90bea2b643088a7702ee05bc0b9826b07ea01ec563800713d234d469b88ff0b6e165c2cf82e50e32130c0578217179a1b5c0c9825e800f05cc2f485f50b862334003402d800a29d415d846a800f29d415d8ac705fe26440038122802f1c5c6374007834a06ac26b4005800a005c023812f0902001a00bc05714ea012c161802d000a005c02388a510e621644f48acf0b3606e45c3893b145200dc0028a75008e015c00b888f005a2b3c5c3804b00aa017c37b8bb880bf005c53a82c303f6000446c80a30d9500de53b815f007a19d43148cf30c9200dc69f8c6080af00140258017005a155c1db865b0509012e0258047000a00b453c8ab700ab005c52b88a50aae041c4aa8cf3076e07ec4a488590b3606c40e6897f107e1a1c46788d1044e0982025ca75000a0b3a016c0050a9e005c23c8a75005a04fc38185c508da036c275841500a900b60258005008e21cc00b802d0d4a2b3c3588a79174a29d4447817080ab0f8c03f404b800a021423c852900960b942cf82008097001453a888f03c900b60028479000f05d41934005808e005c003894d0d5a001416388a510fe19a449d802d008e001c0028017129a1ab4163887b10fa30bc54b402d94ee14ec01e82990bda049427d4005805a001448f402d913e29dc3908047002e001c20b8873005a0f1c039402d94ee0014023800708f21ab43cc8601022a0fea002c017000e10cc4a686ad14f21e2c1d2881b0d1e116453b82990a7600f463485df09fa012c361842508422a64002864f00be11e44b08a4f0b4d001e53a8bcf002e011c003802d11b60edc43983c70cb60a1456786a50d623282016c00700ae29d402a802d05760422016c05714ea001c02a8085005a027c0d04055802e29e452b8047114a25244398859078e33cc343853b007a199402a803d0176320c21988ef084a2ac202ac59b03f624ec3df81cc800f2adc53a800700aa15740d440598a761f22003c007002e2524439847900b1001e53a80171292011c45288730e42148402b8a79000e015c53a82bb0176320c045400786b2166c49d8939124200f43c588730e4214844008c7913e20a6466e873f0e821b1404980f9000e28d43d8408b82b6180439b40578116236c02b410790fa21ec3f18ba080af041c53a808b00aa29dc023801714f21e2c3f18a5712aa051c117889513a606640fc845f1286252c4c5897b014a1f0c3e280570a0e10b436e860b1336265c57f41f994ae29d402a88a5058e24cc3588b8716a2093442b88cb11f6116c052898a8333227c04541078116157453a80550351022e53b8721011634c4083408b802e21cc4a4847900b2011c00b808b114a166c49c8acf10e60d6423c8a75129229dc390852114f21e2c49085c30fe60aec20e86d9028218b4268860913f60c0c1f383e3110e196c4c54107808e005c4398a75062616fc300819880b329d416180590db2097c09b87df06060f8c4fd8d1b18ad022e0458a750c0223f2045ca75002e011c53c87e301161ac45d282e903f1022e53a8017008e29e43c58085114a11e4439894914ee1c84290880111da24d438a881d126e24e436e83b51242141c521860b09da167c21986db02561ec414b8807042e0c3c31882eb0e91011e53d80470c3a29da023c31b10be0c6c00b8085008e29ec2ce82ef087634d423b8529014e0cbc594808b0779011e08384770a52011a083c47906361c84439801714f6167453a82bb0876011c29e8a290962157c4c483350629011e0428a7b05de167421d8047020e0ef2023ca750576011a19ac7df0db20e42198ca7f1945080610084ba865b0954173432380720df41a3431d9bfe1d742e54159859629fc0ac41a98b8606a218dc59114f50c5e29282de85af398416b42ed9b2619da16fcadf10a10b5e56f8e728593380c41d42ab9c063862005c00b10290a9e005881084fb3ac442e42699d62178212aceb10d3506e65e881b880af095402b424d9172096a0abc01b1351043e0ab810e817b21bc05e422790021a5a108c7910b9908262a9836083470fc453d415382a616ba0a6c14b029a068a0a2c47714c9050e0a2814283ff06f41d441af8a6a) (q (ReplayFast.packedGroup 6 0x6d4518820515fd0c9e4f88bf30dce2864102830e85632a3c00541c39cbe14940f8400b948e00144f8873514f6342c66f82b1159e2ff40058c2506a6286442986b8801719fc53d82b10e66070c00280170a4a1c5c63c853d1cbe364c23c8d0b19221cd466f800b02060d143028b7705e60bb47368da71bc2387c3a58a0102761fdc425827d05ce09541838c53077631242e582c59b7636f42858bcf0c910ac60e180050cfe103400b85251b4e342c648871702060d143028b771b2630dc63c853d1cbe2b6443984790e6a337c00582f305da39b46f08a7b1c3e37dc14b8d470a162e3c65d82ab0bca1fdc425827d05ce09541838c53077625e46468bcd184d0aae0bb87170c8e186464e8a1683e337dc6f08e1f0e96280416a81b103971fdc16241b19bee378453d8979055606c413c41c388f2342c33f80050e2e2f0c607857300c6072c648830b0c0a2ddc17689f10df60cbc0868cdf148e21cc53d80370e6a316c2fa85e91a5e14846c98bfd06a6309404a8a5712922f8442c8acf0dba070c2f74095800a1c5c4f886fb065e04345e18da714f600dc6fb81f110e600144f887170cc2397c70f8de10bca1fdc47f8a7b006e1d2c50089790776092c5708dff0b960e3444d809505620ab461a865b0cce142c55a432594f2171c0f58497093217fc53a8327134a0ad4264850116ca2b020fdc52900d622dc1928d2c83e729d46078a470d3107c60fd833481af05a4298803d053210ec2ff828301ae07c40f98377883e1cea170c32505c1065e0e8811f0282065c3ba8766827304e453a42699bc2014c18e82d504d10c766f080531402378453d897905560c7430c4157852e074c227815708290dce5c08cb483f3040c6488ae703f10dbe36180ce86d3229449943618f362c6218ac49d08261b2207cc38501f20c520a9ca7914ea054c5e189510f1e319a0a9c9f114f229d441288e90cb2054c3448a6286b71ac416e4353981e018c648848303f307e453084ca84f709ec3bd84ca86a3290c2974337904a285a0e1c1c30df1030653a8027056a269417d84451582030452c4335807632f430c43318dce1a742f741fb83f608ba197c8130a710cb6276870f17d906762e5819d02f10c9e53a80271a710b2e0318c9114ee31f43b08caf099509ee60682cb04f629d218dc96309b90c5e6928470861f28c460042a7868a0a9a03fc07f06890c2e187834485af163c20c86df09fd0b466488a7c82c316dc0b08b9e804f0ad40134225844a089a162c84b0776314c13e830704aa0b9a0bfcce114f2176c0bf82c482f305e434042a5890e0eb415242c985a22fbc164418983e207cc2d5415f9bc204d46ff82ab0776092c185818902bd092e16b831704fa092c17341359b4e04d2086c94f02190c2e6f08a7b15c217dc0afcda702bd092e12a8525060d02fe4b586e50c5e1f0405f42398cce2c3c18541bb837608e20cec77f033a092a189c50b156901ce42d807306250b166c982c4862b2e54509838486270bfc17482e684d31fdc1dd8c5305be09a4183832c85c30eb4170407f8c5601fc081430f80c615cc33940739d0201ca134ce7f04d10c1e73f807285ff3a1c2d8427d9d0e09f2174ce870b410b2634982c885ab175c16442d18d2620e2167c71f0e190b164308694834b220c0d241578046055a0d4c1a91899050e2fa8142847b17fc11e41bd85aa29d46078a470379079e0f38ad0806f275c01b41bf96ee06fc17642c3806a14ec0c0825682870afc0a142c193de1b12159c2ef0b3a14ec0c0803507b10a461488c14847b122c11e42af8e8e00d42d541c58a920e2c0e242018a5e1d8a04cc62f1781016e02d809882ff08041aa4019803205fa142cac5028909ae3da87b884bb151c1ba424f8ede1dcc398415982b2040a11ec31f14cd08be01d870b10261d9a113c509178d085e6fb83ff12f1083e35b875884031dfc0ce874c83f726bc38741f9837a33a20f6c727100907966138c8c80c3097403041db8242076c23a41c589ca14cc0e241e38602170c27141cd8a520d6a0e4cccb18fa08646698a7703da0dcc612825d19961e4c61280618fc201820d8cdff0eaa172a0d5c3df07ca1f2a0d4c529063e0bac1bb835081cb0dbc1b480e4834b181c4428813140905fe53c82b503a6007c0108587158605fa0d0c72f1389064e4ad8192833330fc3c0837e8327161c6134135826a37aa0bbc9f10e2e2ea20bac17b03c505ce4f8897310e605c64ea850482df275438b89cc82bf2b8411e89fd073221920adc1410805040e3158102828f25b4091413f87020c62091ca2f0f22293421b410992e631ea07cc6ab05b9027e5188aaa800b001455b404798da16aa003c599058900164398007013e2bac002810903d62244023860101f10456353830681f327a44a88aff058e260407c4047800a04240f588910566027c14081731a6a171c0f582b3008e0fd4618410995d6027c53c85770cfe027c5758a79000e1b9c4aa8bb3021225fc4f58afe8213027c5758a79000e1b9c4aa8bb305822e844e388250df627ac16886530e7a1daa07cc97f146103ae4ea87a881b720ac4a981c8813f036c0ef809f01f2001445782b30212001c075898713122284300847b0a1903ae439800503be0acc084813f1122170c57f89fb01d6119a06dc479013e001c53c86e701f21e44457887312a2) (ReplayFast.packedGroup 6 0x2c53c804b14ee31b414c853b06c62dfc2878b7d01062962042c4790c2a185c1788624809719fc0028a7b0016342c02581950096002c6858005181e070c13c404b800a021463e82db1a46002c64883450fd61d840b5867f14f632dc67084cb0c4e378405d894d1b26014c452805f17fa342c366868b0e2e1ccc72f8a7910e627c45678c79009611e44e2853d0bde072c0bc80db181a0d546118c21172e042a06dca7903d62f6435d8141175d02ee0058a790b8e29d415a81eb01461324685808518fa0b6c0028d230d9a32441a287eb0ec205ac33f8a7b196e338426586270d161c5c72f8de10176088420a8c7901ca14f419940bb94ea291c60787331c3e32446d3874b10e627c409d8d9317fa1fdc50081f306aa067462481cb0776216412581b915c2309c05d408594f605ac33f81c30016001453c80db0bd217d401e82990b8e1c5c452887313e2196463c804b08f2271439f80850be613540fb88a0839739b429281ca83870a640058a7914ea0ad4232816302ce0fd423c8d3c82d7002c685816b03860014685867f14f6002c134819502d5070e5fe8c7f19c200146488103196e2f9405e827a81b7171c0f58c31075a036a0cac761192221cc4a88103058e2ff42138cb718fa0c5c35d86b3181a1bc20b5c29702d502164e289c90e7e1d142f98d3b028207dc2f78ae313ea10f4042416b84d2001432c89510cfe27c44398d0b0206002c31586cd192201fc3f58b770d1637dc72f8a791bc229ec70f82c70d561a9c0e1826914f6254433f8873058e1a9c35580050cb227c40058d0b020618ac3668c9100fe1fac5bb868b14f2171c0f5853b054e07f4397827302c6059c2428c79138a2fec2f78e6d032a16ac180841109b227740d383710e7e05ac1b984a90c8507f614582b9062e2dfa0e1ca770e2e00dc2908aff1b2617bc0298e6d05aa14940ca87f7120a212c13e82e704aa0c1c62983bb12f224343238b3f105e07f20cac5251bee397c70f8da71b2606540e142a783d624a41418a950b6e333a13ccce114f20b2c20c4269800a303c53a8a47001633846858bfd03f22f9414b8d0b000a303c031800b0ae61b34648830b0fd62ddc3458bfd14f207ac53a8bd9056a291c6fb8e5f19c2378433f8e1f08ca01e4132874b05aa1fdc134800b14f207ac53a8bd9056a119403c816707ea21cc4f884851a7904e653c85c703d629d426480a3056a2f6422d81390442099420a848900f201d4645856d0db509a672f8c9114ee31f43b083551b26057a132ca7514f2171c0f5802707ea04e2127c2b505f62dc20f3c1df03cd091e347894d104a28644f88bf30cb2214c5d18a31087a0dba005c00b14ee14ec636840d15b2079e2878708832b060c13440db83d6171c48083af186102f653b829916fe01ec1b18b7c801719fc05e8a7b04f229d400580050602170c3738cbf0e2e11e40ca80db15b2129425584ad185a297469d86ab171e22a401f892d087a31aa0cac3010b8627543758a390dce11e406d84ed09562e340c48265175a18ec54840db93aa209438b89f115e227344ba8502817b001413c8a7b14ea1b9c01b80bd01b6397c0028c9104f2303403182a714f629d4412800b0cfe1c5c3b08de11a1637dc2e3832d056239b448284790a4a0c04127824708f20a9418582cf06be32bc2b483af052e31f40f3853b0b9204a45be847314de27fc0ca81b2848f2ddc1798337062e1b4c63e8246865b158c06d414d88f20c2c1678cb715ce053463e41cb9c3e04ec62481ca862f1c5c18b42b18e2e2554158424797fa1ce206dc00504f229ec53a86e7006e02f4002867f14f609e453a80db0a4a11e47368d0b19223034185860516ee337c72f8063054e002c39a8de11bee0c042e1824f05e63094165853b0252167c5f88a6f020a2ff40fc414d984630845cb853b0217042c0d940bd94ea1a3c4a688a5029a0b04412871702ee27c45f98659066e31c4279842904b6214c05e88fb048e0d42127c7171c1638341968915121e27c45788a090be5036e3738825006e1c5c4f586fb12aa0cc434e80db08360cbc2f98bb30c260b34426824f0eb2258433d8bf90d061ef452086ce85e70bcc193ce1f0d160c9a197c9eb0e2e1b9c34e8ba0864f17943fb884b04fa0b9c12a830718a60eec3a58978862f1b4463c42b193d61b9c1988c3c81171c5c7058e0d065a245448789f115e2282419787650ece196c41385d901ea022a13cc00b0cfe1c5c43989f1081a16dc00b8c790a7a17a42fa8005012b142c14b85c30602116c38b8bcf03660f5c01c804901e602540378d250bb2050437d8af10eea10e42dd84e518e226b461a41ff8602116c196827915e202520dac0350d81025601c837d009203cc03785d91405002e33f80050e2e21cc4f881b50cfe1c5c4f8887314f6002c4a488a50b6e005c63c89330a7a10f414b859f0a162f3c18b400b80160ad452380050cfe1c5c4f888730ec21cd453d8d0b192216dc4e28095184a0c9c6078d3d00f60eb45b88c7d17fa07fa04ac67f000a364c099801700160ad40bb8da71a160cd433f80050562364c099871710e627c42db85e90bea324408183450ec2342c5e18bfd09060b3c5bb82ed01290cd673683351922040c1a2876106be0b3c1d683af16e231f465b433596ee0bb40e141b594ea20945f98a191716254432c83371712)))) (q (q (ReplayFast.packedGroup 6 0x5c3b0814d16ee30dc12c82ed0e2e31e472f89f110e62bfc50a8a0f1272252439988af197628bc2928a75148e39b470f873914021d2c16487f7109604d40ce80bb05820bc41758057031a170c4a4847914ea028c0bd813706060f8c38d866e82f729d4051800513e2252438b887301760b0402b817b082a16f45fb865b07c6269c3378af1040e23ac3b28be30c9506767368525000a002c02e80171cbe387c57582591a1632445fe80f9181e018c3b0814d16ee0bb46c98da7186e29d45238739140212cc0a28de10e960b243fb884b13e221cc57f8a15141e1c5c63c893912921ccc4578cbb026a02ec1608057031a14f4517847914ea028c55e84eb02f5065e53b8299007a14ec6928afd036631bc108872f14d106566d38bfd0e7228046f08e5f12f20eec629830705d20b9c17f8e7d13e62b846ff8193858a172a0c6c5a70d1a23dc6738ba482f7001438b84e909da16f438787250cb6327410041358b861d8464887391b4e387c53c8ce103d60d5409a8c490776314c18382e905ce0bfc73e89f315c2219c0c98cb2828b002c02e871718f214f400b843d08f203e453a859d05de312c05784e9082a113a07cc87319c603e202ec05d0a9a0c7c24585ff0a5205140be817b031a0a141868add165608dc1fa807d094e0f5c380418d875a0b9417e418994f60e842ff82850746023202ec05d0bfe191202ec00b031222bc02e89871312228453a82e10215017602e82e10215017653b800510e62f044e989f1091617fc53a8a190cb20c0c2e1818d001606244578b9510e619644a880370e2e32ec4f885ff05722094359882f0d6e29e4351805c831b140c0a084d70a22077c5df418994f618820c1c52914f617fc03582e1049104966028348810f04942758087031505ae53a845b169a0ad40518bf7025a173c5c08373082a0dac169413b9a4a085402c4111863a060c0d840d3869212dc4f88b3b0e5e2c5a02ac9f110e6338c02a89c480af015c4b0406592a22b4c2d68c63061d01760f582810b8a001c23b888b110e0c0c1038b051412069c26d8065045a135c273862d0a9600e40808111158a01744938b5901a504461d682e50f6d03a60a081eb17b103263e987d9076903162ff8a75134a0a6c0f58927056a111422d80a30b8e08241fa832517ee03a4119859301920314088834a821717fc5ff807b1589002e2c8800a80ff18b45ab400b94f6002c097807e81970a6469281b280ff002c065807f0e5631bc439829f0a7a27c42db8a7501460ad453d813b000a01fc439800b01960a7c3958a75056a27c45c18c6f021607dc29e85b70fe61d7c32d84f901da2c340d9413b858e117c5af8b010365044e3b387650fe6196c32a82c6821b29d405182b50b8a07ac3a38301004e116c46681dd15922d345ab813d0375042e03f8a7510e6002c065829f0a7a1cac637847901460ad453d810d00fe29d4065800b10e60a7c29e8b830e5631bc4f88479056a29ec3588b51059a08140dc82970366042c014410d858e117c5af8b010365042e1c78d24819729d403f81eb0bfe10c41fb83af12b1009653b803d13d61cac0f5812f10e634c40858a7511fe0b1c15a845f0caa31b42e380a300522c0432d8b850ebe2064264856504be0fd401280ca821734c456740e5856a001407580e5100227ac0f585c701462e1408586ad15761ca41e0410b856a116c05180ef0b8e07ac2648bd9025a099412f807505ea322c2cf84bc80ff29ec0058a790f16206403f8a770e2620040858a390dd6043c476850913aa1ac43578ccd16a20b3415e863b108220f40898a08821700140058de119be29e439a807f14ee31f45fe83a514ea0b6c6918c91068a31943b081bd157e189c0f98c3b05c61a2c33f80e502161de453d8733021a001c23c8873053e14f40a18094821b11e472f8da70e9621cc14f81cb0a7a364c50083130b95042e0028a7900fe29dc72f800b18fa0b6c691873519be32441a28c650ec22ff41d281bd157e189c0f98c3b05c61a2c33f80e51cda149408585c31bee11e453a87131bc229ec0bb81ff064d001e22085370bd2001a085cda702ee364c0f840e590321e2c47686af0d622554650407f801601fc53a8a79074a31b429d81e680ff002c33f81d700fd036e0b1819680ff29ec33f84790a7629e400580050e5600f414c881910e627c414f807f0ef222942cd843d019e2bf4692862d00b22af42d982f105d612d42f584150852183c3d5407f800a002c53d867f01b639b466f8bfd148e04bc1a9829905c6387c05e8df714f21cd466f8c9100fe319461f8873053e27c429284790a76397c39588190f16378453d88ed02ee2db439f8d930c321d9c33b85e502821fdc0e8884b055e09f46d382e7186e09541838c530776331428581e512f1036e4f8872b14f2206437d87670e5629e43c58d3110e6043414f82350e2a0b1c1288803128a181c4bd866c80172a2400540bf8b3a2ca40b68b9e817727c432e8b1b0381005653b853b007a0a64636859d05de10ec1ca8015011a2df4239891115ea016a025c0350311002e0058a770cfe005c025400b8a7600f414c80bb001629e42e38a7b009619fc4398951002e31bc163872f0e5a1c9c3538a31031a0b3405f883d096e12bc24f830309c102ee005804b0cfe29d4041801714ed020e53c82b5053211943978c6e8097) (ReplayFast.packedGroup 6 0x27ac4be85ad15fe0c7c0278a2f19820adc3ce8027149622ec38b89eb12fa25345b58aab013e1f341268857109a232c47d8685041d009e53a80270189013e005802912fa29dc4f58aff0312012e014800b12fa29dc38b88c7009600a453b87170016231c43987f114f6019443c8a74809729e40918182802b00a40058a2d03da012c0278a7700a6015443f887d1766089c24e826714f2173c1278a75002a19e408a80a514ee011c0b38a77007a0a6429d86e9008e0ccc57a826b0452011460e825f081e0fba00ac04b009e005202ac04f14ee0a64025800b005207b44be8055177608943208083093a29d43e6843d01a501560278a77009608f2029c04f14ee012c005802903da25f468a81e10f3a2ecc0298bbb0c822dec1268a9b05e20492029c5ff0fd1013e0258005001600a40f68a2d13d625f438b80eb0dd627540b885ff040621f443d81df118a1e741138361162229e42e880c1047207a42ee8a7b022a1e9405287710836344c2f9404b800a002c014897d10e605cc53b83850bfe012c005802912fa0e140b98a77053205a4056803d0c7a2f6c53c814701ae29ea025c20d02a500a6005802900c601542208439009e014c0a1804b001601745ae404b855e14ec0258163023e2a54148856b0fcd014e02a800b087a12ca027c00b00aa10ec53d88af1bc210f42208063148e00a402e8e6d1a16096470f8005192229dc63e8761006e0b6c651834500da37dc2e183010286116c03f853d13aa013c72f8d9314f2337c30284790a4a1cd40458b770cee17943fb884b00a6303c3e680670dce11bc5d9405394ee1d8463e8e1f19220b2c612805312f20eec629830705d20b9c17f8e7d13e62b846ff817917fa259203fca770e2e017463c406d80aa002c21e84b280ab018c0148005010a01543a3806d006a0abc152804703a22dc438b873f02820ae4188406d810a29dc00580050052018c29e805513aa013c23c80070286025453c4067936626244c38717104a1b9c057896f0ca61cf43b1404f854a11e422d85c303d60ad45c08afb014615bc41080ef08e232940368067009e04f452c4055810a14f403180290016015414c803d012621fc0ef89b700fe024c02a803d010a14f443f800b01be00a40ef829900c608442e18a7919ca15e405989a080ff01fc23c84fb117e170c059409380aa00f414c80630052002c0498055007a0a64031802900ba002c1088a7903d6171415a8ce508ca17d42f485791a4a033c57e872f016613c412f8b1705ee3212049c00708f234940678afd01ea03dc02c856b0ace16542b8893f0a8e0afc65a8aa3151606ba03fca7b0742167405d4055810a29dc002802900c6275423c80070a7a01fc53b800b0e2e017402a407f817a11e42e28b81025a0f5c049807f0666027205eca790286025204ecb1d11dd01fe09682b508f20dac1b3809d169a01fc2394093825a171423c837308b62d3202bc9d500ad02164398063005201740058641092a25cc0428747054a024c14c803d036a349457e80ca8127017453b871718f10216005805d0c8225cc00380bd142a26244c38495115e018c014809f01f229e41608135053200f429d8d2515fa024c06780590c5a03d407b856b0ace16542b889f50a8e24a41438cb50282272415c808513c6032420e413580ba29dc38b8c7881f3002c02e864112e612540318029025a03e414c8ce51a4a032a07cc029025a017432084950b8a2e041eb800700c629dc38b89c913f60dcc01c8b4d1a4a23bc230844b06ca0a4c18d40cb8ad6016205eca7b072a0bbc0d140bb94f60bbc16182b30119005600a8a7a80c721cc03140af8dce0e0a031c00b00ba29d457588af19c625441c2805f05b9015e53d82ef0b3a10ec23c853d064602bc54940298016017407c8a7516ba02f4005800500ba015c1c28a1516ba397c6fb8c9101f22bac5fe848310e622bc65d852508f2303c185806314ea369c7368d0b04b2387c3b08717059e31e46c98b770a7a0bb40658de1005231f43a08743026a1cd40bb82ab0bca1fdc4258137007a0a642e18a7503d6339415a80a3051615f42b581870c2a06dc5848415017504de66f84cb184a28043a581b10776314c18382e905ce0bfc73e89f315c2064c6ff4135807a0a642e1800b115e28bc53a8a7903d6339415a80a30a7e13242be8b09080e0e3c049402981963784439805d000a002c6c98da71a16324407c8aeb17fa120c607806306161d841678b77186e0964176871718f214f402b8b5d1cbe37dc4578cbb0a4a11e453a8a471cda387c39c802914021d2c15582c919260652014c87300ba00140058d931b4e1d845758bfd01f2303c6488a75148e342c39c8a010906018c18582cf16ee30dc12c82ed0e2e31e429e805716ba397c2e18df7115e149423c8e6d1c3e29e40bf81eb056a0b2426487f7109600a402b800b00ba03e453a85c314f207ac5ea871718f214f45ae8aeb115e11e44398c4b028a0e5426786e1126500a60ca8409190e105401c8029052e02ea065c00b00ba1c5c63c853d00ae2d7423c80f914ea10ec2ce82ef14a202bc20a844e81770e3c06740578016017423c80f914ea12cc21e8197001612cc21e805d08f203e453a8717002e31e429e805718fa0a6401e8afd0195015e00584b3028a37845758d931b4e342c0028c9100ba2ff407c8c0f00c6)) (q (ReplayFast.packedGroup 6 0x4c45a8825f05f20d5c0134019926610f449c8d25003214bc18880350282076a01ac3f5006600b65358297198a1fcc3fc839514f60fd41d889f10cb603743af8c170dea0bc45a88841039900a615f82ad14e600041518297198a0e5453d8d250052246422f8a7304e204c45a8825f05f20a3c013402987ea0ec40198b78804f136c03a821d16722a12012c29705062b141c2401f875a29cc5078a111256254453a801f142224ac4a88a75072a29ec19c8a7300120eb45078a49147e2cb45e7839514f60ebc53988f3158a00642d283b513ca162a00fc10b0709006614b8a77182202b45a4803d023a14c41bb40158b3e0462008c217140237dc088400b927610cc2594009927610cc19c40018002248a002c22f163608bc01d86ef0ec6194430c4001801600540008009000a178c2bb8a770dd229ea002c01f000a004400a8001003229ec0128a78803f005400580010022006453d8a790b7e002442f8a7504ca12240724011802a29e400880088033002400f8015001600044be801916ce21fc2638bbb087629e400489eb10be16b425c812d1942099c05f401f8dd229da00cca790012004400a40098002002c00a872b118e002400280150e5600044f588730652002c463897d14f20ad400c88af168e074c65d80a701460ce45ed85d1147629145c2893914ee14bc089401994f629e400080150e56002c46387f08013000400580150bc629dc01e87828003005400c80090002009c01a80050e5600f414c853b003e20643a382af008e27c406d401f800214ec23c803d001229e400f816a80330064014843d001622bc2cd40298052000429d800b003211e40138009007a0a6401b80150012000414c803d0a76002c23c80270b9e2e04016805110fe13ea016c12d005900de53c869f1a4a2bf402c8567010e00b61eb8d2504be0bac6304029802a002c00c8801005229e4016800b002a217c23c80270012000401e8299025a173c5c08d2507ae097c1758c60805b22bc21e859a805322fc3f1835b0469009e00a8a75025e006200fc019025e005200cc00100121ba453d4009800a00543958001007a0a6400589f110e60ca400c8001007a007c004878280332e0c58b85b7130e26245a88be715fa04ea004c0090031007e00a800110e6001439589f1065229e45ed400994f61874000ca770012006453b80151002002c11a86b10d5e0e0c0008a7a8033002c00a8801000a08d435786b105ba0e0c4618b47147e2924517803710f611bc40c800102ee03443eb809919762124289852f04c2043c33d81cf02561ee42cf8b38800321ec00087d70bfe14a40358248801329dc53c800b002a217c00c80090219006653c85c503d6002c002801514ee217c53a82b5192231f46078caf05b61d846518345059e180c6708a470e2639b412c8e1f1b4e0bb44f8887302e6397c292802717fa0d7400c80150016217c53c8a75087600a443986710d4a007c3eb402994a2055a00ccde10e9600246fb86d509920b540a087f702261db459f8ab512f20eec6298d931402172c6ff8ae113e639f400c8072801321cc0058015000a217c01388af197627c453c8a75001219c435282dd168e2f0451e897101d2150a013ca790b8a07ac53a8a7b0876167428d8395099209bc692890a80330ad42e28529091617fc00c8a6b02ea2cc40d9817d075a00e407980d504ad007e0f78711075a256200ac873003e00a4005897d002a22bc6608a79070a17fc1064015802a007c29d803d0532002c014897d14f610ec2ce82ef0302009c1ca808d070a107c2408d1f00b618f2013c9eb12fa07ec57f401f802a001401489eb001625f453b87170b5a294c025801f005a21fc43e887b03be2ecc24e879b04ce009c5178cc1006e19e421b8a790272174451d8a4503d20454052804f000a00a40058a770b5a00b45d989eb002a1c5c4be8a53003e21fc013804b10fa12746608139022a02940f4887b14621e6c5178437148a28ec2e88a790cf200dc13381df054a17fc4dd8ac50fe20a0415c87590436084c48b89370eae00fc0cd404f822e013c029821b126e1d6c417803e80a728243ac85f30572197a027c43b072a026c05f403f8a5e07d440b86b502820c24118402794f6009c0b6848102c100b600f804b002a001401489eb001625f453b871714a616b4003850515fe274c4eb831f09020ccc0138a2f115e330453c813903d61f343ed8937005a2134518892b007e052c08a83610d7e1af40fa403f94f20c7c38b896f04b600fc0cf873d11de108c2f9837b06fa0de415c814104120912016ca790fe2171c0f58139054a00b40068013075e01f40508a5907de06a4048804f05e21ee448a8913105e1d62027c48114f207ac2ff83af0b720c7c00385230e0202041bc82a9082100b60f58481063e17fc1528ac505021f9415c875904ea06a408d822b0b55009e53d843b05de16741ca8636803f005401489eb001625f453b871714a616b4525801f14f20e7c3c881230df62ba453a8a7b0b6610ec177802710fe077c5d9816d04ce1a345cf8bb50dda18dc2be83d900ee0a02013c00b14ee00a44be801f14f2048c02589eb00ae141200fc0290016292c025801513d625f453b871714a616b4013887f10fa21ec5d9802d06c2099c53d85b308760bbc05f8aa5003e2a4a013c00b1176012c002802914ee) (q (ReplayFast.packedGroup 6 0xf743048246801b002c399803b08f20004004826d184e167c03b8de11cbe29cc6858d9310e6369c20a810514ea30340e48a010b961f74045400983be00d40068013010100060eb81df08f21cac000800b025e29d46a5843d007e31e429e8bcf0365000672f803b1996002c0978c0f0ae60b645398a75148e364c0998da71c3e11e42928df700f601fc03e8de1075a2ff40ac8cc3000201f41d684790032002c0978a7514e601ec2e1826d0e5621cc2cf82770bea09fc2f48bcf00a2002436c801f0066013403a810100522d043d683410139002613b8635070d0006648800108f20064136800b025e29d4395859f18f227c440c853d00ea09dc13f8bcf01da11c432d80410ebe056c0404001890629e4670824312ba30fc04f86770e96004416a83bb07560b7c043830718a600b4736802100122e6400086ad004500060048a7305460084011800f198a0a74000859f047e016c4d58097011212040ec85c700c2006407e840b079601241e685f112c633245538d0709c61c4c0a0861a801f00840048001090214a42cf81d914e6171c00c80250be2003c02d803d005608ec120803f09ca2d62012c59f0902076403d8049083e05f4017803c8047120410f8d210002167c24081d900c200642bd803f0079002653980211a5e12545c3821f0012348401f4021825e29d2005ca7314f610ec1778a6c8013024c01180250142076401080090016026a010c0a1004200f2012ca7b0b46009404d85c709de2a4c1ca83ec804b29ec04785a3073a10bc02a400990e60764277800900160b1a004c5c70042117c06c8b8f075e0eb400480a31732009453b40a3818e0be41a680e301fe0d3c5918033159102864f8872b10e607640eb829f0b6e14f42cf821f05d6002404e818501f60d1c0198048813f30ec00a866a813b272458b85b7183d026e4398949159e24bc5c88a7b087a168c0478054812700ec14b81d9085500960b28024810f024c043407580ea29ca025c9d5009500fe01f8a728133000c62d40958002332c31582d88127024c1734001800229ca049c00304a9002e001800a80a3000c028408d80060c9a045c0030395021e001827c810b000c0af40838006092a040c0030e1101fe00180e680fb000c6a340778006313a032c0030cfd01860018cfe8093000c5fd402b800626c200cc00312d1002e2fe8b36800729cc575801900d6000c29e8c788007019453a801914e601ec0358003006a0a9401688730211000e4398a73007611e40ef82970b3e01dc001801d14e6167c0328a7508f2201c03a82970016041a001c01914e600e4001803b00ca29d403580610b3e11e4403807500ae001c14b8923115e0d641c2852113e2282c4c3803f0dae21b460b893b08720e3c04882f10676086c55e8847135a0d0c1ea8305067a196c0158049111901de03481b280eb03c4079847080e700e41be88ef0e0224ec3dd406d85e212dc62a406b94e60a5c02e406789d2001c14b81df020e0a0c2fa810080cb006453988af12460a5c4a8887319c6017c16e806380ba23c2030c97d16c10176539872f0e2e2dfa02bc05714ed015602a83c28033077c2ff80190a3629ea01dc00114e50066439803b14ea29cc2ff807b05c22b14085801914d500f62458529036500ee0ef848b0bfe170c4e58951124629cc14b81df0bfe0eb41d78ac5007a0b1a00cc92314e60a8c457826314e229d415a82ad057e2f3453c8019091614a42cf81b3007601ec17083c50872095c09087e680b70754055405989d20404083403f81e62cca01dcd25100e00fa00cca2b003200ea00aca7303be00043b08a77052a0cac4ec8015005a14ec04482e50989015e00a8a7706c600b202ac0e10345014e4a88a31058d013e200804e80a3077c31a8708809f0bac09f404b8a7a30a201fc52908e100f63568282806b29cc01f867f02e600fc310803f009629dc0b48035083e14c401e82a314f617fc0ef828d057e2f6c53c84bf0916147c2a0804f00322fac4578bca809f16d46938b591505012e0288a75009e077c02a803f009617fc02982b9103e0a240b98a7680a721d40a7814b14ea19644a881c714390146539803f14ea012c028805302e629da029c1df0bfe248c0b488730629014653a804f0cb200fc539829703be17fc0a8815500a205cc025405194ee05a4439805100a6298a02aca7314ea00fc0ef804b0bfe1ab43f4817314ed013e01f85ff14e6077c0278a79009601543cf819080ab17fc0278a790032188453d88af14562892029c9030505014615c881f0501013e14b851c809719fc01f404792920da201fca73007e0a5c63c80170e5e2dfa01fca730a7a27543d9899f0e5e31ba01dc79f144900de66181be806b29dc29881ac805b0a5c53b8b7d16fd00a66538a72804f332c61f80610331009653b82a1007a14c40d68af506ee063a00cc873141e29cc00c802511e627c40d0882c804b077c2e88c330033009424585ff003217440ef89ca804b283c1c2401f945206ca00cc01f0b0215bc2be83af0b0a0eb45268a73140e283c5088a49147e1744012841314ea05742098a7514e60a5c66287f30ff20e5453d8cbb075e23cc562801914e629ac14b839514f600a454e8027078a03cc1fa8c1704e22d440908b38804f29cc0008a6b005210e454e8919057e0ab41518297198a0e5453d802d04e2) (ReplayFast.packedGroup 5 0xca248c0ef8001054a29cc03e83af005a1c5c000807d075e0a945398003001621fc002808102420034004801b00fa2e3c00385c300020c042cf8a7306da018c0a4833f007e29d44a88071172a017c3538c5f00f2019a005c03b000e00140408adb01220484000800906fa29cc01c807d171e11e403f859f001621cc2908c79029214f44eb88ef05e201cc21e80c3071e305c49988a9169a094c0d28a78800b0034004800100fa11e403f8de117fa0c042928005000201f41d782a5000629ca002c03b199618ac16c810319863244022832114e6006c00e810506fa2e3c005887306b2148400b8c7913e2397c4eb8d93156604cc21e838f008e24cc4548b4d06ea37dc4a78c0f090629e466f84cd000a1c8c0fc8027013e0232006c00700ba003429e8c78801b11e401d800d000e170c4f8800100120df4539803900fa2e3c03f82a50602167c005800f0db600ac0908321008a2acc008843d087211040618091041601bc0398b5b00262e3c43987cc802729d4560845b016e0972008c00100120c84003837d14e601f40058ab3087a21cc45489c30dad003e02e8a7302de2dbc4c7870111de10f4036400d800229cc03e83af054a00b2004c03b0b3e001c23c801900fa00242e18001060229cc316800d04da049c11180a90162136c0f1896b13f601740b78c3914a61ecc0c5400d800e11e400c807d001218b412f82eb131a29dc025805d18f1002601d857a800f0a5c53940038c6a00c2000c0010012003c63e800103be29cc0058479012a00ec03e8b8f0b3e01dc6f0800900ae09b472f8297002a342c6c988731b4e332c70f852500d208646138cc3006e2ddc61b8c8d000637dc16a87f7001a382c59f8c87079e001c21e89330f9a2d7c53a82b9056a01ac15d8a1714f1001e539803b08f20004004826d0a4a364c68580151cbe015c2cf80771bc202640ef829700d2309c6d3809519962ff410c8cc316ee30dc6468037000637dc70f82d50fee00342048105190e226470685f50b86001c02c86db024202040198a83019a082c5ad84151382303454381c9038a0b44042400f94e611e404c81df007601f41d783ad0bea167c003829702522d3c5b886db016a1394273810116b2010a006c21910e6369c01d8ccb1c3e002c4bc83bb01060b7c57080871bfe0c1c2e58c53140239b416b8d2f130225fc0298abe8007077c5398297001611e404c803b0b3e01a45fe807d171e17d42e1800904da001c4398949001a000c0d5400d87c20f44023843d00b21b6c090808100662a0c066820b093600341758c29009e0c642998bb10c922bb405c896714ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080090000000800010000000000800a0008020000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080090000000800010000000000800a0008020000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080090000000800010000000000800a0008020000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 77, 87, 101, 103, 115, 156, 175, 204, 207, 219, 235, 250] 0x4000800080090000000800010000000000800a0008020000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
