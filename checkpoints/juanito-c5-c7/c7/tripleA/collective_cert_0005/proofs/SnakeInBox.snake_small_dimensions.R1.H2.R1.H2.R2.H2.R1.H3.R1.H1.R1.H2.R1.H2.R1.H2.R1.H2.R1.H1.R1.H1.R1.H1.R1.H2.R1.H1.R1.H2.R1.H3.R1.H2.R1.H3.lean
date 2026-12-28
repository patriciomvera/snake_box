import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x19231c24847)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x101dfc260)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd45a1340)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f6774ec)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xbbd70238)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12163b272)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12a824)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x19226444885) (leaf 0x151872)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x119882)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11161b268)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdf5b724c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x148860)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xc8589310)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13d84a)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x12d82a)) (leaf 0x1ae34c49853)) (.fork (leaf 0x13225449885) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 10 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 40 7 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 3 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x15229444885)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x109e0c416)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdadae24a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x14585a)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x11e80c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x128e4a492)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0xf15db256)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15787e)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xb65652c8)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11862926c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1288a0)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1656c3298)) (leaf 0x1fa3ec768bd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xcf597242)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x106a0b) (leaf 0x134e6227c)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xfb5ef25c)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x16e2644b893) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 12 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 44 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 51 6 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ce38c33863)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x105603262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd75a7248)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x145683286)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x11d88a)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x125643274)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xeedd63aa)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x13a23445885) (leaf 0x1548f8)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x11a804)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x114e2226a)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12781e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x15e6b5294)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xcbd90240)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13165b4b4)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xf85e93d0)) (leaf 0x1ea35469895)) (.fork (leaf 0x13a2644a815) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 11 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 42 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 7 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 20 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fa3d45e8b5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14266)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xdcdb2362)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x15069928c)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc458123c)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13c8c8)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xf3de03be)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x2b7)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb8d6a2d2)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11c63126e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x129822)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x16c6d129c)) (leaf 0x1fa3d45e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd259d244)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x140850)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0xfe5f525e)) (leaf 0x1c236464859)) (.fork (leaf 0x10d197) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 45 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 5 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 19 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(start h 3 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 2 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 9 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1aa34c2a853)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x103e00260)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14267d284)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12363f272)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xecdd23a2)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x17aeee2a4)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb1d5c2b6)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11361f26a)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe05b924c)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x15aeae55a)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1306594b0)) (leaf 0x3dc3f8778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf75e73cc)) (leaf 0x1ba354698c5)) (.fork (leaf 0x16a25449885) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 17 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(prev h 48 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 36 5 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 20 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1ba3344e88d)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1338b6)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x14d69328a)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0xc2d7e23c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129e4c496)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xf25dd3b8)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x1a22444788d) (leaf 0x158900)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb7567236)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11a62d26e)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xe65c5250)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x168eca29a)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x136e6627e)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xfcdf225c)) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 44 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 34 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 18 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 63 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 52 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1021fc3c877)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x106e06262)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd95ab248)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1448d8)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xbfd7823a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13b846)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x19a24446885) (leaf 0x1857032aa)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb45612c0)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13683c)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x161ebc296)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xcd593242)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x133e6027c)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x12e8ac)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 66, 102] (by decide)),(inc h 60 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 1 2 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 50 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c2374688cd)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1348b8)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12689c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x15369f28e)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xc6585308)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12ce524a2)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0xf55e3258)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x2bf)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x11c808)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11ee36270)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe9dcc252)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x13222443885) (leaf 0x1706d929e)) (leaf 0x1fa3745e87d)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x123816)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x13b66f280)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1005f925e)) (leaf 0x1f236464899)) (.fork (leaf 0x1b22644a889) (leaf 0xf21dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 46 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(start h 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(inc h 54 7 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 39 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19a32c2684b)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x102dfe260)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd4da2342)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1428d4)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xbc571238)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12263d272)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xec5d1254)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x15226448889) (leaf 0x152874)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xb0d5a2b2)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13583a)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdfdb824c)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1576a7290)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x120890)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12fe5827a)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf6de625a)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x13a25449885) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 3 4 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 2 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 20 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x19a31446885)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10ae0e41a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdb5af35c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x14c69128a)) (leaf 0x1161f7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc1d7c23c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12964b494)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x11318d) (leaf 0x18c7112ae)) (leaf 0x4c018))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x11b806)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13783e)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe5dc4250)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x14d86a)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x122894)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x13f84e)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xfbdf03de)) (leaf 0x1f23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(inc h 44 5 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 5 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(inc h 62 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0xf21d434865)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x105e04262)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd85a9248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x146685286)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbed7623a)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x126645274)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x12b8a6)) (leaf 0x1da374668c5)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x15587a)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb3d60234)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11562326a)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x14b866)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x121892)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x13e8cc)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf8dea3d2)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1aa2644a885) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 50 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 20 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1822fc5e8bb)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x10e615266)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xdd5b3364)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14785e)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xc4d82302)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12c6514a0)) (leaf 0x10e1ed))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xf4de2258)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x2bb)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xb9d6c2d6)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11de34270)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe8dca252)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x14f86e)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd2d9e244)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x13a66d280)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xff5f725e)) (leaf 0x1f23846c859)) (.fork (leaf 0x1b22644b895) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 35 4 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(start h 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1b634c2d853)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1318b2)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x143856)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xbdd742e6)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13a8c4)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xeddd4254)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x1538f6)) (leaf 0x1fe3ec778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xb2d5e2ba)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11462126a)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14a864)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xcad8e240)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x130e5a4b2)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf7de83ce)) (leaf 0x1ba35469895)) (.fork (leaf 0x16a2744c895) (leaf 0x2a04c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 36 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 20 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1e23a4588a9)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10ce12266)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x1468dc)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc3d8023c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12a64d498)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xf35df258)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x2b3)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xb8569236)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11b62f26e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0xe75c7250)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x14e86c)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x137e6827e)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12f8ae)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1ae2644b817) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 5 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 34 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 19 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(start h 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 38 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3ec3e87b)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x108e0a412)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14968b288)) (leaf 0x10d1f7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc0d7a2f2)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x128649276)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1568fc)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xb55632c4)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11762726c)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe3dc024e)) (leaf 0x1121bf)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x14c868)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xce595242)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13466127c)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xfadee25c)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1aa2744a885) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 34 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 6 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1c237c6e8db)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x110619268)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xdedb624c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1546a128e)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc758730c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x12d6534a4)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf5de4258)) (leaf 0x1aa34c49853)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbad6e238)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11fe38270)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeadce252)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x15226444887) (leaf 0x150870)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd3da0246)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13e6754e8)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1308b0)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1021fc2083f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 27 4 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 40 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xf21a42c849)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1025fd260)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x142854)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xbbd702de)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x121e3c272)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12a8a4)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x13222442809) (leaf 0x1776e72a2)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb0559232)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x111e1c268)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xdf5b736c)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x156ea6290)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x120810)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13d8ca)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x12d8aa)) (leaf 0x1b634c49853)) (.fork (leaf 0x16a2644a893) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 0 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13a25446885)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10a60d418)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdb5af24a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1021f43d85d) (leaf 0x1458da)) (leaf 0x1141f7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x11e88c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12964b276)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0xf15db3b4)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x10e18d) (leaf 0x1578fe)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb6d662ca)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x118e2a26c)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xe55c3250)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x12621441803) (leaf 0x165ec4298)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x122814)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x134e624c2)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xfbdf025c)) (leaf 0x1c23646b899)) (.fork (leaf 0x13225c49817) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 44 1 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 18 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 1 7 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 15 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 51 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1d638c35863)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x105603404)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd7da8248)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x145e84286)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xbe57523a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1d21e434849) (leaf 0x125e44274)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12b826)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x19a23445885) (leaf 0x181efc2a8)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x11a884)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114e22442)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12789e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x15eeb6294)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x121812)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13e84c)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf8dea25a)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16a2644a885) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [60, 36, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 70 [69, 66, 102] (by decide)),(inc h 59 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe3dc5f8b7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x10de14426)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xdd5b324a)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x150e9a28c)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc4581300)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12c651278)) (leaf 0x3d83f0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0xf45e1258)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x2b9)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb956b2d4)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1388c0)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1298a2)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x16ced229c)) (leaf 0x1fa3b46e8bd)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd259d338)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1408d0)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xfedf625e)) (leaf 0x1f23846c899)) (.fork (leaf 0x13225c4a889) (leaf 0xf21a41c829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 45 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 35 4 (by decide))⟩,(low h 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(start h 4 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 126 [118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1ae34c2b853)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x131832)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd65a5246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x142e7e284)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xbd5732e4)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13a844)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xed5d3254)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x153876)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb255d2b8)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x113e2026a)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe05b9370)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x15b6af55c)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xca58d240)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x130e5a27a)) (leaf 0x1131ef))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf7de825a)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x13a2644a885) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(prev h 48 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x17a2ec4e89b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10c611266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x14685c)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12a64d276)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x12c828)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x18ff182b0)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xb7d68236)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11ae2e26e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe6dc6250)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x1696cb29a)) (leaf 0x1fa3d4768bd)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd159b244)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x13766727e)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x12f82e)) (leaf 0x1f23646a899)) (.fork (leaf 0x16e2644b817) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 63 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 52 7 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 38 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1021fc3e87b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x107607262)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd9dac248)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x148e8a288)) (leaf 0x3ec3f87c0f71e43986b076)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc057923a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13b8c6)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf05d93b0)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x15687c)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xb4d622c2)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x116e2626c)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe35bf24e)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1626bd296)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xcdd94242)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x133e604be)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xfa5ed25c)) (leaf 0x1be35c69897)) (.fork (leaf 0x16a2744a885) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 43 5 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 1 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 50 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 21 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1e23b4688cd)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10fe18268)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xde5b524c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x153ea028e)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xc6d8630a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x12d653278)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xf55e33c4)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x63e)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11c888)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11f637270)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea5cd252)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1706d95b0)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x123896)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x13be704de)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x130830)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1021e420839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 19 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(finish h)⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 31 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(prev h 54 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 39 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xfa1b42e84d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1035ff260)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd55a3344)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x141e7c284)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbc5712e0)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x122e3e272)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xecdd2254)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1528f4)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb155b2b4)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1358ba)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xdfdb836e)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x157ea8290)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xc958b240)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13065927a)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf75e725a)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x16a2744a893) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 3 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 7 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1d232454889)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x133836)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdbdb024a)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14ce9228a)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc257d23c)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x129e4c276)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xf1ddc3b6)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x158880)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x11b886)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1378be)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe5dc4386)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x14d8ea)) (leaf 0x1fa3ec5e87d)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd0599244)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x13f8ce)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xfc5f125c)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x16e2644b887) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 44 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 5 2 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 18 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 63 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 21 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1021f43c875)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x106605262)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd8daa248)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x144858)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xbf57723a)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x126e46274)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xefdd8256)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x13a24446885) (leaf 0x1558fa)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb4561234)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x115623444)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x14b8e6)) (leaf 0x1141fb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xccd92242)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xf95eb3d4)) (leaf 0x1b235c69897)) (.fork (leaf 0x13225442815) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 18 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 66, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 50 1 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 8 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 20 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c2364688c9)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x105159) (leaf 0x10e615428)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12681c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x1478de)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xc5d84306)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x12ce52278)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xf4de23c2)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x2bd)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xba56d2d8)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11e635270)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe95cb252)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x14f8ee)) (leaf 0x1fa3b45e87d)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xd2d9e33a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x13ae6e280)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xffdf825e)) (leaf 0x1c23644c859)) (.fork (leaf 0x1b22644b889) (leaf 0xf21d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 6 2 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(start h 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1ca38c32863)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x104e02262)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x124818)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1438d6)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x11d80a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219424829) (leaf 0x124e42274)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee5d5254)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x17e6f52a6)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb355f2bc)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x114621440)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14a8e4)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xcb58f240)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13165b27a)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xf85e925a)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1aa2744c895) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 58 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x17e2ec5b8b3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10d613266)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xdcdb224a)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14fe9828c)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xc3d802fe)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13c848)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0xf3de0258)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x2b5)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb85692d0)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11be3026e)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe7dc8250)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14e8ec)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd1d9c336)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x13866927e)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0xfddf425e)) (leaf 0x1c236464899)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x620b414825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 45 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(start h 2 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 2 3 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 22 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x13225444885)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10960b414)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x149e8c288)) (leaf 0x1111f7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xc157b2f4)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x128e4a276)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf0dda3b2)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x188f0a2ac)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb5d642c6)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x117e2826c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe45c124e)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14c8e8)) (leaf 0x1fa3ec768dd)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xced96242)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1346614c0)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xfadee3da)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 7 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 34 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 18 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 61 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 1 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 21 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x119802)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x110e1a268)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xdedb636a)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1546a1540)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc7d8830e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x12de54278)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xf5de43c6)) (leaf 0x1b635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbb56f238)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x139842)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeb5cf252)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x15226444885) (leaf 0x173ee02a0)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd45a1246)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13ee764ea)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1015fb260)) (leaf 0x1be36c698cb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 27 5 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 46 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 19 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 55 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 40 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 2 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eb26a5c45d08da33fa6a4c7b30b5e16dc3da81d303e9351e3a1877c9a8b1ac40628d3f822203fa685cae51a162b9a697c9eb1a1227b269ccd35126234e46974d359a6234d469f4d399a6a34e44844d319a8634c44754d359a6234d44774d4391c623946a0cd410f4e0f443d24d4180ce1e8c1eb87a49a7f241c48789169a6334c45e188da9a6334c468288ca9a6334b469888ba9a5b34f469688a89a7b22844518d3780961e9c1cf80470f4534ee5df8d3b12fd2efe4b88d0f12e534ee69d896112dd34ee6838d3b12bd341e4a88d0712a534ee69d8d351a7225344a7893712722efc47689091a5e24bc699c91d0fd6247a697c90f12312efe49c893711c61fa44724d399a6a34e44794d359a6a2f0c46e4d359a6a34144664d359a6234d445e4d3b9a5a34ea698cd2d1a6222aa696cd2d1a56225a696cd2d189a34a4440888310f221ec435885710a21f4c4294d3b9a7634c469a8d391786341449a890f123224cc48f891d115622f446688dd11e6242447688ef11c6239446d88cb117622a445088a3010e108c3d34d399a722f0c46f4d399a7234144674d399a6a34e445f4d359a6234d44574d319a6234ac44c4d319a5a34c44434d2d989a34b44364c4d90ca34044334d3b9a76243c48d4d3b9a7634d469c8bc31a0a34ac696890b121a23e447d8c4d113222bc45f88cf11be23c447988e511ba233445e88ab112e2efc436888110f60fcc3d24bbf90ca2efc4334c4d9a6234b4442888710f621b462688669a7734ec5e18d051a7234d46958d311a5a34a447a88f711c6237c46788bf115a22bc4508899110a221c43c886f002e214442b4d359a5634d444d4d2b911e340c4484d3b978634ec4704bc391a6343446a4d3b9a0a34ec4684d05918634144624d3b9a7234ec4604d399a7234d445888b31142226c4478bc3112134ee69d8d39116934ee69d8d2b113d34ee69d8d2f111934ee69d8d3310ed34ee69d8d3710c534ee5dc8bb7109d34e66958d35113934ae6978d2b111534be6998d2f10e934ce69b8d3310c134de5db8bb5109934d66958d31111134ae6978d2b10e534be6998d2f10bd34ce5da8bb3109534c66958d2d10e134ae6978d2b10b934be5d98bb1109134b66958d2910b534ae5d88baf108d34a65d78bad1089349e5c187b71701347668e8a889a4b34745434d239a3a2a12690cd1d1505347e5408d1d8f5e29fa68dc0091026002a68cc0091022002a68bc009101e002a68ac005101a001a689c0051016001a688c0051012001a687c0090fda002a686c0050fce001a685c0010fca000a684c0010fc6000a683c0010fc2000a682c0010fbe000a681c0010fb2000a680c0010fae000a67fc7b90f621f2a67ec7b70f5e1f2267dc7b10f721f1a67cc7af0f6e1f1267bc6a5001533d6351800a99e71a840054cf18d3e002a677c69d001533b634d800a99d719e40054ce98cee002a673c67500153396339800a99c719bc0054ce18cda002a66fc66b00153376334800a99b7199c0054cd98cca002a66bc00b0cc6002266ac00b0cc20022669c00b0cbe0022668c00b0cba0022667c00b0cb60022666c00b0cb20022665c607000d33263028006998f180c0034cc58c02001a661c5ff000d33062fe8006997f17ec0034cbd8bbe001a65dc5dd000d32e62ed8006996f17640034cb58bae001a659c5d5000d32c62e88006995f173c0034cad8b9a001a655c5cb000d32a62e48006994f171c0034ca58b8a001a651c0070b860012650c0070b82001264fc0070b7e001264ec0070b7a001264dc0070b76001264cc0070b72001264bc5a3000532562d080029927167c0014c918952000a647c4a70005323625280029917128c0014c898942000a643c49f0005321624e80029907111c0054c81888a002a63fc443001531f6220800a98f710fc0054c79887a002a63bc43b000531d621c800298e710dc0014c71886a000a637c433000531b61dd800698d70ee40034c69876e001a633c3b5000d31961d9800698c70ec40034c61875e001a62fc3ad000d31761d5800298b70ea40014c59874e000a62bc38f000531561c6800298a70ddc0014c5186ea000a627c373000531361b8800298970a940044c4985460022623c2a10011311614f800898870a740044c418536002261fc299001130f614b800898770a540044c398506002261bc281001130d613f8008986709f40044c3184f60022617c279001130b613b8008985709d40044c2984e60022613c271001130961368008984709ac0044c2184d2002260fc00904ce002a60ec00904ca002a60dc00904c6002a60cc00904c2002a60bc2470009305612280049827090c0024c1184820012607c23f0009303611e8004981708ec0024c0984720012603c2270009301611280049807088c0024c01844200125ffc21f00092ff610e800497f708640024bf9842e00125fbc005042a001a5fac0050426001a5f9c20d00012fc6086800097df042c0004bed817200225f5c0b700112fa605a800897cf02cc0044be5816200225f1c0af00112f86056800897bf028c0004bdd814200025edc09f00012f6602d800497af01640024bd580ae00125e9c05500092f460298004979f01440024bcd809e00125e5c04d00012f2601e8000978f00ec0004bc5807200025e1c03700012f0601a8000977f00940004bbd8046) (q (ReplayFast.packedGroup 6 0x3c161fd8dc507161eca781c6090c5a193a780c199033e1eb477fc5470f513bf602480929c9301fc7248cf89df7193c659864a9df3148c29e85669def05f43d54edb9db61c5c3d44ef58f4e010c04a4ef38b5e16dc778c2030f692ef661c8cfc9ba318746e84bdf8f462f7c3e0802b177a0072777c0e119f93bb621887a69dd70afc0ec8e229dd30acc1588ebb0dc13b9e69b8041008a39dc3da4ee59dca0c743df4ee58e8a1d443de83190f553b8e16082fc9dc31eec3478deb0e7539660ec81dd0f661ed43488e589dbf08143da4dd59baa05fa5e7cbcf0fa2359a76ec73b0f753b6e6f582db0f752f3e3d18bcf17aa006a76cc09b0f4d3b5e3da8ed30b621ecc0e982031816082276ac4030f493b4e2d982110f65303e5e78bd51ad21e925fdcbfb181e2f3c67c4ed1845608b4767c7330f753b36348868f0f6608ac3dd4ecb9d363a0c6e54ec982aa1ea2763c303102a0bfa762c6950d1e3b0e17f87ba9d8312e425f8ebf82fa1eaa705ce0b0f7934fe0638d3e9d7b096c12a864b1d7716bc3da4eb9819a03443d18eb786fe121a75ac2c50df21eea759c7a7012e05bc0814eb183a6080a757c7bf03220b446e04ead8f4e10b4411842a9d571eec34687329d53024c3d34ea78f5212e42a885089d4b06440c281930f7e1eac3a1879e9abf357c3dd4ea38f7e1d0c29e879e9d4308443714e9f8f4e10b441484309d3b0d740e14e9b8d7a1adc67f4e998c96193430b863119f53a5e0a987a89cff1ef41588e7e9d2b153422f850c9d27102420987c29d23062c0e44df388b637ca747c7bd05860d02746c7bd05860d0a745c56f06d13a263de8359061e3a1e1a1880706813a160c581c69d071b0435d8cfe9d0306640c58e5509721eaa6fac7a91bea142273fc7bd0492397a73ec7bb0de21cca73dc4c50972394273cc1510f51353e6a787ba9cef1e9c30d84289cdf39bc5884e6d9cda2d6273ace6f162539ce7378b149ce339b45ad4e6f961a344c5874e6d96aa34645ab4e6b8f5206440a84e698f7a0c5c1a04e618f5206447304e6783221ea40c8818b03321eac25c85069c4f389c5924e659c4e2c9a731ce2716513986168815099631e9c214842b1962318467d4e5f861a0cfa72ec3591aa21efa72dcd1704dd39662d686af1caf12bc3704e558a3a1eaa729c3c707be33ea728c1590f51393e31486270f7a095c3da4e4d9a220b0410d4e4b83fa1eca724c41901021eaa723c5630f59391637886f91c870cec3de4e418ac61eb271fc1fb0f6538f620e842119f538ee0fc87b29c7314dc2b44d539aa61eea71bc3410f7938d637886f91c670cf43de4e3188d2037c3d44e2f8a66158a716c0ef05560402715cd17055e09ba714c60b0c2a33ea713cb211a2a2c8a712c37f089612426e4c4991b91388e145826e9c4330f4624810498870d3462183509c3f045c0a44e1d8e721eea70dc47d08a2112470cc6e30dc2339c6768cfe9c2f0be434c87329c2b18d467d4e138c1e188467d4c8b8f7e1e7c3ce8c8b192e1f0a708ccbd07d232e43d481911c1f1e743df4e0d80821e8a705c2c10675381e68b86ad1c0d37fe3df8799198a1e7a702c18b030a38146ff4e09986633f2703c5790ce138163df86f10f521c24342873d0be61e926ffc18d030a062c34787bf0f521c246df8dff19fe1cfc35b879e9bff1efc35e87a90f7e1c2423386f10e7a1e643cf8cc50bce37fa701ccb91c03317c67d4dff8f52142428184bd1bfb32e467d4dfb8c5633ea6fcc7a90bd617946fbccfb097a0f842834df59b7e37ce2338cfe9be31d043ce4def8d061a2c67f4ded8c5618343284deb8e221c2c3d482df0f7d37a612d82550c9616ac3da4de78d2616c43704de5870e121a6f1c2570c3a0cea6f0c7bd0de21e026efc7810f79377606a80fe9bb70c443a887be9bb304146ebc0e91bab03bc67e4dd38f561d2c210851c9ba31e9c30f8619012e373e02487b49b9b1e941f083c307fd372e1a987be9b93126c0758cff1a3233f26e3c6bd0cfa1ba26e2c7a5005a00cc3d18dc387a60fea6e0c3510f7d36fe3d4845b097614226dec5b10b6e1ecc11581e71b6936ee2d88d4904561eca6dcc5630f5936de39c87ba9b6b07fc3d94db397562eea685cd0b15dd36c66858aec9b5f342c5754dad9a162ba2697cd2f13f136ae69789f69b5334bc4fa4da79a5e27ca6d2cd2f13e1368e69789ee9a7734ec4c84bbf977e25f26d0cbbf12f5367e5df89789b3b2efc4bb4d9b977e25d2683cd0712b93666683895a9b2f341c4ac4d959a0e255a6c9cd0712a934e669c894a9b2334e44a44d359a6a24b26c7cd35125534c669889049b1b34c44814d439a8623a26c5cd4311cd2f0e5e188d89b132f0c46b4d059a0a23226c3cd05118d34b669688b89a7b34f44534d859a7a2292695cd2b1129360e6958892989b31344354d81989a21a2694cd2910b135fe69488569afb2eb44214d7b8f721d4a6bcc7b90e3535de3dc87189aeb1ee43804d738f6216026b8ccad0c1233ea6b7c64b0c9a32b441e8cfa9adb15a43d64d6b89e2055a6b4c37f0712359e01087a29acb0b443d44d5b82ae1ea2642cc8f190a1ba435586a71ab5358e0c281569ac31eec6afc6f10e7535762d886e29ab711642308cfe9ab31ac43744d579a82018c1fd83810f4535563dd8d538de21cca6a8c7bb1a9f1c2439a4d4d838e) (ReplayFast.packedGroup 6 0x2efc4c74f679ece2e227b4cf69171d34ee69d89a8a01715ac2b384b7039937ae1698deb0f7540263dd85f30e71401e15a82b919f9373e35886af1b9e0402802c6b10d5e373c07f500386c20d7c3e1500180920ac407f4fff9e1e05f27feceb505861cca7fdc4b50dc13fe622787a3008237727fbc3030f753fd622b844d19fd3fce2f787a49fe3122463c84869caf1a3c72b4ef39de617cc3d24fef9e5a1a3c3704fed8d1e3fae25784869fd33cb434784869fcf1c2476e4fe59fb635127f1c44f1d6d3f861bf87a29fbf0e141be87c29fbb1e9424484f508053f6e69b804908513f666748cfe9ac7358c3d44fd785aa0c227eacc6b19f53f4e32784290856331c7294fd182b606140e44fcf830a06343df87a90e121e72645cc7f19fd3bce3dd81691de53ec66f985049f93113c22987a3008204027ddcdf309213b6e315864e9f831a1c74d4fb38f7e0c3c3d54fc38bc638a2779c32b064a1eec119881d05fa0c0c1498ef30eea19243218fc30dc13bce3dd823306560c9417e8293060620747798fb30eee3f046238fa90dc6191c76d87bf061e1eac7dd87a49db73b6c1a487a0988f0d1c3df8fa31e853f063dd823306560c9417e881d06060a4c7d986af0f6a0a2c142832f06623f040248c4719fa3f247d886e29f931eec119832b064a0bf4198832f103a3e8418182931f661b7473d8fc90f453ece3758f490c8e3f0e7e28fa89de73bcc7e187bf061e14ac3d54fc38f7608cc195832505fa0a141458ef30a6a1e9c3b8877705263e8419783311f8614ac3d54fc18f6a01247e04fc3862a33f46878e9b1f8612d47d48dd902e2030422981030f46012470387b49f871b8473d87a308aa1e941bf84869de71eec119832b064a0bf41458285103a3bcc3d5830f062a1efc67e8d0f1d361aac37d87849de71eec119832b064a0bf414582851f4220747798173061e0c547d487bf19fa3f0c6878fb31d361bec3c24ef38f7608cc19583250606207477986d309663ea43c283471f8a329c3df8cb30c561e5c31c8cfb068e1efc76d84c30f4a3f3428f8e5518ae322c630837d08053f366318c671ca93f2e3d484c907c2141a779c7bb04660cac19282fd05260a2c14283031f423f0c7d986e10c8e3bca7d9c29305160a1419783310d5e1ed40248fc1188e33f47e487a303a60304101810103e63eca7e4c44f1f913f067e087b49f933adc3d24ef3903a193c7e28ef29cf716bc3da80431f7d3bce2d787b50b6e0cbc195881d066201247798207039e304c6238cfd017e04040758be517d239ec0a48fc780be33e273dcc07059e39ec72887bf0a9e147a7e2c3470f7e3b6c7d1879c9f873eec3d24fc1840e07c41024fbf8b5e3bcc7dec1d30f693eee3d385e30bd23ee41e6842c9f73103c20b8cfa9f6f11547034fb5818204047d9cbeb00393ec625a80ff17c2040a7d7ce9b1e913eb622884491d353eae06687a29f5312d425781c89f4f1e943d3842d085231546388c5b0f860df42018c5309113e961b687a29f47064c2ac87a89f431eec0b6829105f93e7e3d48cff1be613342844f9d8c323c9a7cdc7a300321f3400e4f9987fa1e926c8c7a3019a052269cc7a507f63bfc1e78f369aff01f467c4d299be61422683c90f122934ee69d8bbf977e341c4b0896c989b31346948d7d108220fc6bf88510f9e214a683cd071a72363c48f891d1b2224dc3f589389f2f27ec79689fc9f2b3e543d58f970f5a299c0c68a649f2b3e543df8a670aa629927cbca671e1229927caca671e0229927c8cb031a222c127c9cf930f6a3e443de861916593e467c887a71656096c5964f939f221e9c596825916553e465968e4f16553e3e5a68d17169d3e365af869516b93e2e5b28d1b16cd3e1e7c387ab1f161ef45cb8ddb17293e2e5ca8b971f0e3e263a687aa9f0f2e5c7728b949ecf2e147b387bb05962e1a7b3cb85170e3d9c37987bc9ed32e2c5c68f691ee33b6c3df4f699ed23dc43dd4f85878233ea7bcceb51ef13e0e5458571151938763848e1c9f0303340804f7f860e1fe417e4f7d8a0e1ea27bdc7ab083a130c72a4f798ede0cea7bbc1c50f593dae3d585371ed53dd668a8cfa9ee712fc09487a89ee32e2c1698b8c9edf2e8c5d24f6d89721ea27b5c4b91ca93da65c58deb17193d9e5c28eb5170d3d963de86251e4d3d8e3dd816505ae0c027b0c17f0f553d7e5eb8cf89ebb07ac3e04f5b8dca3d6641686ea9eaf0ab467e4f558d1e1ba27a9c0cd0082041a7a8c8f907d623ea7a7c1070fba04127a6c99308d226527a5c4650f853c6e78d81049e931a543744f4782d21eea7a2c3690f453d0e3df8edb1e7d3d063c187bc9a7b05a434787ba9b6b07dc3e88db49a5734ac69e4f318f4e01047984f3f8f3e1efa79eca8b0afa2a3279dca99153607940f687c09e573cac7924f398f4e3aa404b80691e1d3cde1f083e919f53cd6375882d0dc93cce0218f3180c63aa2797c7a10f7d3cb608a84b10f593cae3da88250b393ca63df879b10661e82793c77d0f793c962cc87b49e471e6c3df4eff87fa1e92784cf091dfd3c8616582c31e3f1dfc3de4f1d8b62192a78dc7d502053c6629e85450f56045c3d44f178a121ea278ac041018203fa789c6370c9d3c461c38697090d3c3e039807919f13c3606d80d919f93c2e19f87bc9e13067429f87aa9e0f1ed465f8cc30b39))) (q (q (ReplayFast.packedGroup 6 0x3e327e9cefb1fa536766ce90131a0e40427e8cfd10f5931366268d2c9b1b31346c64d31989a34c2818cc4d2061361e6268d86a033313480c5017989a405a736cc4d1cd939c66268e709f1b31347c64d9d989a3672809cc4d2025404662690109a5731346954d07989a341a6c4c6410c7d2f0e36686ca9b171b342c14d438d9a0e926d1c7210e3d40fe1708236a07b1d5438e4d358eaa0fc2698cd311a6940c669889269b1b36348184d2b9a56248a696cd2d124540c669689289a0f34b46834f879f0e2e7a7b4cb7b1ed140765bc8f68a02b40545b9501ba0364072817d01b1679342e5688d0aa01b2b44806500f959e4032739caad157d408e5558abe9a3b347454b5029a052408a731ce631ce53e2e50d8a249a5f275c6974d3b9a7626fa6cccd3b1379363e6c78d989a6b34d47c54d2b9a56244a696cd2d12253e565d08ba49b0321446c0503390a63602693c8511a4d40864298d269f1f3e3c5b8501da03a2cfa80fd01d16753e467c88b389a5b34b447f4d319a5a34c2695cd2d1a553e1e5c98f869ed32dfc7b45015968e405280dcafb2035342e5718d0aa01b2b846854db195be36c2737cadd1b6136be56d8dae9ceb2b646d74dad95ae36b268eca7d1a39349653d8d249a4729e46914d2194ee348268fca751a3d408e52b90229ce72954811502594a64092713ca512049409e52790269ccb29348135035949640d281bca49206d40a651b90289cc728d4814502b946640aa7c9ca31205540b6517902ca07328b481c503b945640ea6c3ca1d1b0e283a80ccd87142534be4f48d2e9b57279c6d54da993ca36a26d2c9e31b51369e4f08da6a02f405c6d24f9793ba36926c3cd871f2d405e4ef8d879b0e2712736c9c91b0f361c4d64e719362361e6c389969f1b266c6c3cd87130936766c389889b4325ac6d04d9f92d2367a809d0131b39366e4b28d9c9b0f361c6cd50139b0e259a6ccc9471b313e2e4a28d989b2f250c6cb4d959282365a808d0111b29364e49e8d949b0f361c6c95011927e361e6c389209a0f361c4924d319a62341a6c6cd8d1a0d361e4888d8711f934ae6c38900989b31346954db3974e36ca7b3cba91b65360641f8d809a4f21046c04f699ed2349c7b35015a02a40427c7cf8f1f15405680a90129f1f3e3c7c65015a02a39c27c7cf8f1cd940565a590149f1f2d247c7501ba036405a80ed01d20313e467c88f92a037406c731501da03a39927c8cf911c4d406e80d8b1ea03b407458e4f919f222c6a80dd01b1ce5407680e8e749f233e44737501b9602406a80ecaff20393e4657e8f90a047408c8065025a04a407a813d027204140d681a9032a06f40dc7ca4d2f9a5e403a6d5cdab205d36a66d490309b4f369c81e4da59b4a40fa7cbcf9713b6368a6cdc9631b35364e49d8d929a5b34b46a14d879b0e362a696cd2d1785361e6c38d889a5b34b46824d879b0e22dc6c2887d1b0536066c08d7d10a93e267728f88a1c317c43d94eeb8de63ad43de4fd39fa61e9a782cf050f493a666f68e989c37120470d4fcf83163f3a7cecf9d0f79345e68b8eea9d73031475c4ef99df21eb274ece9d0f59437e74887ac9c47345c71150dd8ac61eb272ec35d1cb9436e69b83a09a9316c46a44f7f9efe1eea763cec70f7543662b287ac9887310c3df4d019a02009a86bc1810f5543560bd87aaa1a7343c05d50d1829e1ea2867c34d0f7d433629087aaa197159c3d64d099a1212aa864c5650f59431e28b87aaa18b14643d550c38a361eaa860c2090f6942fe0fb87b2a17b0bf43dd50bb8f321efa85cc42d0f4d42de00e87a2a16b006c3d150b38a061ea2858c7350f7542be28f87aaa15b14043d450ab8a161ea2854c5090f51429e28287a8a14b1dec3de50a38b361ed2850cd0d0779427e68c867aa13b344c114509b869e1efa84cc1790f55425e2ce87b4a12b345c338509386d61e8a6bbcdeb1aed35e66f58d78a123072c3d6508f83921eb2846c3070f75422e18087baa1130c143dd50878e661eea842c7370f75420e0e187aca103071c3d6507f86861ef283ec42b0f4d41ee21487a6a0f310bc3d3507786de1e8a83ac0970f4d41ce1fd87a4a0e310043d2506f81321e9a836c2070f6941ae688821aa0d3082c3da5067812a1e9a832c3ff0f49418e00f87a2a0c300643d14c8b99ea322a82fc7a70c3a10b26e4c0f31b91417608e84cb0f51416e3d58c7f1902147a82cce250f49415e06680fea0ab040c07f80ef01d2308467e4fe982223fa2829c3830f4941462cb87b4a09f0d641ae87bf0f761c1439a4ddb9dca376c3d5504d8f7a1bc43bd4fc18dc23f04372504b9a22174a824c18503221eac3a187bea08f1b0c36287c2a08b16c434886e0a0871eec1ad904185a23fda645cce919153dc66f9848e9bd737ac7b84c4d989a21fa7cbcf9713fd40fe7cb8a00a07b3e5c501503b947228ea81cca39147940de52c8a5aa06b296452e4f959f2a29a2819cf9514d53e467c88b069f273e4c5974f8f9f1e2d427c6cf8d16c13e2e7c58b68a0633e5c502502f9f2e281a816ca39147d40ae51c8a40a05328e4521502794b2297a812ca5914c1408e52c8a62a0433e54536501f9f2a29ba80ecf911611406e7c88b0aa0333e4c59850179f262cca80acf8f16a5404e7c68b62a0233e2c5b5500f9f2e2822806cf9514e13e1e7c38b98977f) (ReplayFast.packedGroup 6 0x2fc08352538c9e20dc32851efa3de123a8c2d1850f51318683d8c6120f949460229056a49f31543e1524d994e32d47dc524ba00e372a924c6e50f16193a7dacfb50f45491e8bc8dd5248b0a148845243850a0b3476151778f5604948bb5197850a0a2c8cb9054a48345e490b8dd4a47f1ca485451cfa09206148e7521b9682486a6eac7ab243a045c6ea523d81de3d8291dc1d91c4548e60ea9094a43b0abc90e52378f5a1b8c70d8fad0f7e0d6c9189081231f3a9c8c752359536200454c52339516077c54652318f5a0d6c917c191210148b60c29080a45737ac845521785ae485a914c91f08322472913c9c31b922702912c2cf19f1488e0808e2d01d233f2910c3672095416e12f825d19f1473e8e7905b1d4a487e6758cfea43b0a2c16380cf2295486e8da900ea43341541558cfd01d203040835217850a422a90acac3100a2b02909c6390c9d48461458cfc9f6f1a1c7db4f5999ae1adc7ac8fc0a41f37ec3274d818f7e33fc74d87131e7d349e69383631b01483635b8f42a4172a2c2b98a8ca41342fc3ff8e3a9a8f1ef42958d46a40f0a1c67e52058c8a3cba901c2d91d9148062bf9094a3ff1a043438cfea3fb26546a58992a3f701f483a51f99bf63c8a8fbca9b03d22a628fad1d31e1e41d28f9cd131e1d47c68b9848aa3df209c24851ed822e356a8bfc7bd209206148bf8f1ea3d71a9c369882d1e863cfc24591731a9633ac6b1905b19fd47a68b9848b105a47728e0d1c10f79479e1649144a3cb3c3c83751e3988a33f28f0cea90fd60272837ced90fb641ba8efc28519f9477624884870d0e37ca8edc491105a122a8eccf0f2131475e01f80771db1475630f86190c3a3bf43da51d38496094467c51d18e921cfc8c85059a0b21e8a8ccd049032646628e7d05b1fb14736228844919fd472e2438ff108a23b2a8e4c6a70d5633fc2248f70a38f153c38490a8a38b343c80351c39a96356a8e0c743237f14ac78f51bd8082415a8ddcd4b1a363bba8dccd1319f546de3868edca36b2cd431d8b36987f30fc83451b38d0642c28d8cdfb1c1d46be7248ebea35b3e8c3df4ed39da63bc28d5c73f19fd468e3df840f23463ee28d4d1a319f537f66638dfca34f18943da51a59a6e03fa8d1cdfb0e0e383a8c9d1930f7946862f085e71f71467e208841b1c9234448ceccfb0bc244f28cdc11d022e43128ccc11d022e39528cbc2ab19f946561ed87a2a32741240c28f1f0a5a1eaa8c8c7bf231f062c3d5518d8bda3c728c5c5af1fdd46263dd85e1216232dc32851878f0e19428c2c1850f55460e7dc87ab19f6045c2088ebea303106c2088cfaa2ff14ac3d5517d891e2084244517b9a6e41e28bcc7ab023e45de0748f60a2eb16a43278c970dd545ce35386ab1be545c60ea8fa4a2df1e8c3d383c520f231a483b5161880e45828b6cfa3212145ae84887fd210545a680e8f86a2cf102c20a87c2a2cb2a2c0ea8a8ca2c7270c07889c0a2c310343e1515f896616d4370515d83a60114830515b8f52332c39f8cfb1be6318c85351598f5213348538c5f18c642e28abc6431c1d45563248f26a2a7331c67d4f4b88be3d2a8a8c45f08ca3a4a8a7c7a91e6e33ec26490aaa29b14f478c87ab033a356a8a5c1d11cb5452624d849919fd451e66d8ecea28b073c83551438be63af26dacdb50f6544663d1837f223145066fd911ca27f16a4325513d9bf6194289dc7a7072a41e4206841519f544e61c490729adf32e46b75137837a36e289ac7a70a4a3ee474f51338b5e341a706c3cd07a638343d3513194163dcc506512f96ee3a0c5ba4c518f460de476a8c51222d44b64ca80dd132544ae3d580e9024a435a7aec1e31eb937ee3188dfaa2534194893c06f00da33e2777ce311ddd44962279102985b03846168c3909120e2485f51238f6a01147584fe19a82018c7f09072a243247c03d891ca23f3b2461b8e50a23b194441c864c9d633ac43da51198f464464325864d0c12184c3188cfb1f0a101488dcc65222d44663d188390b4a194431c862b0c623e14202911718a231943e18cfb072615dc7a24c7d98fa31ec85750fda1fa1ba26fecc631bf9445e3d18fa5104a41da88ac7091ef9444e6f9848897cf2f9c70451119a6e03fa7c2c3d51f09443e37f8e9aa21b1bd4344856d2129442e74d86ea9bcb1a446f2510985ae3b0a883c6a919fd3a2e74587a29d571eec2fc8eaa9d170e047455105980e3942881c37f1fd943be06290eea2030a3c1448cfca1ff2ddc3638b749c0f1bd43428e06a1fb20ec37150fb8b5a1ed287cce9b0dc943de74d8f22a1eb382c67c50f39c323b72878c1d719f143be0ae8148978b2f1400687c0a1db05b408881cca1d71eac874cdc9215d40be561858b1581403e5548aa5201e40ba873c7051db93fd602080490f6a1e8c3548ff4a05f2aec55b8acb158e39bc73a8af915ee40bc80f8b452029439629b85451f65438e69b81009afb0c2c18a8d838f7e14f43d54d858f2642c2682c5490a723eca696c02d0f45414e01790530f45404602e806519f1341e3268cb71add404e11985f50f753e363d283871dfd36761cd87c2a0772a3c54e4d1f951e2a8281bd0371a3d361e6c3903aa02f405c5084f979f2e2842738c9af138d39b64d789cca033261c4cc4d9b930e267a6c9cd931b35361e6c39019202f405c7368e711b3a)) (q (ReplayFast.packedGroup 6 0x1eac94f92970f6a470412a86f1237d4a5e3dd87a50d5e450c3de529f8f76388472185f31aa94a763d2815b250a4a6416182cb253a1b3c94f8ec51d9a4a5c8bf8d4ca53f0b0c3de815b250a37ac16c8ea5252e420294ed27b02221e9494c82c30f7a1abc3da8fab1e423cb426e8486a5371a3c2f990591fe2487c39e51938f7a464c2999080a5331eec775868f0be63b3a94bc2c305923c843de85270a661abc3d591e50f694a5647c912711f54a4e3de8ddb20fd4a466f98e249d633ac43da528f81ae345a946ca8b03b62a32945c1d901ae396a935cdf324d54166247848922fa114c82c4fff9ffe1eaa82cc7a30086470a8b8c4ff24d746ec6ad52679906445a758c0431d6147063de82551c854a1e78790d499b30bcc7675285a4f60444942524181960a3c8a55077a0ee3d146328caf1bf54a1694287a524f606c425a924119b21a3c34087bb06ba0d6c3de87bf0d5e1a9c3da8cff1f564a1c22491dc9f5701241bf8fab23854a1e3d4868119b21ef43538cff1a1e1abc3da80490d1e1eec34887b3243a1b6434a8e21250e373c8e080630f4638942258c8324ce192a8e0cd0f0f6a012434787bb0d221ecc90e87bd1c3e052422487ab023612443a18499238214ac64184eb2336478493581d322e14a1e3d48d0f0f6a012434787bb0d221ecc90e869508a603342488c8324ce192a935c7b504a21a3c3dd869523a649bc766908aa4cf1e8c3da87bb0bee178c2f4908b0c9e3b6c16c8dfb1f0a34348e98fa503aa49bc03491e6a48349ec25a87a51c4249041ac835d0f7e1eec2f98ecf2162499c3da825524d61e8c1bf84e9090d490693d84b50f4a1ef435786ab0d4e1ed402492410f763ae48e18ff1091233fc67585f32161490693d87a5096a1ef48f6835b24821efa8f6c6af0f6a01248b984891d72470a920d27b0f7a1abc3da80490d4e1aac25a92850f4a38840d381b1248247b467f8e9b1a321b8c2d887b31d724a1c243848919d642c490e92230f5613a48e051eda4f61ef435787b5009212d43d28eb91fe2470e1c392870f6549be3da82d905ae33e48e98cfd04023b7a920c7a90f7a1abc3da80490d4e1aac25a85ef0be617dc3d9904324823ae49438ff1091233fc74d8ceb0dc6191c797528786fe4a1a920c7bb1f121d0c9205285a4f604443d2927b034e06c425a928519b21a3c34887bb0f660d7417187bd0d4e47fc9378063026a1e8c1bf844b1c4a47748e1526f8f7a1abc3da80490d4e49bc8b98e250f460334941844923b949be02482e324de4a0c09c844923d949be93780cd1a964162944cbd11d914a163d2928506ba1eec2f98ffca50b49ec25a87a50f7a1aac35392850f660e1c2448ff119fe33a42d886e2a50f1e8c0319282a50b49ec3de86a70d5612d43d281a703624a149438063026a1e8c1bf917d1fe245cc6a58cff1ab633ac17190b0a50f4a1493d87bd0d5e1ed402486ab0d4e12d43d281a703623ae49418ff1091233fc8b98d4b19d642c417181391ab54a160a3927b0f7a1abc3da80490d4e1aac25a87a51c4217cc3dd835b058e1efc75c92831fe2122474d8cff0dc6346467586471e5e488c3a187aaa5070e241bf91e98f46074c83051eb9a96123a836cedf0ffe41b293dc7a524f638848b68fa30f7a47ac1619272a3d71e9493d87bb1f461ef4710916d24e63ff436c864aa29b1a3c3dd52738f7a3af47214fa39c42401493b91bd08a61e8c7d187bb02d2420c93981cc9f470dfc34791030916420c8b9918582b61ea2710c2b30d621ef28b6d16d02d2420c0e692730f7a0b0c721907f0be617dc2f78255217a3fdc3d987b50d2a0a2c1428347188e1ab43df86d31d363ae46878e2119f949ce80286ab0d4e49dc8de84530f460dfc257927323ba149c8c2516d8be61eea827ceb9200949ae2f9918d24d6192a93dd27b24ee1ef41ae87bb0f4a17cc93a87b51076192a93dc7a524f61ef4159835d237a1eec3d1868f0be6451c827916d21d3114c225900119fe1aa43da516d8f460dfc24386dd0c9549ee3d2900508a603343d1837f24f61eec1ad916d21d21ea48b991daa1d31efc0b49005019a1e8c1bf86af0f6a012406780bf08a61a9c35590e91f46424429e85610a8a1eac24892631a9633f416b914ca1d31dac3ac87bf0d621abc3da80490206401406687a306fe033c22986a70d5643a493f91eb1e8649cc8ee91eda38612428b6d27b0f760d6c3df835d02d21e9480280cd0f460dfc22986a722da47b48f487a8a2db3e8c8b690911e3e15843c784870db2193a8f6c453019a1e8c1bf927f0d4e1aac8bf9091095e15ac8ee84910ec2149c6a58f4323da1eaa940c91f083a247293fc6d30d9e121a93ec6d11e4549ee3d29005019a1e8c1bf84530d561a3c881848b22e61ea40ad90910ffa061493687bf0f561dac3bb91c098db430c63590ae98d331a46368e54a2db157c8b6527986ba1eec33e904ea4ef03148025275818a4002617cc2f1ab5311e6ed8c46a4e71a9c802845323ba1244938d26d0f5143a608b811d0f561d0c874526f85c604c46ad526da35a1a9c8e751ad9e0246b28a3ccd9228d49ae73d87b2a4d3148c3d54efd84aa3bf2933c83b21fa1e4432a5265996e399a903c28d240d498e15580ef020549863da925f8b5e4976327878b1eb5496e8238f3ea4b30a341438dd8a4af0d6c3df525581d2) (ReplayFast.packedGroup 6 0x26ac69d89930fe22652698d20b1a6224e449b8d331b1d4856569921515a9453658b914d0f66404c58c514d962e17c458c516d96de38845b64bbf977e3e8e4c084531305482e3d2887b071221e269dc9a51a75363e8188d8ea2cb459490587b2a43f33048634ca98e0e33ea656ccad19523d1282cc38720e5451e9428e210f4a451c82c81691a7a487c7d1916d0f7a3b3c12d8f78a0b3451c710928520b21a3c3dd8e5d229a044482c8f2d228e1e9494286a723fe343c34787bb0d221ecc35787b5243a3eac024861f1c4218746e891d51e623504034805f0f463894225917319061ea47d281d51dbe49bc60a8ec51d9a33e282cd14d228e3884942921f20b239763de825b23370b0c7215059a29a044479687a5250a1abc35586a70f6a3eac82c8ff119fe33a437191d50c923f8290fc1111e5a451c3d28e21250a487c3de825b2336390a90fc6af0d561a9c3b487b51f56487a8a6d1470f4a38847d1916d24e61ef416187bb229a3ff28a3c7a51c42451c0b381691a7a056c0d887bb0f5246f43d1837f24e21ef42f98e5ca4e340148b984530915451e8a3811124e249d43da86ad250a165471080c501fe34dc8de87a30f4a0d743dd85f304b6446493c83d321d23d128a3d2710f4a0d743dd85f306b21efc942825b0d1e451c93c8d4f1d9e42c43d4870724fe44642748fe8a2333eac1bf87b50f46186c798527f9c424a143ba825b0f4a17cc3478ffd1c66376c65587bf237a1e8c1bf90e91fda121c93f9091096612b48d681851e4632fc6fd8f851fc2446420287b520ee3f342138efca4e31e9494287bd0d5e1a9c30f87730ed21ed40248d451f5649c4796920523fe18748ea8f311a821e8c2258491190213b2913d163244e1eaa902d2711e5a1e9435787b5009235147d592850ebe1da435386ab243e0d6c3df8ff1091233fc74d8ceb240a1b8a827c07d083a33e46898e28a43f3fc4244921f1db949c63d286af0f6a01246a28fab250a1d7c3b9861f0d4e1aac71091bd200a1e8c22980cf24e21eec1ad861d0c2a47546a0812f209e1b6c3678eb31fc2124476a8fc31a960f8c8ee8e509d671efc08191ad1d663c8c3d58dfb1b9231b2827d2850c2a187480280cf08a61e9435787b5009235147d5875f0ee6187c827909124da47c43d4504f895e413a936c7bf1c42040c35591ad1d6649b43d5848d1b921b4c63691f8a4e31aac3479103091642448b99270a3271b8c923c7910c9949ee29e856aa3331c1c85850098e124022942ce21250a466493d92930d5e1ed492386950d1e34f434886d9217a1eec3d982330c9549ee8cc8cef24f6044479691930f52388494292990f6a45f48b9924723fe1e947d584490921491e93d811123261ea49428e21233245f479691ed0f4946669429199248e1a543478d3d0d221b6485e87bb0f6608cc3255247a33249ec0888f2d23261ea47109285248e05a43d291ed0f7a41fc8e087b50d5220ec3568df3091e122491b84dd035243948055247a3261ea493d81110f763cb471092850f4a47b43de91431c8546668cc87bd0586466c3d25199a5321ed493d81111e5a464c3d4917323321a3c3dd8f210f4a3eac26e8490a33349ec08891930f523cb48f687a4a5331abc3de82c325321e928c9d19319de056c710928523324a4c3578f8920921d643da9081248e4a6c34a86cf0d1e1a448ff90890f66343c6f582d705a23a8c6ea529ba50a056c8c98cef24f604447968e2123324a4c35587590d5e1ed48249081248e01243d28fab20b23ae47f88cff1a3233ac67486e3253616c43d9921d24461eac75182d120864a764019088a48f1eec3478ecf0be61e928ccd19302b64a148cc86cf0d1e1a4436c87bb0f660b0c3de86af1f1241243da9081248e08cc32552478d221ecc34787bb1d8a491c6f582d11d45466693d81111e5a464c677815b1c424a148cc82c3058e1ef435786ab1f1241243da908100921e947d590591d723fc46e78cff1a3233ac67492230f561d0c75182d11b9649ac622811919f9466694c87a4a2fb1ef46ed82551e15464e8c9815b250a45f48cc87a5253a018c3d1927b02220dfc796844f090d4a5e3548fd921f945f63d2929d00c61e8c93d811106fe3cb48c98e21250a1eec3478fe922fa3fc466f92970f6a47043538cff19d617cc8585297a326388494286af252e390a8c9d29d028204d403187a300be01a46a087a502b63884942927b02223cb41bf919b05860b2c1638f210f7a464c35786ab0d4e373c3da80f71d4a1a448ff87b31a1e112c71291dd08ba31fc6418c811f4a07549378ec524d6358c76691ad19f2474c8fd90c69d4b45f47f88cff1a3233ac67492231d4a1eac2939080a3371eec775868f0be63b3a94fc81f20c94a760ad9285253a4a7c8cd91998d2a1a3c34886d9217a1ecc119864aa337466c94f929d24f6044479687a502b638849428eb91c3e05243d5811b23321ef4126825319f20b647698ff7045e49ca769d1430f494666357852b0f6a09547d58f1f09d2121a8cdd29f253a056c942919b0d2a1a3c34886d9217a1ecc119864aa3374a7471092851c861abc3da804923c249ec08887a51f561a9c3558f2d02b63ae482c8ff1090e387c0a48dcf19fe137422787ab2336466467487a31b9242043718e591da54a7e94e927b1e5a1e940ad8e21250a1eec3478eb91c3e)))) (q (q (q (ReplayFast.packedGroup 6 0x13b29bbc56b21963cb40e65375833a3c043d485590f7d4dce3d491291d914dc61bf87a30062418494181db0f6a184c82551959a6e012402287a7232a45fa617ce09185d4dbe3d285f320e54db63f78100a6d714bc6dc4c4d9a6e0124626907aa643186479351698a6615aa87fc7bb05223b0a7cac7bf1f2a43fc8b4506d8f6a3104625906c9b3b0e546ce53299c424ca296dd2db0f59393e72793210f4d4da69b087a8a6cf411c3df53658c224a629b1c3eb0f514d863d28f3720c94d7e30e8f1ca6af34dc9ab535d9c4241fa9adcf2d022236e29acc2d11ef94d5e727809120f54d566eb8106a6a7435c6248ebea6a334cc832534f9ec2305c86b534da4aa33f29a5cab1246a2aba9a4cf891e4d4d1e16c822b21154d163de860b0e823c9a8f2c7a71e72474c128805f23c94d0e71087592525453e8d69080a5bf4b7c8a74d9b8e921d0c6cd8df4a6831eb40b49082a67f37ac853533d82924b1e03592c6a677121c79684af21054ce676c87a725a633e403a8e54a66f1c346fa532b9c424caa99ac7bf0f52445438493339bfa383a6c1c30d062e360a917c15b245d45868b3916119f54cc63df90470f8618dc85d522f86b248ba997c5af1fdd4cb694187b2a65716bc72b5329a1f61b82993c2b10f694c969909284a6471e9c72792989ed31e942f283e920c93e96867909b05ba3e92957d2af0f793e3e7c78f68977f2efc4dd51bf977e26e2698cd31237d4c8630f825b0f7948660229218985b036c616500ba0161efa8b8cdeb22e14a5e3569296a3eb47d43d351cfa35a473a958d2b10f59413e03a904e98a331443d252e7a5ce1efa97ed2fd0f4d4bde97b87a69d0b3a143d6526da4da1e9a8f3c23123cd471e8e387a8a63f0dfc3d25243a4861eea708d1ad1c2141be83787a6a1c7114c871511188a64442703c4571c0d462e357918a9e8b1e8c1e58f44a63b0c4c1a2531ba0ee1eaa98ccf731ec14c5e16c8cf8a62b441c7f753138dee17ac34787090e794c463d5818b061e3d827a2c37f0f460e747a2530f9efe1ea2986c68f210d441e3569106981b3034785530b8b5e3f0435686a91d3647fc87e530986fe1e92983c6af21494c163a18e54a0772acc55a903b15614c0e34a908ca6031bc47758ff6a5cf066c97352ffa5fe1eb270ac62d1c294bfe2578db8a5fb0f6c97dc39d20f54be606387a29f0748cc7c187b4a5ef0f3483d52f58f6a4bce30d864aa5e337ec32b52ef9dd60cac7c48ddea5db1eb429b90caa5d71e941c392aca38b471474152e98f7e3c046e05009a0121eea8f2d1e50f4d380696f8e0121554b9e1688dcaa0772abc91a903aa5cb1ea479b90a6a5132f5c9444d7f80ea35fa90acf0d01cd36c66d8901b15ee36be73a8daf242a2b12971cf372155445688a87a8a5c3343467c4c798f561d0c8574f339e661e9a6b1c7bb02d6358c85e4ce399c631e467f52dfa15232f485552dd8f7a187479352db82ce4b660889082a5af30dc6198dcaa2ff1e9c299917ea5ab17cc3d24e698f7a093473452d38f4e3aa476c82531e1d4b4685e8bff21114b3e3d285ef18bd4b3616586f12111405630e8650981318743d3517f8c3a41ea6cfcd9f22fd30366068c091d5d406e57c901b203e4052965c3cf19f54b266638652a2cb17842f38cfaa30f461c78f5233a46645943d152c780c233e280acb45202946c63df8743236140fe81f80aa98bf41cc62f8efea58b187432551319416283489884c50f554b0e3d490ab1066429a960d12724054afe16b9088a57b0ac472152bb801e1e8a95cc5871be54ade3a087bea3e747cc67d52b58f5212e485552b39dde264a958c1632092423a957cf27214a474437d91faa55b1e941e69072a1f70ac487d4f7587c63dd26e9c7ab0972374a955c3e90f514aa677582c321494a9e1688ec8a54714dc29e92a2a54b410c3df4f7587da3dd489352a38f7e410c3d452a1859a0b5c3df85450f51353629b853d1b431ea46cdc2d10f7d3d5e1548f56989b0f2c3d34d6fa0f633047764c5f98be35ba697d27f0f4535be6b7864c9c132f947044dd5a0fa31846ea521b8a5e01043d34c3b8f7e1ef41858dcb187641fa8b6c3410f7945368a6916d2435403e8b6914d201d36666cc8d2ea417482c6264d8da4163632695d20b1a553e8e7d18d9a9a6334c46d05031a41640c280dd14d203540667d19018a02b45b480a4f8fa2da3e3a80fd14d203d3e468a68f909b0f3e8c9058d86a02f482c7d19016a2ff3e8c4c551bf9f4626325dfcbbf134d2fa65f48cfc9da700c424351fba35a37cc8e787a89983318c6608cfa9ac708cc8704c7f9c4203fa775ceeb05961eea752cdeb05da42c26eac64b1df6193c2f391529d471ea416b8c331ab54a6e75a875d1bb638da805cdfb19f61d3c70750f39cae337c879523785661ba294cc7a71f7242e28fcc0451a7d47c68d690491c21466e8cd87bca4db010c12a8ea89d671e942f983d922794816714913c9e573cac2c485850f8538266228e089dfb0f6c22784eca0ef1e9c83c882b20f549fe3d283cb24fd430e3d590c3105e431293fc37f20e543a669b80fea233076c2b887b2a4df2b0c2c68ac09f4b0c2c67e4c838ca63c9465c8cc319f5370e3d2837f1b85389605e80c919f92f865f08cfc9b1f1d2c7934d338f4e187485c8d3b9bfa194282ec12320ba1eaa6cccbbf1b32) (ReplayFast.packedGroup 6 0x4c84815c64f1df6478e6628cfaa6ff35346eb87aa9b674fbc7068c1b0b5e0f4c3d183cd07b20f0c6a0864f1df6192c9078e1519f617cc2f783f50f7e370484d8cc5198e1eec3d98deb059a0b3c16887a9264236cc7b592d31e0e38849bf8f1b20fe021489b82bf0a46375c86a4f07998a331c3d48f6b25a63c1c9f8d16d27e2419a783ccc5198e1ea47b58d150f46021412a82531d823c1c67c8f7d03b614dc77b90d517b2375c06990b49ed71eac2918f6a9e37388483f8f1b1e2a0afc8f14db38a624bfa60dc3d907862fa62d7864f1df6192c9078cfb0be61efc66287bb06ae4c863de86af0a624c829f7d3ef27ea1eb41ec83c30c3235c43de85e306b245043df53f58f5a0f641e185af1f46483c92b87baa7e70d641ae87bf0f7637ec2f98654a7df4fbc72786190f7a3ad471b53ef8f5a16bc84793ef1f464fcc27593f4988b17bc2fb8fa10f65472e0078d68a7e71eec1e183d9241e1efc79687a927e60b4475786951b96385432985ef0bee0fe43d98ec721fe121c24491cb08a246ec7108fc91ab631145f453f58f5a0f0c1ec85af241e423c79693f50d5e193c3258efb1c2a0fe467d909b198a1e1437284d90d7604448ee4fa3a7164e3a9fad3f51a363e8c3d6908f1e5a16bc08893918d2a0f0c1ec920f0d0e47fc6f9868f089212ec9f98fbb07e60fe485386531bd638546e04fa38f5a4fd43de908f07860f642d7920f0f7e3cb408882a91f461ab422886e7090e0ad49c84fa39a360f641e18f711be63f242448c4527230fe49c8909aa7eb1ef49f793f519fa3e8c8a187bb057e0ab483f4fa39c6e308c78553f59a6225845ce87bd079a24e4840890f1ea236346ca8d9f13460f0c1ec93ef07a635049fa8255010a0934129808f15a624749058d931f4626dc60d51cb87860f6490787bf1e5a0b447578e150ca61b9c9c585f721fe472a60dcbbf1b3244c49d98f8313aa306c68785af27922d048478f2d1b6629cc3d687a313b204440608dab13562df450c8f4d13663e2c80c89d11cda36946d38a17142a288c510902b205234749fb8fc11ede333c34a868f0d0e1a448ff93f3172244bc9138ab124de289c7c38e71205a40747cb9025143e349481c8a95204e39cc6918a93201e2a446909035148a375c08f8182999f343c2d78fc10f7e1e8c06086e72712333c7418ecb21360b3c70a8cf90ca6003c2f78d67216a1f443d953f79a1e388435486ad020247fc6f98beb1ad212229fac7bd1d6a38da667c7a3199e114484a91dd1bca15ec3d9803120c1472e3df83d907860b4475791cb1c2a0fe432953f38f761efc1688eaf1d8638542fb8652a0130d641ae90090f7d4fc61608f0ea7df16bc3d283c307b2483c3d287bf271e4e2c2f785f724861eca9f6c2551de939d63d18dfb228219343da8d491b76074c11893d8a0374ecc5548aa5157a2b2c7378d0b2036403c57b934b1ce937660628dd8a7d70b446ad53e59bfe33ea9f3c4af0a621ef412a93e70f760b0c8cd8e3306ba432441a87ab26d640049f28049028605dc83353e78f4a14c425787bd0d1e4f9a9f4cf0921914f9e75c9000a20b44146ad52b3a56626526d8d3b31b614f9602481029e7b1eb40b38111212144b63d2861d1bda4d841df913c9b632b246d851bf8f560484919c7ab00e63afa942c76925094a567a892950f5134a669487a8a41348243d94d99977e27646cc4bbf9a622efc4d092330f5246fc89689aaa46734c45df8f4d13413e0e7c187b324663cf43da53e399ae33446f991daa7c30d6c374878d0f7d4f7e0b182d11d894f7622992229bc338841588de09a6325846984c0f8062303c878d0f120c14f6e3d28cfb1e6e178c77f528d8bc633ea79ecf3d251a1e8a9ecd06317aa33e28fbd1f71e7601c467c515da2ba1e8a71dc60b1f864d826dac7b303a60a147ae8db51c76083c01487c0a7af3bac378907ea60b1eac2a79304a7ab1ef43d48f27279a1d2c67d8df3196e429a9e9ccb719f54f468d685371eed4f3e3ae9292a79b1ef43a48f26a5c71ef43d491ad255e464497153cb89764b0a819d033002240829e4cb351c2a2cda9e3c4210f5548d65548abb157a2abc91a8aa2a78b4a5c3705271a2e649c47968488a57b4af43de53c3856247029e0cff318bd4efe7f99072a5d71e942f792eaa3231d2c3a09190a77b0abc6eb53bb85221ecc3d293a10bde0e1c62f53b98bde355a7e3c0691f8d4ede35786e0a497492c3df53b59e3a1eca9d9caf30b6e2bc29d8d1ad2092383a9d7cdeb0e123b0a9d6cdeb1c1d4e8614893a0a757030c67e53a99c421d8c94953a78f761a3c6a753a5895e15aa9d1c39d264d4e862d887b2a73f37ac34a872b21114e7675d864a987f30fc77853878f4e41ec9c38e9ea73742946778f1ea6f3113c1e49378995741ec6558d6ea7330e2c3d24e75953e39d455c8ac6a72f0c3c83f53958d2a1cb485e522da45a1eb28c7c191231d4cde3d48cd3266d4e4e3d587bf26220c3c7048dca9d6b0b0c3dd8eb527261a3c84353938f7617cc3d24d2d9a5a47a29c8ce150ca54e3e2d7864aa71b1a3c87e538b8be61e929c4c7bb219b17cc7674fcf8f56332c7e74cf799ee43329c3c6211f714e163d48d5b1e1a3bbc24753839ace1f4485a538184921ed29bfce210d5e3c2a8dbc7bb0d0646da9bec68f1db94dee92887b4a26f3cb489b53798986)) (q (ReplayFast.packedGroup 6 0x1e8c3da80430c9a3bd42db85b127424a227aecfbf0f654a263d981d3005a41a460a8e74982330449448cf89f074e847c14f6b8d8e0d527c5c4e125fd361e71988171e1544ce47c8f7511f53e3e4e180eb13813e463da82af03ba3bc26d8c7ab1b623ffa8fbcc1515812f262f991409b63049c67c4de98bde37a2806caa915762a9455b8acd201a406c6d88ac115662f248fb8a9e9d2b17dc2f98ec2a50f0b341678dd7250d342e5668d0aa06740cc3d14d0b9a1636c260dcdd702114f1e9e38cfaa29b45343d452b59efa33ac95a4d239a46306a80fc9c322922702607c91f1afe2472681c7bd0c3242926d3cda71a0534866908c0ea757035c9d54dad82c60b449665383a7061e8a9f9c04101fd4a363a0928d228136be3d4874122993e0e34a86e09a3f347c55c8f83158e36bc56293f31b5a407c74a8b451f222d0c7c74d719be6124a7c7cb7d1f1d453667d8f3722993c069d78e0ea4cb06443d48cfb1e6e49929f7ccc31e4938362708e0d07b20f0c9f787bf1e02432c0c587ab03221ea425c8f010b5e0f641e191531ae2178c1f49132a2a706443d4902b0c9e3bec8a98e80a29b1c547be5133a2663df281dc7bb0d1e4e227c1cf832075367e4b08d9ea7674ecc8a6500fa766403a6c9c9611b25347e7c18d1ea26325848988d869a3b3e0c68e501792c244c480b4f97a2623e5a6ccd1311b323e2a681d1311429303e7c18a909d2b4ecc57a4bbf977e274a698cd3113453e365df89d4a78b44c450b53f1a262286260dcf8315254fd67c18a94a7e74ecc57b4be9a7662be284dc5ad0d221b9a7cacb7d1f29383670687bb078617cc899868f2161383670683c307b24fbc3df909b17d24fcc3d493f5061e1eac0b492ec9f671e8c15e82bb200e03045e29382a7e70f641e181630f5a4fcc25790dd27de148c7d94be9a1360f0c1ec93ef0f7e4fd418787ab17d24bb440d8c1b0222423c87285232749306e6a083cd18363aa484d83c307b24fbc3df93f5061e1eac5f492ed014e12e4185881b1bb616bc9f8906717b6305c1e987a3278a18646b886091a260fa42f193db1f1a1934899837d070a1ecc31786331d2a1f0c72d8031181e340c20f80c11ed633f484782cd021e03ec8678f5d1c160adc6198cf90f822f545e88d00a78b426c1e183d91a820f3460d93ef0f7e4fd418787ab17d24bb440d8fa90616419c60b85af07a61e8c3258fa3278a17bc2fb83f9059a0b3c3d98e5b19fa03049188bcf0d2a3b8c67c52ed8f5a148c9764be9a1360f0c1ec8d41079a306c9f787bf27ea16bc9f89067182e0f4c3d482d117d20d6c62190cf278a18646b88d130bc63a8c62f4e4d84623932751c35b0f460e1c3d98e5b181e030467e90071d463d6c5eb8e2121e94f162d7864b1f4617bc2fb83f90f663b0c87f86951f5248c29fac7bd0c324fd25f4c7ad27e60c3c3d5852325fd472e16682cf19fa03048e58cf898370f0c1ec8e4f0b5e483c3df909b27ea0c3c3d58c1b17d21ea49e281690f5948c63708ff1252e12229e2d0e5095e148c2b54be982c61eb4257852321b94fd63de8f890d5e3c9c26f8f40a53b4a747fb4c1b98361ea472785af21360f4c3d183d90786483c3df864b0c9e40ac77d85f30bde17dc1fa8cfb0f66331c7b593f5211e490c7968be9061e0c2c1948e5b0f5633f47fb90bd0972343c6f58695278a429a5f4c5af0f7a1abc5f48f269ed74fcc1878f6a9837393c2d7909b07b20f0c60d92311f46021490787bf06b60b443df8e4f0c9640ac9f885ef0bee310c3d990431d8e490c775832919fa3c7c3de852b225548c684d8c1b1c9e16bc1ec83c3241e1efc918864b205217cc2fb83292085306e72785af07b20f0c3d68c1b0c964fbc9f985f30bee1efc1949040a78f247c89093c69b670b34142908c9cb70afc14581d9055a034c72d4d759dd635d28f9c7bd1a8e1d048f987aaa137426c6d993f71c1a36da77bc3590f7d36de3dd85f30f5a0f341e18db6a6731a3c85853d3998a4f4a6dbc5af1a82192c6838e4f0c3236dc7548eeb036a38da9f8cf031c2a33ec2f1864ca7ef426c3d681691b652f3e3d18bd5179d39360eb8e4c97d30f0c1ec84df20563d0284dd09b0f760f0c2d785f31a0e1a3c858509ba13636cc5f483cd07b20f0c6a085af27de4fdc9f881b702c61ea470692d31d521eac7278253049a148c29b84b920564ce29f8d2ff1c1a0f346a085230a621eac96993f10a461eac29887bf079a0f641e183d31a82393c75e8253049a02143278efb0bde0fd467c8ef71c2a33ec3d981271b8237ac17282cd26ba486a9fbc7bf1a260b3c67d8f031b814fbe2d793ef241d426e1ec83c327e71ef42d793210c3240aa5f4cbe90ff64bfa5f4c3d9078614c43de835717d21efc9f7cd710bc645026d9c3c31b6635c42f18d130c321ef472793ef0b5e0f648a0911d1a0e1efc70a93f306b23ad471b53f38f7e1ef41e68d411c1a419c9f9835722da370416082d11e1e1ea43d5852325d94fce3dd868f216136ce9f78db3205216bc1e987a3079a0f641e18d4127e6193c77d864b241e40ac70a8cfb0be617bc2fb83f907ea1efc6e0909b198e1eec3d982cd059e0b446f587a91ed64fdc667912f037a3c6c3d180411e0d486e3d1921b1e0d44be1e68d411c1a4b4a667c6af0a621e129fbc7bb1dd613949ca8fa11fd540a62d783d90786) (ReplayFast.packedGroup 6 0x36d483787bf1a821ed43d180431bf63e2c8d693c10f66074c93e8e4f0c1638a47e18ef50c9a16dc7df8c3f20d230549418f9927b647c43d452838f46074c018928320c639d46128be323bd49f63df8dfb241e44f42f18cfb268a1d0493e4d7f9a821e8c6bf8e4f1f864a226bfcdfb241e44f492993a10bee1ecc0168d48a0df35041e68e0d0f6a0f4c3d18db51f160f641e1906f0f7a4fb41588d7ea0df36d47c581910f52062c3d58d41079a38343da83d30f4646b41ec83c320de09549f68dd319f649942f186510c9a1d942d88e810f663934827506f9b6a3e2c0c887a91c1a1ed41e987a300860f641e1906f034a4b8c3058fab27b54b8e0c587ab03221ea425c92e322a6388435586a70dba1b6469f8ff91ee141be6a083d9079a38343da8f8b1b6a062c3d581910f5212e48d6906f23aa374c97191731c014b8e9718f269aff06443d4818b0f561ef41ae825522fa382c74091b9884246e46bf4db59f161eb478484af21913e2e1e987a31c1a1ed402183c31f1636d43de825526da0d749c5868f27821ecc1588e451f7e3eca9b6ce0d0f6a36d43de82551f160f4c3d18043079a0f641e18d410f5a4fb497f84d90a461eac03c82b1095e361c8648d7d061e05dc3df810302024db40698de51fda1ecc1fc93de9b6b13846da8edf1bc23e2c6a08e0d0f6a0f4c3d1804307860f646da85f30de21a3c39e93d31c9e38a43838cbd0e1e32dc9e087bf1f321ea432687b306b64a0c0b18fbf01f6423a6f0cdb51dbe37827d9cd070e7937866a083cd1c1a1ed41e987a300863e2c1e183d91b6a17cc378868f095e1cf46f58d070b6e16c43d993d31c9e38a48ea8ef51f7e3e4438380a5014e07047108de10f7e3d547c48fb31b954f4e78f93d30ca14c6698c87aa9b6b1eb429892fea7b31ef430593d89f1713847c54bd58f461ecc0e987c10052418c7da8bd519fa33e41158db4a7b31d047a04ee382da04448474f8b9f1638343da8ee304aa0d74158919b1dbf38343da83d30f460ac48fc8d41079a4fb41ae825500860f641e193c10f66074c7268e7b1dbe30549ec920f0c96193c7bb83f91de6385435383451d5e37043d482e524e23ea49c853d98f4638a47e18d1327b2317a7bbd02b0c961e147798eeb06893b8e7c58e0d0f6a0f4c3d1804307b20f0c3de8ee31eee0d6c3df8dfb23e6388465d909f1c9e3f0c9e08f5d0c99427e71087bd1c1a1ed41e987a300860f641e18d41241e16c436c87b31cf6427c5e8848708a613945e78f1f23a61d048dc4bd187f244f284fce0d0f6a0f4c3d18043079a0f641e18d411db2427c0dd83f91ff2121a65dc35b0f7e38341e683d907860f4c6a08cbb0dba182c90751f3878638343da83d906b61efc6fd87bd07a61e8c02183cd1a824d1467d85e3197641143d981d3213e47cc727864d0b6e39ec8348c3f1f2230549ef8bd109ca11247d68ddf1ab21cfc8ff4bd1890e1b545e851f39e4e42948f98eeb04a241aa84fd0671c9e44f265dccfb0bc60d6c3df8dfb0f461ed4021882d278244f432687b31c9e16dc36b81d31dea41a461f8f91182a4f7c7cc8bd1197632f4224845108de427c8d58f2ea7bf1e8c01892831cea03048ef4bd199f6178c689835b0f7e37ec3fd91db1f324f6c1f68cbd0f523cbc7778f890e8639e46d882e320d53dde3de8e0d0f6a0f4c3d183c327821ecc7bb8bd11c424f7c0428e7b1a023f0c7d58c5e9a030f4c3d18bd11c421ef49e087b31eee4f7c0428e7b1a020f641e18fbb2056139478f53df8f7a0f4c3d18e0d0f6a2f446808d4100860f348338e4f09ce3eee70687b51f161a9c3558ee31f560f641e184871f761b643d48c5f241e17dc9ef87be97a33e2c70687b507861ef45e88e291a26182c7bb92d1010a35041e987a327821ecc1e683d918863bac60887ab23ce3c3a621cf8b0f7a0f347bb8e0d0f6a0f0c5e88e291a26182c6a083d30f464f043d992d1010a074c1ec906b1e1e1eac2758c118f7a1ed46ef874318223eac9ed4bd19eee4b440428d011f160f4c3d18e0d0f6a35043de8ee327821ecc0e98043079a0f641e18f27214a40ac77584e50df616dc835906923e630546088bd127b2310a968cd011f160f4c3d18e0d0f6a35043de8ee327821ecc0e98043079a0f641e190671c9e3c9c8528f891dd6139426a86fb25a2058c3d48bd123a6310c1f983f90062194483193d517b23afa621cfbb0e8e4f6a968c7bd1f1638343da83d30f46010c6a083cd20ce393c85286fb09aa13947758f271f1209441258d011dc64f043d983d907864a746f592d11a8e4f343a587bf18220b446f992e4a5a33bac94e80431a821eac86a80ef25a20fe4941913d01a6472c3df52d19dd6121c34a939525a217dc6d886511dfe1ea46628f369a033e2c0b48fa89eef3e2c8a38f76a7b300c49ec4f779f160f4c3d18e0d0f6a1ef47718f771a820f340218ea904a2092c8ea906f27821ecc0e983d907863c9c85291f31dd6139437d8c1117a23c3c67c87ab17aa4f3468090629eef3cb42578f769dc738343da83d30f46010c6a080c71a5a4f043d952b785621ed25e8cd1317a24adc67d4d01806247725e8cd13059e08ac67d908d0e8e1a547b853c18b620e1c9e0506b846241aa608c7b50f7a1ea40b187bf05a24a7477592ef214a3abc7278e291a263bd48f38c1098671d0478f52899bf6))) (q (q (ReplayFast.packedGroup 6 0x4ce2a08c37f0f454c3e03181470f46304475b52c19d6e0dfc34a92c1261d37de6fb87a8a81f1e943d991d51d65502e775940aa81b12bc1c386911fb1502e37890bca81311941bd91da9ee73dcc3d554078f4a1eec378903aa80b13e48325403a14a1e146ed8344a803393c19b90a4a5234a4488953ffa1ca43229fed0bd18523fda7b3c7a507c20f0476a51d98f560b5c16c8dd723b14aee1bf92bb1ad13e567ca8f669edf3dbc7b353fb992a3f7a9fcc5f90f65409e22980c5019a440c3d14d31933a34c2694cdeb1a5140963da90510aee320a80ec24d061a38da937c7a519f208c496787b2a44f0dfc839531d854e4c727afcea91db209341298f5e9e0f393c30c8e429faf08ac7eb522fa45e1eb2603c1171ffd30066008c0725d13c6e2d791470dc1430e6fe90c2a53f18243098f37253d44be72782551e493b8677093d49cbf093472f529f8f4a4a7c7c24d279a4e405a667c0631de9486e94e90891bce1eca9aed29d0f6536de6f593b09f0b3b547c28efea7ef1ed483682ab02054f6e65b8ec8a1c31e941bf90e107aa4062870c7a506fe43849ed5041a55242f2814c1e721393cae3da85af1e553b1e2f98d62a1eb044493b4bd7a43a33f2751c7b50b5e1b829ead24b1ea9304634a868f2179444e8ff911298870a2c16390bca19b43343dd53e9830a4fa28ddc4872376476a943d2870f554b468348f76a41b062c9ba91d1241a1efa7ddc5570aaa3f7a680cdeb25392f863d582d905ae3c3c9a98be121ad46ae2db864a9d873b0c3fb908ca1c30f0480c5013a026438270ad05b1a1a38526acc7a5259f0e1c2d892ce9b3f3f843d253c59dd61a5439690889b5703846ad4bbf977e36aa7c6cf8d1b5534c669889b6a7e334c44da4dab9b564fc26d4cda9278936966d293c49b2f365c6cf53718bd24dc2879d0f30f754dde9bb90809b3737ac6cd4def9bde1eea60acc150f553e967d287be97ef2fd45fb4dad86b636b29e9d3d30f494c3698687ba9c0338043d24bcf8be61e92831d0630f794d1e9a387ba9dc73b8c3d653eda7da1e9a9d8c191276136ce6d987ba985f3064617536ba6d61eb299bcccd266d4e5e1ac93969da700b47694f5d9c421aca8f3c25123cd3a5e74b87a89b0f361c3de53e79c424f9a94ed29d0f754e5677593949ef3393c7bc53439dd64d0a84fc7bd0a664c1a65dc6850d5a1b82983c7bd0c4a4c1a8f9c609241d4e462f185e919f53dde7d587b4996f3b5483985e91ee9403635391fea3ef1a1c22a8486a01f403c8fb900ca7a717cc8394d939f563b528ddc687237540663d28ed520e617a479b4e6d939639b44e190190a1e364a91acabb246a2ac2960ced509ea12425fbcbf71e12151478c92c10f51424e325864d0ed21e5c7ad50f79bf643da7eacdfd198e3f548535003a006424a6f8c7bf07c23cdc6fd8df0a7eb1efc6a8c68f0be635428d9c70523652fa62f992b69cdf39bc5f44d259a4a4fd2685cab31a15349e69387a29bc317bc9af4edf80e63c3c8e991e780d2479a9efc3ed19f53ece9719064a6db15142b553c78d1e3ada940c91d25024f1a695c90f1a5538061f29064a2a718e43265241858e4902971c7bd07d20f8479b8e291e4e3314328504f8f1e193a924c6190b5e492293ec5b124f93a067848cf91b063ffa932c6090c2633ea6e9cf8b0f494a2636b8f28a3bf1cfc35b8f2897c71b5479751998f7617948cc4c258f5a3c648644e758b5e40aa831c73f0d4e3d02873cf89064a377a6f7ccff1bde439a7ccc79122394a0e98587b4982b375c67e831b1ec14fce06693f29fb31b843718ff1091233b43558fd8a0d318649c74c3f8c921b829d6c5e322793e162f18f84a56f18642d7864a9d6717bc78e527d8cfe1b8a6cacd951b3d340e3de86af1a052f5678c87be978f18649c74bd19e1206b48644d7f903638ca73fcce71aed48f618a923c9b27364c48f920aa6ab0a1c1468e2526a9363e3de860b1b1d2fc63df93399bf64ce260bc7ad0a8a432a74bce790fea3a5a936ce4f23a6343489e53398f7e3c8c85d87411a0f1c5467d506f9c9e19525e9cbd3270536d66eb90d6a453367c6ca8d97127248a49054e0d9b2640627c5cf8b0f760f4c3d18e0d0f6a010c1e18db504aa4e2c83787b305623efc6839338a0df1eec34685b11a0e42c26dacf8b0f761ef42f9868f1aa93e2e1e987a31c1a1ed402183cd1a823e2c6da906f0f7a095493693ed014a029c0d293c10f6639341588e5b1b0e040c7588c1717e141be1e18d41079a38341e98db507b23e2c8378e7f0f7e37ec26784d9235a14ac6bf87ab030a36bc8a68f230c16483c5e886d50dae121a73fc7a30f6a010c1ad81950316065c3d5852b0f7a095493693ed257a0ac473f80a7034a0afc1608d8702060c2c5e393c117aa1ecc1078eb0a0df35041e68e0d0f6a0f4c3d180431b6a3e2c1ec83c320de1efc93e87bd04aa49b49f680a5014e06949e087b31c9a3acc67d8d150562396c0818eb117e32fc48368bc7041e2f52759c7a30f6a09546fd80430bc619341588fbea4fb0f0c70687b507a61e8c02183d920de1efc6fd927d04aa4f043d98eb31f86193495b8fbe9d6736d41e983c307b20f3470687bf0f6a35043d1926d27821ecc7c581a106ba09540218dfb235a483c759913d1f7e178c19a8cfb253a1d049d6527d87a60f0c1ec83cd1c1a) (ReplayFast.packedGroup 6 0x41643d987bb0f7e0b440af929c9a0750843de8d0317ab12bc9ff4d038f5250843de92ff0a461eac18787bf1a060c9c876c2b10f6a16bc71084af1eb6432477487970d2a3dfc809911c9a074bfc29194210f7a1ea43d58315061e1efc6c994211d6a1ef26c9c7bb0f4a508493991c1202617bc3da8f7f0f660a2c1428cfd095e343c98553e58f7e12ec25e8e9b27c943463d48ed5224e434478691baa1a3394417290d0a6ff0b5c9bf4e4d80ca39329f4c7a927d24e12977d0e50ad531067268f0ea4671eac0939232a6531a449944f83893642ba968c1331ec14c3e7c490e51e3d35966f584c3097235948d84ccf9c9e186430e8ccf0f6936466498fde97c31eec0af91e7243a2f848454fe18f4a370c7f08d90a26f169432750598f4a17bc82c54138256060a8ecc7ab05ae47646eb94129d873b0c85e92ab859a0b3c3d5813905920b1c7878dd721320d1c86b53f98f4a3c1401693f89edb3db495554079a1e3a6a93ec6bd24f94ade3cb86e4a843508495b8531280e44dc9879277018a05ac3d28f8b284212bc97f93c125a215ac7c181c10f6617cc6228e95188204e495482c9058e4bbc6a691d909da3f0c25e87a8a61f1e94a038531095e4bfc0e081b725a2404c987814518223ae2987c7a5280e14c496885f320264bfc9e087b3036e07042578f8b226e50848028c41261e13b482e8149255218647e187b518ce364a620d005202611242278ff90f4601047a98063270631045f58d030c3219243da8fc1243a1efc9218cfc9a074aa48528c111dd14b463d28f8b25a241ca95bd03b0f49501ea038531256e4d6c93b8d0302d650843d28f8b21da2f549dc806300d2017c09b87b30f460a441bf936f20e63b54809908b10321efc93a90a50f0a0d743a190cb17ee3a0293ac7a51f1614c495b935b21da2f5403187a306fe4dbc93b94210c16186480c87b5095e4bfc3d4927527c215aa5eac531256e4d6c93b8d03018a05aca1091d5029242941ae835717aa432a876c53121da4ada681d2a9028e4752876c4af25fe43b42b552b7a84214c425792ff0ad64adc8a381691e1212bc298835b06ba439c82287bf1a0642946ef87b30a7a15143c687b50c3a47543d591bf0f523d547a4804923ce051c9a391f4a56f1e947c5853125fe12bc2b59421256e393c30c861d23aa1ed479981471fc21e8c80985f3089e4b0295bd1470a62429495492b70f6a09541589402a56f12bc0b492b718223c6aa0fc1d11c5550862989421283e070497f541f8a62508489b941f0f56503c02492630de21eec96793bd283250949aa82cd05ae502c3df87a9036e305a9ded2cf281e14c4a109137283e1eac3788eeb095e4bfc2b581b70f4a502c9808f8b18524ef486e845325821e8a967c5312842507c3d5940f0de23bac80991370f7612bc97f856b036e1e949678dc30f661e8c94e92a121bb01249318c2b2779503e2989421281e070497f540f8f6a50849ae85af0d5e1bc43dd8531095e4bfc0db93950dc14d768099068a84350843d254258092498ca1254218a6250843df935d095e4db29aec7a928421efc37887bb26ba503c86e87b3052214c49ad940d283e1eac77584af25fe15ac6b6835d2492424c3da90130092498c7b194259c4a4ef2a10c6f10f764d742579420a81f4d74378816b0f7550369ae86f10f761e94a06940f05225094a05540f8f4a1ecca0785ef1aad43762f78f8b070e41caa06d35d0de205ac3dd52b7a0264ada9aec7a526ba50343d98531095e15ac78490dd283e1eac37887bb1dd6509c1ad81bf06ba1efc2a287a92126404c92487b522aa485c0249263095e49b49de8c2b0f463adc8ff8d0f17ad45563538f590e7e4552615c0c101a633f2924c6af24923e72936c45308924ef494150938f663e2c3d586f10f761bf46e1906520e641a484987a30f6a16dc020803103a6498c9368e4b1a9230ac1459218a4db1ecc3da81d300821ea43d5822b05ea0bac118926d1c7e3c3c7ba8f9122562ef474b5427a6ba50343d98531095e15ac78490dd1f16507c3d586f10f763bac94e8deb284a3044a058c290516375ca138ea305a20b643df9429022e4b0486b8f61269e1e8c7878f891de640440eb932120d609443da4ea39f161ea47ee83f72856429c8b98fab1d4550ae26984ef091d367e23890a6a84f30a4a0f87ab0de21eeca0687b30516375c29884af0ad61bf477594270f7e15143d481171d72367c0a4542988a63eb46e78f48a84f3e2c8398dc30f4600c4020906505a20b3c3d484f526c2123c68a84532022373c8f48ea2a84b3e2c809907320d23eac3da540d8b6250329aec4af0de21eec298816921b9507ea0f86f10f763bac29884af25fe15ac0e081b70f4a4b3c6a6935ca8472064845541fa83e1efc29884af24f5507e37887bb283e12bca10c5311b7215ac1ad90ed9e1243b2a0fd41f0f4943de3df84c1098643daa0fc4af0de21eec2988db924f6495c25786f10f763bac2988db90ad614dc6a687a902c64a743d985b128354aae6f582d11efa4aac6fb54198de23baca0c9300a83b1a542db86e0a8371a441c38fd8a8331fcc8465417890a3eb43744d6d9e1206b46b653bd8092041c9de80fea7c314c41ad87bf0a7a1eac08b81b917a2439c6ef8ebf27c2051c03493b91e1e1a54a0ad3470f65504e3fa90d4a6930c949a453399d36)) (q (ReplayFast.packedGroup 6 0x45cc02293dd091d3f561bf87a3070e1ecc01887a70f7a18742998d49258a3bec32783f90be617a474a905f217a37ac1688eeb1faa45cc852515986fe1e8c1c387b300621e9c3de861d0a661a548ff8479272a3b146a48f1f1bd60b449628efb0c9e45642f491e2a6f73884357937aa1b312bc8928e2f0f4d2f46257941517a138be71787bd06ae0d743df854521b138be2998e2f26da495a95bc7bd0a661e942fb9073258a3bfc1e786d925c53d8e3d283cd182217dc8394de98f7a0aa418a8e8c9faf0a147eb5415889211448894bd1895e4772626c045189a1e8aa00ceeb280143261e690b89c6b18448c88f26997314f42b54ccd999a334c66a8d80996732cc65c9064984b3ee46fe8cb320c94bd615892f4a4df130c8505125895e4494a1087bd24de1e94612835d0f76450c71a87ba984b309489294210f7a43243478ee8a1931e943de91431d6a38ca612cc250f4a49bc6dc852321922f4489294210f7a1eec1ab88170f7e15143d494150d2a0a4477487b31bd2361aa0ac7bb02ca1ef48bb94151b0e388415482ad056233f43da8f630b5e404c95b864ca82b393c12682531d6650546d84c25a4de432489294210f7a30943dd926906ae1a543df8ee91b0e09549dc87b50f2e43f2612c7a5224a50843de8c25228638d681d868f1dd238d2612c7bd22861a3c7748d86a4d349bc6dc85230f562f4489294210f7a1eec1ab87bf24d203bc6128f60a4d350843d2926f224a2f446dc85230f7a1eec40b83570f7e43242a287a924d23e2c82c87b31906361c75e8be12026364a641c3570f7e03e46128f6097c31e947c590730bc617a48098ed520b21ecc126825504a64ee43da8cb71b6218ec5f081e705b24272934c7bd22ee1eec3d59269055203bc6c390d50112040a934c7bb0f4a49a41bf87a3019a018c0af8e1ea4d31eec3d28f8b0f7a41cc8099269055a33f416b8c82a4d31ef46c38ff904aa476c3da9269019a499a892c4af224943de87b87aaa24b44943d294210f7a49bc9ff835d0f763e2c9b7832106fe1e8c0208d3ea24b1e94a1087bd24de4ffc1ae87bb0be6206c3df832106463e2c89290590d1e1e8c3d990b11cf6464a9ffc4af27fe1e949378bd50d2a1eec2f990b1271250843de881b0f7e3be43d58321064636e486484db1b0a1e4c3d98f490dc643f473d87b50f4601249f391030fde0a3c1449222a7ff2f54257926f28421ef440d87bf1df21eac18a832127fe1ea493782f705d21a543d28f8b20b21ecc1458be49b0b16c43468d850dc549ce3cb86e297ab49bca1087bd10361efc19083230f4a3e2c82c84af0f6643245ea936f0be61a3c1bf87a31cf61b8c3cb864c97ab50843de87a524de2f543d48f8b20b21ecc257881b0f7e3be43d5831506420c7c3dd9273202617a42f18d291ec638948a587b52616343c67e8e5b0f460dfc5f08ed4a29701248a5922297c316bc9858d0f089233f472d911718ca49949074d29a8421ef43d2926f095e2f543d487bb24e6404c8648f8b20b21ecc190831f1a52364e1bf87a3019a364a694c7a528421ef493784af17aa1ea43dd881b24e6404c3df8ef917a23e2c82c87b3063e34a422980cd23b6499c3da8c2517c134a6a1087bd0f4a49bc2578bd50f521eec40d927320261efc8648f8b20b21ecc190831f1b261e8c22791db24ce1ed4024914b1a5204026c9c7bb28421ef40208e5b020234a69bf8c8382be422a919c37f00621e8a934cff9200203fc3da804124cf499c985527390361efc18f8c2502be3f82681c0111acd49be3d2926f0be650843de9143095e1a3c6818ecf1dd23912681c7a528421ef49379143233649bc34784af28423ba43de526fa4de340c3d294210f7a12bc93992691d6a48ca941c2b1250548ce3d485e90f7a38dc83f93b91c423ba431586471bf61a1c79b8f59097a4bb66f992c2a4d31e9468184af24d21eac7c590590f6649bc97694210f7a06149198eb50f76058c3de8e37253a39a41299316a4e749bc3dd94210f7a3af4747526fa8421ef475a8d0324de1514a1087bd095e4ba43d5831524e6388477482b10d2a1a1c3da85af26163d6425d8c8320263dfc694908c990716bc3d28f8b190549ce2578d030a8a1e947c594210f7a390c8e092731b264ee43da85e90bc618ac3238dfb20323cdc6fb84bd25861c4c3c8845b08f2441c376526f8f7650843de82c324dd2f961428cfd1bae04947e493e8a4df1ea43dd87a51f1641643d992ed02c64a7468194210f7a12bc93487ab062a0c5c6c9926f18223ba2937c7a90f56061416b82d902c61e947c590590f6650843de901324de08c403981272252435c7288be5055a33f2934c52324f5340ea1087bd1d6a4bb43df8d0325d21eac0c594210f7a12bc9349302a5d3148c977c537274949a6187926925dd340e3df94210f7a1e947c592ed0f761ea40b182d120b21ecc75a929c99071e946e690650c9643b61f49264a5db4bb48768545095e4322657d051195e320a976d0ed0f4a4bb43df8d030f7650843de84af21923c2498182bf05824a1c9748dcb24ea3c2c71082b11dd21ed434385af1eb6401c6878ecaa4eb3af49dc85e91c294c0e3dd87bd1c6e41fc1298ebd055a3ba49439013260543b6a1087bd0f523ad487651d98f560b6478791d8a773393c12a8ebb0c9d43b6681942120fe1ef487687a51f16) (ReplayFast.packedGroup 6 0x49f429587ab27da18643da8edf199d4fb69f690df0f7d4fb6754927d0f76364c03193eca7ff4ffc32550df8f7639046c98ea90f5a0d6c771852b0f56437c79687a509ba3b0c7d587b526ba4edc76292ab18213b0e3d28f8b0f76121c839869520263b0a9f6cd931c821eb43d28f8b008214d429587ab106241d43da93ed20c6310477a91d304a2092c8df8f2d02221374066921d2386048471691dd21a205228dfcd93106214ac3d591bf1dca4dec7a04c419b2614ac3d590750f6a479c78753eda7da095462050759c821eb4357935d0b5e41d41ae908f1ff63ad460850758b5e1abc418925d1e814b4e969806520223c3c12690749d531eec72087ad02d20334720852b0f5a1eac0c28d930f5249f475481a50f4a062c3df8f8b03564fcc71080411062041c074816f17c24f6480c8ccf1f5649847a04be18f760ac419a8be09d53364c031852b0f5639043d6818b16824fcc93e8d9300822e4429a8ea91db20ce40b78b9b1f2a3d4c72087ad0a561eac0c287a91b2614d4754833903161efc3d28f8b106238849ec91d520c6475c8da8a7313b2458c5df8d99148e289c7318d1d030e06248d68939224240c46ca8f2d022604440d380fb23ee3cec4d5922d27063d349f88ab1133a273c81189b31b4a272c5118da71f262884713902d1a4a39946918aa3156e342c69090352072287c7cb84d109ba39c48ee8e0d1f564dc469587b5229a40841b2930aa7e714ac3d58d930a6a4fcc0208063019a3b640b78100a7e739043d68d93034a4fca9ffc5e9241d4f069e087a4a4fb1ecc9e087a4a45b14ac3d58e410f5a420c840922d1e5a04440c587a90f7e1a44822927d2391364e29a87a697c33d5c3da828526ba42f2641d01324fd49a629a87a6a26f18dc89b4db186fe476a92bc7bb0e124df2896d12d24153c4e2d48f12a7033b5427e91daa35717dc11591ab20d24b1c9c08c00a52347dc3d1516fa2de483a8fbc37f23ee4a4269cc7a5203234e42f192ca985b40649e987a91daf0b4494e4c018f6a0ac48915245a48a1eea6d5c7a905ae36aa7a2c7a308aa15e47a24cab997a32aa9f5ceeb26fa0b0c7a04e6b8f5a06440ad908ea13f1a4484f4cf799ee3952704cc9b19321e9496590729d5b3abc3df4effa0e6380c77f4c2f998e332c7074e1d8dee179c70e4d719c9e30247214be98f7a3ad495e53a3a7462fa28d4d1a90f7d2fa669b80fea6fb4df43dd512d923e460448e50998f56045c84c4c338c2230ca685caa7153e2aec685534b95722adc9a58a9e9e17393c604861b264f4c9c78551859df64a6295fc7a72172185c97752078f76481c95f8cfca76f16bc9db539d84920d12962d421258a1e9a937ce4f1bb61d9471b4c698f5631a494c861119f531a63d58c691f9a3ee49374c09a842302297cc39d25f14bd63d68111211d4cf63d48119220a4cf2977c7a719f6183494c4e41a84214cc3d34d7f8f7a35fc721532ba6561ed296bc5af25e54dae25791250f4e4dac96b87bf095e44943d3815b0f5214bc9b652d7a24a1e9c29792d6a80b1eec34787a50be60f34a0290b0a5af4b5c79681b31c814b5e96b87bd027e44943d387a50f76409c97787ab061e17cc97a8e3301fe393c626939ca5eb0ac475d92f4a5df12bc97791851c8d4b2e1df92ca9caf12bc72b8c951ea94cb61c3932c9b73315485c524f98de493a96bd1250f4e4b5c3d4815b0a6636e296bd1250f4e1eec3d285f325ae44b42998be90f6a36e43d291250f4e18742998c4d0f76409c2f981b3034606e469e80ff18fe42c415882af1e4e12bc9778deb1f1245e49ea52d78f4a1eec377903aa5df44943d3852525dd48f691e87aaa6cb326c9b24f219e4235ba6ecc53d0ad5496634a8f49192a1b829adc72f214936e62578db8995b3b548398cad196a3302757d1e31e32052297dc7a70c4a4bea827c7b50c4a41ea790c7a70c460f3c83d51e385861ef4a1087a70a66478c257856aa35f46bc3d551e385861ef4a1087a70a66478c30e92a8a3c70b0c3de86ab0d4e38848f18f090ac23bac8ac87b528421e9c29982c70fee18747908f89209e1efc1ad8eaf0a6e43643d591f91a8a4d6c06287a31a6e3f6c92c8dd918c20f7468c92d7205633fc07386d90896414c6b84eafa3c6413c3df835b05861ef4a1087a70a6618747908f891c423c2477591590f6a0b2416387f70f520b447578dcb185e1eac2888ead20fa1e8c69b8f811c1239ac9f58c01023633e482d8ed70c9d30be3d48515022e3d848bc8c2f1829413e16187bd28421e9c299861d1e423e248f18f090ac20b1c3fb85451e3214f4827878f0f521eac7b085b70db216c480a8dd726fe404c6ad8c2d0f49413e16187bd0c3a413c79051e3895e0b0c3de94210f4e14cc6dc50ffa1fe1eca7c0c0451f01427e1c38ff09fab1e9c64e8ca1077e4a628acc7bd28421e9c2999306a46b2aa491a53eba7d61ea286cc7bf0f7a50843d284af0f7a1e9c299856b0a86150430e8bd1070a0df486c85f7227e1f0c1e6905f8f4e14cc8bf8c5520bd43665e883870f660dfc3d1837d070a12bc3de87a70a6615ac29b87ab0a86150486c91591faa0a14145909f23c6123c37d8df2a3c71e9c30e845327ba45d43e187a70c3a14cc1e690c918aa45fa9eece210d5e1ed46eb80450201427e25787bd0a6615ac29b87ab0c3a427c85287b51c42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40743de531d84924c7272fce5f0f793bde9c59072a36746cc3dd527b8a4649ea958d421256131ee8098234a37310748dc52fb9b264bea97ad27d25e94d266c99348a79f3bac9e753059b264c129cbd3970f7931e66c98c789db7364c3c2505fa842417a873cd9321cd45fea10917ea45344943d64d8d9b1a48a2934d2690f79338e600844f0f4533a66748ce2a08341043d587a91db61b4436b8c7b06ba0d643dd87bf1dee3f9c6e386b719c531ee3d584b90f7a364c8c387bb06b61efc2a78c790e861adc63d8ddf0df6360276dd0410b6e1ea4227845108921e8c90086e921fa38843da8fc91db616c412a8c010f653b6e3d584b90f7a3b6c6c991df0f75480622787a30082112422887a908a61eac25c8f2d08de041c77b87bb06ba477c90087bc9def1ea425c9187238e3bdc3de51df8f560d6c1ae87bf0f7a153c63c874309363602820c7ab0f521b6436f90411c721a3c34091cd0f760d6c1ae87bd24024f3432291de9c731eb42918e38a083449434787bb0902139c26e86d90d2a1eb469e9073202619248204cf79bd63a9a8afc4e909ae1db437d875d0ede3bac8c387bb1c82404c9ca9175a30e39048098ff70f4a31148ba915f19ee3ea49db8f77090d33de6f587a91b2646b47be8f171bea0f947a5920d19ee315c8574f018f4a3b0c83990691f561ed2698cf4d1a613b6e8c387bca4fb05ac9b581670f593e1601687a307961e92683d1ad0a7a423a7c5c68f1d9d461e9c591871f161ed28c3cbc70c4a3e8a7c5c7a51f163eac8394bc78f4e4e2c5e387a50f6a3e2c7d590729e7b424479e8f2d1fe144b689687a71b26461c1ad83590c3a42946838ecf0db2192a683c5f30f49461e34791871d9e17cc3d251878d1e1efc89687a71b260d7430e87a50be6461c39e512d9ba64e2c5e390730f4a3eac3da4d979de60d128efd1df0f7d390672086f102d21eea6cacd8d1b2a365c8968938a1671ea46c991ad255e062c8c890b31a0e1efa9f5cf9b19f148ee6eb80f9247539060b48e409d870f347614d558f4e418e30e907a9c2f010402287a7260e1ed2702c2850516375a790cd931ff244447904ec39f161e9a720ce410f494d36353934c9c831eec34790cc9b27364c72087ad0f4a05a4418903a9b27364c761938b0f4a3e2c8398e0523163eac3da4e059d861a3c6c98e410f5a3b0c9c587a51b861e8c29587ab1c0a423c4188e1720c63e2c89c8d550e7a0d6c3df8d490c9a192c3c887730dd5418e7618e410f5a4e2c418852b0f563814831908f05f61a3c76750639d86462c3da8d931d864e2c3d28f8b1f5641ca761c7a51c821eb476187bb24020d7483187791d661ecc148852b0f564fac0c587bf235a3e143d4876724fa1e8c76d8dc30c8e404c78050638a561eac72087ad27d6062c3df8f850f5248043b3927d0f46418c76d8dc30c8e4a22831c7bb240239043d6835d1b263e2c7c287a927d614ac3d58ec324fa1e8c1bf906323ee3f8c9068ec4a0c7404c8394ec39c821eb40b487baa7d71eec72087ad02d23e143d4927d0f461eec7208d930f5a48041ae8ee3089e36c41bf8f8b0ef21ddc3b38fa91fc6370c76a8695202613ec9f590bc9f0b1eec72087ad24020d7493e87a31b2614ac3d5818502c63b8c8478f2d2782113c1bf84871b861ecc34a90131de63a547bf82c1057e476276dd2010ef249f43d18edb21c148067208d93106249f43d192010f4a3e142958ec30f7e374c83193d924fa1e8c1bf90189f0b364c4188e410a5649f43d18ec30f7e1eb43dd81691ba6480408887a520c64f643d587a9030a137408b837f20e63e142f485e319f60f8c632911f222e50943da50639c821eb487a8d92a69b1aac67f52018f4a49f43d18d93089e39043d688310f7605a4900852b1d861efc3d5837f23b64d343da906322e61ea40c29263228d418e6c988311c8214ac93e87a31d861efc9a687b5089e0dfc8ed87ad0f7605a49008dd30a6a1eac9ec90631e821ea4933818524c7045c9e081bb1b56498c3d94f418c2a0dfc79b8ed4a0c7364c4188e410a5649f43d18ec30f7e4f649a687b50f5a1eec0b492010a6a418c7a08f8924ba16c43d980490f46113c1bf91db0f5a05a43d591e717ea06140d581a70f5247949319255232e4f8c6f98dbd23fe48e25fac7a306fe374c3d590e117ea301e60387a8a69b1abc2d7861924ba3d02931c049243a498c9a652678f52045c3d681850f46113c8ed8dd32122451c796904524ce1ecc3da8049243a47948dd9104a403364c26e87bb1c8214ac93e87a31d861e947c587bf0f561eb41bf92010f52061408b8ee31f524f048ed87b324ce1ed490e91e7237632dc728520186fe364c26e84d11f1620c472087ad1daa0fa41f08e292402044493b93d92031480683183e106fe476c9f1917309ea37cc27e91ff1e8248046d74ec38f761eac3d6818b06b63b8c22781691f521e941bf8ec2a4fb1eec72087ad02d249f2754c7bb06ba396c1589245244549f693e8e410f5a364c3d287bb1f163aa402088310a561eac26e80cd21be1efc76f90750f6a470c9f68edb0e8218ac5fa8f290dae1adc36886d523ba4f647748d3e97eb2fd43d287a9022e0b649ed53ed8f4a41cc2f48ed51a264fb467d4edf9a261e946c98f8b0a561eac30586191c521ed48e18ed527db40641f187a9022e480a93ecd930f76) (ReplayFast.packedGroup 6 0x4f48f053c3a7861ef263ccc790f524c1478087bd1b361eac84a87b51c0e1a3c96d93371e5a3dc467a90fca66f03340208f5301fe0ab46e452dba24a4b6a703c7a3224a381c7968f01260a42543da8c790f52366c3d584b90f5a4b6c84193d102764cdc3d291491b6204146458e210b5e3cd2703d3051b36449496d93c70f4931e69828f011b3631e484a87b51c0e44343d18f2d1ea542563de825517d1443637a86851c0e1ab43d1910d212a018c02080cd0f66076c769906098f34c1478091250f5a1ef475a8c7901f2470472187b5264a4cba63cc6f5268240ec3d25305a4523c043de835d0f761ea41ac87bf274e17cc3d24f019b361ea43d584b928421eb48c387bb1e020d741ad87bf0e864c1463c8ccd22be1bf49428d471ba2475403491b8a50b508494287aca2bf50843d691471bbd3336a1087ad06b61efc2a78743199a0d746e98d93097206ec3d28c230df645247a987a322be43d46c7837f2031457e3d28db11b8645546f94f01a30e1eeca1087ad1b26366c3d487ab097239043d28ec318463bac37d86fd1e02404c6229301272a457c6f591ed1b1e4b9480c8df308ee30fc9e651ed8f5250843d68e4123da45cc7538fa8a0833cb48224c239d8613b287fc37f0f4550067f987a5070e43c26cdcd9b230e50026cdd4011b361eeca10922906ba390487f8f2d1f52308c84150ffa4521eec6cd835d0f5643fc820844f0f4601043d4900d0f4a477c8f686e0a3bf1e947618e41089212048ff86cf21e240643a490130c164e5476d500d889237748068f5a9b371eec224845108a61ea43d584b90f7a364c9148d9b06b641043df91df2402373c7e04d9b8f7a48a472087ab0f7a43fc3dd87a909721e9476190411b363b5470d8d9e9b371ef41f483e11b3638a481585e90c95367e6cf8ed49b371ef41f483e11c52192c78f8f2720260fdc9ca92709847364c91487a51d8641643d987bb089e1e8c020845108a61ea43d584b9034a46b47fc810718464a746f58d9b1f0637d2611c7a51d8641643d98d93089e1e8c020845108a61ea43d584b91dd6308c87580630e961d2480c8df326e24b7a87fd22928421eec23a84831dc605b47538deb21e2404c7f990fea1e341cc76187a4a3fb334466b91fca6972a949a55401a78241043d587a9097250048788e1b1b3d5006a0090410f7a38e43d98ce30f760d743d487a5089e1e8c72d804107c2334c8be87bf1a2e12047748ff9035e397a68bc7ab0f5212e43de8e390f66338c3dd904106ba345ca0087a507c20fa4a0a921f1eb633d4679906f0f6933ce3de825517d1487e3de86a90f6a09545f4517d88a211243d28ec30f7a1eac25c854f1f5a4a0c98593ff0dc63f243da84811b9245f490f901899a750048208e3919a612048a386e099a750043de8e390f66338c3dd835d224a11246698cf304aa2fa2679c7b52616429c3df4cd3a8021ea43d584b90f7a38e43d98ce30f7641041ae8d170f4a505466983e107d2114422784491d8638841588ee925063d6c3da847319e6499484b8d7902d2453a6bcc7a50f520fa48548d790e46362c6b98c9b203150063d587a90f7a1ecc67187bb20821e9422787a31cb6010422884531e5a11f480081070f6a372487883e907c241be3d487ab0f4a3b0c25c90730bd2499480c902b0c9e331c26e90c4a1e31e947618ed4a29f14dc8a752bb8f4600c402082cd059e3d5c80892bb21e1430e8408cf799ee4a725f6d38317da052272fc44f0f461eec3d987bd08a6397c75a80632336052494e938304a62f6491250a78f7a1eec1ae81691d6a3a3484083472539345e3d28ec3224a0d7477191ad1a2e120c8394d17852205b41ae8e951bd611d48544eb1822205b474e51c7a71641ca671c7b319c61ef471c87ab2082471c3df8359089e1e8c020845108921a3c3d484b908a6377475886e11c32388467690b10e7a3f246f98d1709b61bdc72293cf1b92429c861906e9d63410423e8c5e9bbb113c3d186e30dd63cb47108ddca38f1a3c3d484b9238e3eb423786e299c717cc3d24ff588a638847fa80fe9c7344943d650418f561ea422990410f5a50842d78e390f7a1ed47969000a0831eac3d484532082338c3de8eb10b621ecca0086af0d4e401436e87b50222113ca0a87a3006247a2a00c5b10f66393c3de91871c82364c3d484b928023c9c6e393cd253a1d2c37d86fd1bd61e946f992e49d63338c75887aa98f31eac2a78c789d6316dc2d885af0f661ed43de8d930f52113c3d18eb11c42363c8f480310f4a3b0c80c51e9889e1e8c024845300c647a2632c7b52002300479681111fc61e8a75dc2551d75338e2db85b10b5e1ecc3da825519c5489e91387a498d331a43d35249a4921ef28aad1550f794d6e9ad87bc9c3b38743dd4c3398661ef2a00cd9328014f663de8f891e3d4a263de861d1b8d315e1fc87a49eef50843d3861d1b2610b26bdc7ad235a156a772c7ab1dca35ea6b9c7a30f66076c6b94ddf8f7a364c6ef4f1f8f7a364c78f4dc78f7a364c8524f278f7a364c7934c699b2631a29a8cd9326a145566c99154a4373cb490d523b81ea48eaa0bc47f282d4a7e94f87a4996f32dc3d24d339b2634ca969d2d30f4d4d6e6c9935aa82b50548ee530f9b264c3a7afcf5f0f4d47ee6c991faa39f364c8e74c339b2630ca7f3cfe70f7531162f98c44a03b)) (q (ReplayFast.packedGroup 6 0x33dc1ae8e1d0f761ed47d185911d4d33de3d487ab097248a43d28ec31b363d442768f010f7a3ad46618d371c3a33dc82c87b31ace3bdc87887bb202605a485e9395050a121c6d88f2d0f4646f403180cd17da3d5a6b3c7a91e021ef49148eb51c3a1ed480587a90f5648a43d2837f0f463b0c82c87b3246612e40668cc31a6e018c83081d71ace3c043de8eb51c3a1ed43dd85af02d24a740a48deb17b248943df854f1efa3f2c1f483f724ca192a912d01d244933de3d487ab0972366c78087bd24521e947618eb51c3a1ed47a884ed224a311493e85af25ea43c47538cf69ea31ea43d58f010f7a48a475a91251c3a1ed480587bb06ba3d448788c7902da3b8c67bc7a51d86416423d8cf70f6531e678087a918f248a46cd87bd0f4a3b0c75a8e1d0f6a402c3dd85af1ea241941f48dcd24ca3c1c9ff835d0f7e407432983eb21e244e415482ad198634dca008db10f661e8c7268db3045640448e58169253936ce3dd87a31c9a0aa41ae87a51b663d5c61592bb253a42340d7810717d635a485b805d202207bc82d909c9ea33c043de87ab1e0e1ea425c87a51ea20fdc89787a924521e942f485e31e021ef46cd8eb51c3a1ed48058f0720263fcc3dd835d188a330c6d88f511a2a33ec68687b30f4639343df901d19f20b3c0b4929c9a2b1e8c3d982a90f7616bc1ae8ca31a2a182490787bf1b6630ac95d816925393d463d48d9b0f56330c9148f010f7a1e947618eb51c3a3c1c3da900b0f760d746228db1224a29cc5228a27121e3d446c68d3113b23e347a6899d135626cc4e88529127239b46d48a231f26389c6928da7144240b47328d23246a3fcc5588d991cc6347473985e30bd24a043d990130b5e2e445698b41173a3b5480c91f307c240bc3df8f6f27922b2c6d98f871cde3d5c7c79033202e44c450f9037207240d46908aa52036347a6d8c7b50f4a3b0c1cc837f2812438476a860907ca36c2783c7a924523c043de8d9b0f4a3b0c75a8e1d0f6a402c3dd835d19863c1c7d090131fe617a462287b31e2a1e8c628839906fe438476a83e51b630dfc3da8db127c6119c22f91071e553c5678087bd0f52366c63c92290f4a3ad470e87b520161eec1ae8e43049a094c045907f0b5e330c69b8e5b1e2a3cb40d7929d1822121c247846708b6441c7e087bf0616472a78acf010f7a1ea43d592290f4a3ad470e87b520161eec72d835d1e0e41fc2d78cc31a6e040c78a8c4919fa36cc14287bf211a153c6f58fcb241d3e863d492291e021ef475a8e1d0f6a16bc8764cc39986018c3d1813d0f52366c78087bd1a8231e43d28eb52452022c7d08e1d09c61ed480485af20163a2c72187b31c424a747db90651b9a4a7c8124fb78f761ed42d787bd2012404c62290bd1b621a548708fb71be64d042c38f2499873c043de8eb50f563e8429187ad1c3a1ed478087bd0f52402c3dd85af06ba1e9476185290972330c71082a921da404c7f985e30bd21ecc95a8ed524660dfc3d18e4d00824fbc85190511c9e419c8dc90a1225e1efc6d98c2b1a063d5a897c7a9225e4b0a851c7a32232033483053ef8f6a49949f78cfaa56b1ed41f08f3724ca4fbe9f7864ea1db1e9476190651b9a43b4325512f88b611dc94151f38f4a3b0c8788ed5203217a41f091f299871eac7d085230f5a38743da8c791e021ef43d4900b0f7616bc1ae87a51d8612e4721907f1e0e094c126864b1df6193c8098ff30f66330c6518d0d07c2438480c8cf90f4644bc3df854f25864ad422d8477220e3f02897c7bb1cb60d741858db3059e33f47fb81af1e29330e78087bd0f760d743d28c451fe61ecc2f487b50b5e1ea46cd87ab097233ec661912f214633743548df323b605a41fb933f2539402e3d28ec327163da46e69265271d38763d28ec30f523c043de87ab097209549e182b11afe0d743df87bb1c3a153c38491151ed20f848054fa19e021ef43d487ab097248a475a8fa104aa4f0c1588d7f1c660d743df8ddb0f7638742a793351ca93e866cd8f010f7a1ea43d592290f4a3ad425c8c230f6a3e842d78ea70f760d740b48caf20263fcc6538c45272a3fdc9a08f2520a233846ba87031b1635cc87092b91b614d060b487bd06ba393c72e926f0c8645b47748fc51f5132be3da87a51d8641946e690ed195d3a9e3d28ec327161bdc5f4ccbf26c13e863d48fa110762fa27d0c7a90f5612e46cd92290f4a308c66d8f010f7a3ad4809938b1fe61eec3d9835d02d24e5494e8fa11bd61aa46f98f711d4e3ea25f4c7a51d8641946e683e924ca192a657c7a51d8641946e68caea60b1a3c7744cbf8c9632fc3264c7998f21eec9828f010f7a366c3d487ab17d23bac9e187b50b5e1e948928ec30f5a3ac4a0087b3268205a4861846708b6441c7ac933b20e6404c6084e6d9b1a26744d98e6c9c9b094c7264f599e5a11e43704be99e021ef475a8c790f761ea43d58d9b260a2fa43da85af09721e948928c230f5a3ac49a0852902d23cb48408de50f664a74861846708b6441c7ac824d1f821efc85382cf01fa03ec7e38f5f02913d663d48e8f1e620d1c3d187bf1eb247da63cd3051e022fa463c87b497d31ef412a8be898f331e498287a5224a1a3c3d690cd228e4cbc9a04c79a24a1ea478087bd260a31e427187ad2536450c3d2529b8f5612e4722929b215e43149e8914f01fa) (ReplayFast.packedGroup 6 0x395c7d353e9a7d21e9478887b328421e9c8b4868f091e45643478f8b0e7a4a3c6f584f7247945662f987a4a7d31e9478887b31fda0e14347848f189e32146c993e922b2433476753e9a8421e9c6c9876f0eda0f3485c8e571d253dce2628f72a47b1eac3d48117247a4fa29bbcf2d036606f40d481bf19ee044489287a70f4a1ef42978eb51bca3b0c9bb87b31b061a3c7f693c7091e0df41c287a31dce50148668f8b20ca42c437b8cbd264644d495e87b4a19b17cc3d25405836606f40d481bf02223cb467b91250f4e14bc3de8eb50f4a3b0c9bb8de50f66360c347848f1fda0df41c293c70f463b9c3d58c8d0d1e1e9c3d294050be643343d490b1236e045c6f5845d1ab53b9e3d290270d1e1ef479691590f5617cc9828ee720ca41fc08084f5247605d46d54d839e5a04443d28cf71bca1ecc0df81a9036606f489287a70a5e4ddc3de8eb50f764a746a687ab26760dfc3d180cd1b0645b474691791ea2330c75651b78dea1a3c3d28ec30be64c148588f79236e3862757c7a51d86502c37e901326a1364632593770ca231c46c853aba72e1efa6c1d0e50f520b5c16c8d4d0f560c3c3df8d7d1b064b1c9d58eae9b43150c2a58da09977325c327533ba676304480992aca4f7150464685490f52123c3df82d12789357e80990bc9d0f3a1c3de4e1d9d121eaa67bccf7037e06cc79681111c3a1eac6af87bb0d1e49ec65d8ff109121eec5e3861d0d1e1bc476e8ceb269a3b6c3a491cc99773cb40d981bf19ee044470e8d5f0f7649ec34787ab1aa62f1ca108c570c3a468485c527b9e5a06cc0df8cf7022238746af87bb24f616bc65d84490f761a3c70c8bcf216149ee3de81111e5a06cc0de81a9037e33dc70e8d5f0f764c143d5868f0f6a49ec24490f30b6a16a462e50f382223cb40d981bf19ee38746af87bb0d1e12247f88fef0dc643cc6768ce898bb4ddc29c87a50f7a1eec2f990cd1dd63de49e187a7079a43242028c531d2549ee3da87bd02223cb40d981bd035206fc67b8e1d1abe1eec3d5868f08a620843d1804526ee14e493d85b70b6231742d487b318021e94727914323120df49968fd50f4e3a4c6a092bea4f706fc3de81111e5a06cc0de81a919ee38746af87bb260a1eac93d9377229e1a3c7f786e319be33b47ae86b5207a39fc7bc864b0be61e9273fc7bb1d9e3b742f08e7e9abf357c86c4c0d8f7e1ef41868c0ca49b493483950d98f5643643d987bd27ba1e94761935b05864a749b7838506fa45629adc4811d8a385e8099072a7bb35342b54cc58d721afc8e651598f4a44943d38ec305863ba42b58d711a9a14e485c929d1d262f3c89f50d98f4a3b0c82c4d5f8f56357c60494210f4e1e948b4853b0a723b0c83d90b921b231543718fd91fbe325c32750d9a8421e9c8b485390b523e9aa0dc5b12835357e240932923c63042994d01320e63b0c3d24e1d822233dc0df81b31e5a3874a1087a72652357c86c844922b2404c66293dd1c2e47fa9eed01328421e9c30e87a91ac2473468c93dd0dd2371c9ad8fad1dd64a929eec7b308a6113c3d186af27ba48743da4cc582223cb470e87a50b62506a8acd3291c3a33dc796915928421e9c6b08481198945666af8e1d2652473468c91589cb338849ee8e591c454566229844f0f4650843d384e909ce45643da87a520e60e1c3d99289243a4f72662d4210f4e1a9c704901525ba331477f50d9a8421e9c86c848117a24adc70bd3950c3a4e6a86cd4210f4e358486c85450ad5358635386e919e235828dbc5a91f4d357e79681b3035206fc67b81110226043c70e93291abe1eeca1087a70de246dc70b91cc9ac318747934d5f8f761a3c6af8deb1ac1385e30e939a9abf1ea43dd868f28421e9c229844f08a211243788d5f0f46385c30e8dc727b24e6c710934d1bde040468c8ceb1b82372c07693dd09122fcc72c8bdf022e3b22994ce1d26521eec3478d530be61e92994d1e31e5a06fc0888e1d036633dc99494210f4e32542408c1120264ab264ad4211e5a1b843748c950f4a3b0c2b58c911f4e3ba46b85329a6523a9c3d9941b0f493a9e35384531d4d4ca635384530b621ecc753c44f239a1e8c68c8e5b27b9387667b81bf035206f40d98f2d0f7a387475387bf26523aa483f8e4321f20c5c22985b10f663d5441d87b5049e15ac2a287a9089e1e8c72d80450202488c0ba937f1fae3b2467c8bcd17a53d5622985af0f6a15ac2a287a9089e3eb43d18f551e92396c022908926fe0402754d1e31c3943e622787a31f5a1124228845321f21b8c34786910d0212043d991070f6a01149bb85450f523aa48098c5ea653478c3de82b10f6a3ba42d78c110902404c62f4ea7889e1ef475380fd061e38740df81bd03663cb491b8e8f0f7a0ccc3d187bd26521ecc94e82cf25a63ba42408f629d4f1ef41878e1d037e3a3270ec11119ee06fc7968e1ca46f3cb49824e1d8f761a3c3de8e1d0f7e3eb437190fd0f6a48dc76785f30f4948de3de868f0f7e3eb491b8eeb09ca4f5c7bc93c30ad616a46828fa69c3b1eec1878e1d260a4f5a70ec7bb0d1e43343d24cf78a5e44943d352119fae48427a8cf2d265203e41968f570f6643547eb8bfa99871eec3de939726523d5c3d982cd253933668098cd89e0306440c58d9b8f521eac25c8d9b1e021ef466192290f4a3b0c75a8f5109da))) (q (q (ReplayFast.packedGroup 6 0xd746228dfea6eb45e47ab4dab9d0e05c47a7527ba4f61eb46c987bd1b5606140c587a90f7e4dd477582c324ad4dd693d87ad1b5606143d4818b0f7e4dd43dd868f09c63f9a9bad27b0f5a36ac0c287a926ea49bc3da85af21d937fe30d8dfea4df4dd493d87ad1b261ef43d28dab030a1ea49fa82b11d0e05c46e18f810f4537fe2d7864aa6eb49ec3d681691b261ef43d28dab030a1ea49fa90131822062c3df937509a213742f985e90bc631147fb8deb1efa37dc1fb83e10c5637fc2438e0f0dae49bc8154dab8f4a36ac6a78e8d1b261ef4161927b0f5a05a49fa90131822423c7d48de925ea364426e8de51fc6123c24387b30f46116c23484672466396c85f8cfd2476047c86981490026018c3d3852902024c4494187bea17f1ecc8098285217a0c2461a9209217e1ed42db93149d1b49ec6c987bd0f5a1e946d593f51a9e05a47d482c325ea364426e84e11bca37346e191390f661e8c7468317061e1efc9a78fd7258e05248ae81210f6a33e46889140a69f364c3de927b0f5a1e946d593f51a9e05a48408d911b861e8c97a8fa909ba37943d98e5b09c244e4847810f022637a41618cfd2476047c0a48fe1269e1e9c11585291822435c2478bdb08d2434c0098015178a04040f08e211c9616dc3704e8da4f6364c3de87ad0f4a36ac9fa92f51a9e05a47d48d9109ba37943d984e12272370c6e684e3211e0b0c74680f901fa3d9c7ab811f22f23f8429487a69ecf364c3de82c31d0e1ed474784e102d23d9c7eb906117f60522830ce4f0f4604dc8309119209645026a7cdab1a9e1e925fdcbfb0305353e3dd868f1b261ef493d87ad27ea17cc6a78ffd0f7e0c3c744905f0f694fd61ae835927ea1eea6d5c7a524f61eb46c987bd1b560d74271903a9b571e946d584e320754c463de939701f24c426d5d27b0f5a1ea40ad908f1f52364c3de8da1022e1e946c882c31c3e13746f287b31b564f1c94e82d9269e1e8c6e193bb1abd4d3e6c987bd0586018c91d92c7269e1e9a9e3d27b0f5a1ea40ad81171b261ef46d08fa90586364426e8de50f6636ac70f8de9211e1a3c9e3848f0f46396c031923b19fa3bbc3d3933d269f14a49a74dab8f5236ac16b848f0d1e4a726c8c0bf019e49ec3d68d930f7a36443dd82c302d20d746f48cfd2836404c9fe541b819a370c3d14d91819a1e8c6e185f30f4945be3d1861b073a16bc8b7527b8a5e49ea7f5c7bd061e0d5c83f527ba24a1e9a81fcd930f7931ee63d903f015138fe3d28ec320b13ef63d985b70b5e3ef471f524b89f613d47074c27a57a1ed26e5c1690f4a1efc166835b0f7a0c3c6e58c2705861ef43df830f21123a2482f87b49ecf1ef43df82cd06b63d9c3d5818b061e372c613816924960b0c844524b8f7e3d9c3d5818b06b60b3460f8c190f7a0c3c92581691f521a3c161907f1c421ba282fce371c9e426e2f9938e9ecf1efc7b3909b02d20d6c3de82cd0f4a3b0c82c87b3050a417c75a9088a0bf1ef48a18eb51c85426e29487a69ecf1ef460f8c190f7e0b341ad8f6703160c3c92587bd06b605a415887b51c423ea484d87b3260a3ad494e4f678f7a148c3df82cd06b63d9c6cd8f0102c6423c79687a51d864c1482c87b31d6a4a727b3c5290f4d3e16829802d1f0a3b543d187a520e63d9c1f485e925dd2f9e73c8be71d914dde9bb81cc9b431eb4088908e985332f48324f119e0242029ddc6950f4a0dfc9dd8486a6ef33dc84051618bc6187465390131dd64e546228487091e0e141be8c851976458267bc11119ee06fc0d98f2d26ee364ca1087a71e2230a434787bb1812368480987a5258a15ac89f90151d861b6463b907320be4a2493d8fde98534ddc0888cf7037e06a40de81b31e5a30a43d29013091e32147f594211b263024761907b217231546c84cd99dd63362614cc290f76506c3d18f2d036633dc08893771e22315c9fd87b30f4a03346c98feb006215aca1087a71ac218742478c8503520f34864907b18e2315469b8fdf1cae388435591730d5e448c8f587b503a6457472590c118164b1c6028c031cf130a6a0d87a31e5a06cc0df8cf702224ddc78893fb0f661e940668d931fd615aca1087a70c3a123c64281a923c63b0c864907b18e231547ef8c291cae45cc6c986f1260e3c7c9ec84ed0f6a144482e9319243a1eac6d58dd6985342f47fb92a31852496472c87aaa7f73fac1c387a498af3cb40888cf7091e3fac6279377190a16dca108d93258a30242b58c57217232ec8bf905f18e246ae62c87c2997716a465d86e2a837044467b8f2d1d6e1e92788d377037e06cc78887a328361a3c3dd932923c63042994d4210f4e404c93f541b9e221e8c0888cf71e5a3adc3d24f11a6ee044467b81bf035206f40d98f2d1e22506a6d0d1e31821506e3dd94210f4e364c3d2916928363b0c3d991e3253a30246d090b920f63154994876d24f646ac70b8feb0dc24fec3744e17982211e470b51ab891e476c60890131b214ca66c994210f761e94761907b1a6e478c0669329091e476c608901323564dc49a85329a8421e9c3dd8ec31b2642e483d8c551a6e45a48f1929d1a9a1eac64693291fd63ba46c881012026381485e5329982211e49944f11a6ee044467b81bf035206cc796868f091e3214788923727d13c46a1087a70f4a45a43478d930ede1db41e68fa78dc2) (ReplayFast.packedGroup 6 0x3ec26b2cc870f5250843d687a50de23bac7208ff30f664a746f586fb0dfa35947be8f371be21d1c6fa4df1a28e321c6cd86f11dd650843d68e411fe61ecc94e8deb0f4a1bf43d48d651efa37c41f083e91c52379c7938fd920d23af43da82b106893f66a1087ad0f4a3fcc3d98e410de21eec7759147202631141fb940b272a121c7ec941d276e114c75d8c649bcf3e241878f269acb321c3d494210f5a1e9476186f11dd639047f987b3253a366c3dd86fb0dfa451c6b284bb097a4ce41678de71f120c3c71d8f269bcf3dcc64386f11dd650843d68e411fe61ecc94e8deb1bce4f943d487bb1d823ffc0418085046245149ca93b70f694ce699c87bea7cb1ea4a1087ad0f4a3b0c37d86fd235a3c046f890651efa178c9f24de78de23baca1087ad1c823fcc3d9929d1bd6321c6cd87a90df61bf48a38d93210246b4780920d0f7e379c74d8cff1b022fc437290bb0dd21d7425e864719ca1e9497190ac9bcf1eb484091ad253a37ac3d484bb1be93fce64387a90dfa16c47f98cbf0f4a3cdc7619064990f1bc43dd8eeb228e50843d68163190e0b446d68dd9253a3cb46f387b2990f50843d686f10f76058c7758c87253a4f043d94c87a8421eb43df8c870de21eec0b1914705b23f349588f8920921d0c3ad8f2d0f5619443c590411e921ecca058231022e3ffa7e6c6f10f7650843d68c8702c63bac8a38fcd235a423c79690691dc61ed46f587a51d861efc0b1907326021e5c374848127014c063d28ec30f7e3cbc7d693809f9b50843d686f10f76058c64387bf0dfa37ac7078dfb1f9a423c7968f430f4a3b0c77590690f6a4c047d69380a6031bc43dd86fd0f7e37ac7078dfb190e50843d681631f9a04448474fcda8421eb43d28ec31b2606147e69064990f1bc4a1087ad1dd61eec0b1901320861efc9ca86fb228e321c88594210f5a1bc43dd816320264c046f58eeb20861efca0586fb228e191c9d8908f1e5a3eba643d4210f5a1bc43dd816320264c046f5940b1dd6321c2d7864727421ed49d88fa908921e947619380990f335ca1087ad0de21eec0b19013260237ac77590430f7e4e5437d86fd228e364c7fd86e10dd6423c9588c870d8646b40c293b1239e1e9463e87ab0c7237ec6228c6d092e3f7c8ed522b8c321ed402486430c921d6c727901328421bc43dd87ad02c637643df86fb1dd6451c9158ff31d361ecc6879217243a4fdc67e4e3d8dfa50843d681851c79485e90b87baa4571bac7978695245538f63df87ab0e8650843d68d93235a395471e81ab0f4a3b0c7e18cc120ca404c3218db726013f0e3d28ec30bc638448324e3d8f7e1eac3a18d931ba2374c7bd8e3d0f4a3f0c61491b09bb31eb41ad8f01211d4f7e1f193dea28f50843d691471bb21bc477594210f5a4a44699816327821ecc938835b1dad49c6a1087ad27821ecc3d286af0f6a01246ec87590dfa1bc477592911a66058c9388e21200a3cb408881bb253a37ac16c93810f7e113c7d687a3201a3cbc7df8dfb1a1a474a9c0cfab23b6385c24350059bb250843d693c10f661e9435787b50d4e1bec9488d3302c649c471090051ff203147d591e702664e0475591da9bb31e94a1087ad228e49c46ec8ed528421eb49488d3302c638849df90730f66178c87a845319be11247908fc9089e4d3479681110d5e069407b87a30d4e1a0488987b509123f640e98d4b1cf60944125808b196e42d47288e7917b24c5a87ad2711daa50843d692911a66058c6c984ed1ee613cc35586af0d4e43d43da91db23ce3aae8e78d4b196e39426ecc6af1f561ed274ace3f0f6534ce8c387baa4e33b0c3d25291a5221ea4a1087ad02221abc3da8f2d0f4a3eac3539414a5231e9494887a928421eb435790f50f6a3eac9385291a8421eb43d287a90d4e4dec87a86db252136068d68f011b01380e3d390151c0634ca8b4cc2f235149f63d6818b06b2423a604cc091b26508493e87a9095e45a47238e950f7637643d58ec320f634dc85c8eab0f6633dc7848117204e3e2c63f85eb0bca371c8c08ef31d7d376625791691b26391c74a87bb19ee3b0ca108d9320f642e469b85111db6409c63f4e959b2612bc723927d0f52058c67b916928423b0c83d90b91a6e3a543d58dd90a221efc76d835b18fe478c9374e95895e45a46c994211c8e49f43d481631d8642e42898f091d2a045c8f180cf019a3ae4813926f0f461a54994835d21164f649bf8f609d2b12bc8b48d932842391c93e87a902c63b0c85c85131bc21ecc83d8d3719ee3c2463f8dc71db60d749d18f890f4645dc74a8109260a2f8274ac7b31cb63e241ae81631c0a375c9bf8e95258a405489c878f1f7a30c4973527d9b26508493e8d3718123b0c83d527d981249f46c984af1c8e45a42a08cf728424c3c3dd8f8b26fa409c34784f718fe12241fc8fa6a61f364c2578e4722d214dc784930f22f205a471791e3214a49be0668eb90f464ca460850a59bc21ecc6c99421095e391c8b485370f563b0c83d936d0f7e33dc717930f1e1231fc85293a30f46396c937929d17c20b3460d526f8be61a3c9ea8deb0e7949f66c984af1c8e45a429b936d0f7e33dc78480c524fa378460487b3261e45e49378c7f214a0d647708fe723c60a4460c82cd27aa4222937cd371d8645fa770c7bb19ee31fc7f38c191dc13f9e7ab80fea4af)) (q (ReplayFast.packedGroup 6 0x389c69291fd133a26cc4e58da7144240b47328d23213e2ac46cc8e631a3a39cc3d98eb50226063c8da8ad316823aec5f79147173a3fbc3708b91253a30447ca8bff2026303c6ff920b127238347388f97143e40e481a8d212696406c8078d0b1f8e2b0479d8bc11db13fe63d28eb104aa1ed41ae8169224a3c443df90831e5a4ddc8d692d926163fe422d84bb091e3ad4873939f0a193ac61ae8169224a420c7969377235a3ac48228185190e3a3c193925f0892335a92fd12506ba05a48418f2d190e3c4494187be99af1ea46688cd71b7e4e7c7b84c8786ba451c8cd504586ba451c8228e212335411689281691b360d748418f2d228e411464387b31a1e3ad472193051eae0b5c94e4c87a24a05a41ae8f110f7e420c796914725063ad47214eb1a24a3ac2747c35d228e3a3a8b5d14704a6382a6efcd0f1ead35466a887baa7971ea422d93caa30f18ac31885af0f4a3b0c3d48c9d097a0f8476a92c308ee11e422d8467220e1bb43cb87911bed3fe62d784491f5a4c2c7ad8f2d1c423fe2873c5af07d20f8493293fe9a0348fc68090a8a82746b40c8918f247e3402787ccf91e1e504a926d24d1da950860798102a28f451ca1087ad1b26439c7968111230e39043dd90450f66377c7c4916b0f4a321c0dd81a524be1efc9ae87b51f56479c90e941527da4a1c30592a9243550563d290730bd23b543a4874b282a30b49ef87a902724a9a9aed0e728421eb464381bb230e1eec7208f2d228e364c30c93b726ba4aa4608525fa1ce50843d68c87034a45ac6ef8f891e5a451c82287b3230e1eec72087410e864fb43da861924bd4fb63d28fab23ce4fb2643d4210f5a1e948b58ddf228e461c3dd8e41190e42046e392891c9e1854305861923aa37443da808720924ddc1ad87bf0e861eac79387a923a23b549ef8f39026e480a8e8d147190e42046e386190f6a3eac3d24f279bbe50843d690e7230e1eec7209147190e42046e386190f6a41249bb835b0f7e1cfc08887a51e5a3c9a824d4210f5a439c08887a51bbe3cb482491d11e4e1ea2840c7a51bbe439c796914728421eb408890450f66461c3dd8e4106ba1d947889081209247443df87a923ee49743d185b70b5e3aec600516b9d861e926efd0e71e5a451c82287b3190e3b6c7278ddf0c321ed4158916b1ff639ec3d186491b8545ae8a394210f5a321c76d86190f6a461c3dd8ddf06ba39043d28ec31f5641cc8098eb51821439e87394210f5a45ac8d691870f76321c8a38d931e621ea49588fd11db638a43d58f7b26f2333c3d14f31a8421eb479887a522d606846ec8e3f0f66439c8d691870f76321c8a38d932322308c229844f1ff21e8c02080631ea64e0c5f58df517c2377a6fac45125621cfc6fa871323994646a1087ad0f4a3b0c6ec8e3f0f6645ac64384bd1c52464480c90e11f561e8c3da8063019a01049b8928c9c53321c8a394210f5a3b6c7e18e28a1cf45aca1087ad03563cc28b5cdd928421eb48c387bb190e451c6c9916b211e439c1ae8dc71bbe4d1430c874327821ed43d28dd30f761ecc8f38fab27db1eac9f69019180d45aea1087ad230e05a43dd4dd9a8421eb48c387bb0f7e39046ec4f31a842321c8a391870f763cc48b58e9d0c2a371a798d42102d21eb28b5d4210f5a321c8a38d9322d642443df91870f763a746ef93450f4a41243d48f372842451c64391870f763a743d28dc71c9e4a246e98f3128223b52643c6f10f7650843d68c8706b61efc3fd86fb228e3d8479681a7208204443d98f9d1f121d6c39f87430f4a1eac92e85af0f6a3c9c3d484e91f56479c90e8117092247649354f279f5650527cecd930dfa1bec6438dd328421eb437887bb06b63e7426b835d228e1efc9a292ec9f3b364ca1087ad0de21eec643835b0f7e451c1ae8f9d0f6a3d840dd8f2723aa41043d98111034e3cb49a287fb1ba61e9490e900d196e3eac80c500da8421eb46438f6103761bc43dd8dd123aa021c796835b0f7e374c8a38fad201a1ba4324848120e532de3d28fab026e01a465b91bb1ca13d8637887bb28421eb464387fb1ec2424491590f70f5212ec25e9338a1ef50843d691ad0de21eec643835b0df61bf40c2904921ed48aea1087ad0de21eec64387fb1ec242441ad835d228e48ac8248e3d1e4d48ae643914728421eb437887bb06b61efc1ae8d93268a374c37d86fd25d93d86a1087ad0f4a321c8a386f10f760d6c3df835d1b264d146e986fb0dfa135c9768f610f561d0c6a38f9d24561ed47d590729ec31bf437d8c871ba650843d686f10f760d741ad87bf228e364c9a284d725da4f043d981ab0ff63bac08b8fe1202648ac90b93491a8e3d8475f8dd70106033c70f52ed8f4a1ea49b08f3722aa4bb299cc6fb0dfa50843d691ad1e024ce2643d4210f5a321c3788eeb1c823fcc3d9929d1bd6359479693e5211d35963788eeb28421eb47208ff30f664a746f58c870f521eec37d91470f4a3b0c9f2908f1aca3ecc6e69013188a4e547ee8ffb28560fdc3248d9f22e937366438eeb0f521e947618d9b0dfa451c6c993611b9a41a48328c9f0c161ed4971920504aa1efc6f382b106893ece64387a90f4a3b0c37e91471b261d747d98d65190e1ea4a1087ad0f4a3b0c3788eeb1c823fcc3d9929d1bd61eec37d914720263114a0593951fba3d24a1583f719e2) (ReplayFast.packedGroup 6 0x31430e845325e61eec884868f235a3bac7bc8e331afe06e46be90e50f7e1ea465c87ab1fda1e8c069811727093fb634784af1d6e1e928f1c0c5224a46cc97987bb228e12bc2b5868f23c646242298fed091e32346278d9d18c2375483e85a90b6a459c8b28cb11d9d36763478c591b39478e63b86510be61e926ced12519761f0c1c880cd0f454be68d99125228e15ac67b85af0c363754327911121d231dc97c8fed091e32346278cbb1b39442697987bb1bd61a3c85885f30f494bce9798ec30f494bce257835d02d24bcc884930523c642f2884c35d02d24bcc88491e3217944268d991090f7e451c257856b06ba33dc9b18d4d059a0b9c3d58d7120f634dc87480cf1bae040a9b1c35d02d24bcc9b1510986ba05a4979936323664494979816906ba12bc8a3856b0a8a1ea48848cb90f5646b467b82d923c642f46b8907b2172467c78c90d726fe033c8745109a60a44246ef540785ae0b447ab94070f7d48569fc80c702c24852979d12520264bcc96b87b4a5e74bcc78e87bb20261a3c76790b11aba33648a384af0ad6194489f87950f7e0d648d98c77228e1e94697907b217241948398c551bfa3f7c3778d051d0d34be1e691249abb4494158868f228e12bc2b590131c9e3de41ac87bf25ae1e4c6ae86e30f6616dc6008d2e9e3b44943d4901306ba4b5c3da82b11e3a393c30e919a9e3b46cc8929147095e15ac80992d70f6a0ac48d68f1d0c96194489f87b30b6a31dc3d2927f255a08c41158ec320f631343d1837d217231547df87c3049214e46828cf90f56049c8d752f3a28e4bcc3da82b1274a1eec80984af25d21a3c9b687ab19b2354c9d553a5a24a46cc809914706ba4e942a1854121ca3c2c89f87a5255a3b0c97b8db91fbd4bce2d7912520264bca8a3c52f22494d8e8f18308a24b1e9c8d9d1b3224a1eb2893d12726c546ce8d991470f7a39743dd868f0f4a17cc858938b0f7e38fc6e187b30f463e6475e51b3a28e1ef472e938b0f4a1efc3dd85f31b8646cc06687a2a717451c3de938b06b239743dd90871c9e09547d187b4a71744943d64c8188923202914c11721ad421e8a387bd210e1eec72e9228a6570ac49955087a10e44943d65087a10e4e2c3d28ec320ca44948a387bd1c6e376c7228e210d1e397476790b10dee32f496a84ad05621ed480585af271e44747ad8cbf24ca330464b8c7519ce1e4463387bf1aee0c3c39187251b462f0c6c4855d0c7a35ec1a590c719ea1b2296ad1470f7a4c147225087a28e3ad43de4e45a24a39129bbc18526ed3206640848e9c8b451c3de8e450f5a1a3c72e90871cba4b543dd4ebd8f6a39748588ebd180216dc9238ea0a36739743dd868f216246cc79690010f6a3e8c88e88390f2212cc2568f2d1eb638848838ff501fe44743258dd31a6e010431b86390b2a400c3d14f999f324e32758cdeb0e12422272ec2c31cba38fc3d9816906ba3ac494e93050f4a3b0c1ae81691c7e1ecc758929d2716419434791c71e023aec6ed8e5d252a3ea425691ad1f860ac43da85af1f46402c309911d1792454c7ad8cc10f5218dc6338fdf0f22061439e87ab218e1bd474d4eb186ba05a47808ebb1bb6397471f87b30f4a3b0c7588d110462393460887a31b860dfc2278c451daa121c7d48fc5056237ec88d87b49d6337ac1ae81691e023aec6ed8e5d0f4a3b0c8a38eb12716471c178868f05de1cf483291391b861bd437b87a31a9219348a98be90c6e37ec6fe87a91a1a319c16b82d919f239a43d58ddf1e5a3ea42568d07188e3f7c8638e9b892e3a6a758c35d02d23c0475d8ddb0f4a451c758916b21da4f0c3da50ed8f5216bc87690e70c864f2c7e28ff8a2d73ac478087a522d61ed42d793ff230e193a8b5c35d228e4f0a758c35d228e4f0c1ae81691d623c0475d916b1cba30f471f9295224a29cc48787a5181e0b5c72e8f011fc2377e6ef92829fc30d740b48f011d76376c7d4814b1f8a190c7f04c0f8f6a16bc56982d9181e0b5c5c88ab10f66451c5ce864b27fe3bec8098c450bd2343460890bd13563e548998d9519f21b8414593f11cd2304c7d48cfd2566291456089d9029605347c7899d1f1a28a44e789b31b32398c6d289cb1a3a288c6d38f931442389c8168d251cca39cc69193b31a4202fc81a8149207202340318a1f1272349a75dce3f0f661e948a38e371d0e393c1298ebb25c24ee48a187b527fe4c9494e4f019cba3ac471f87b302d20d748a387bf1e0240748b58e371d0e393c129808f01161ed47d1929d059a0b441678d9b2396404c85e8e051e1e3d5a8e5c7bf228e38dc129901d0f4a3b0c8398dc30f460aa415691caa2d70d740b48f011f52397471f87b3061e366c16893052539397672e87bf1d6a45aa72ed1471cba366c16193969cbb38fc3d982d102d20d748a382c31cba425494e8fa30f694a560b4835d228e388494a87bf058639748e093970f6a366c7d182d1253a3a5294ace21058645aa904c7b324664822970ce4f049a4b849ff4ff99f524c2a8b5c35d22d61e940b491471c864704727824d1d763af49dc91430f6a4ffc8098ff71a1a33e4992c2d9230d3ac67589325224a29cc1ae816926ee3fe43d48185148a28a44ec87a51d62094c1269295121e1eac6c692d913564fc47c690831e5a09543da8f110f7e4c2c6688cd5203e273c6d28a231f26)))) (q (q (q (ReplayFast.packedGroup 6 0x361c0c287a91bc60b0c6224de3a24a46cc3d287bf1d8605b48a3835d1b4246b46f690651c024d841f38de30c2e41ec85c8c551d62496a6c3d1b3274216c43d985af0f6a0ac47c287bf0f4a307c0b6914706ba368408887ab1b0e3bac7bc8c451faa44f437e8e8723f21e8a6c3c7a51d861eac6c393a106ba504c3d480c527421e94761835d09da3ad47b990ef1d8e16bc3da82b10b621ecc92093a10f4a3b0c1ae811102da371483980e706fe3c343d1931d1b764b1a6c3d1b3224a16bc3da82b10f4a451c0b6835d1b420444888848320f63bb48318e4f0c2e19246c38fb920e2376c70854138f4a3b0c25c8c231d6a3b1c24190729f0b44948d987a51d86451c0b6835d1b42044493e81910f561ea425c8f85018a3ad40738c2708d241eca09911118453a1e89291b31d0e4af415883db189238946d593a3263531268928c49062a040c3d5852926ad309e6139124983f0b0c1ae87a5188a4494161835d183e309e727861d0c36309a60fd1b3224a05b43d28ec3050e451c0888c1f0f7e49f43d5907720e603149d190531d66192c3d180e718723ef260fc16d05861e947618287183e307460c835d02223c143d4920720e6485487f4f05a24a192c143835d1bda05b416187a51d863c149b0922726264222913c2870b621e947618c35244e3ef43d14dff9a6e041a689cde3228e05b41ae81112752344c93e87bf018a37fc15882ad05521ed467b8107236644946eb935527fa0c2461b80e720a64fe4a0b916e99ef404c67b4dff818a044407f4d13a24a1eac2948de306ba044468987b50f4a0d746228dfe9a2744948d99077018a4e8c3d192991a26376c158939d258e34b48c285b10f654c9e8d9907720f6326693d87aa9bc746cc6ed835d1bc632649938d9320f60314892811127461e8c8fc90690f694c9e1ae8ddb0586378c74393270f6937fe6ff9124a64f37fc8924c99a24a326464e8e4f0c46384c99351f9856247e26f1c5e90f493ac675a8eb099ef16bc3254c09a28e423a9b5d36b0f5932ae8d98cab20c9391e8928e470f7a30248d98e470f7a1bf467b8ec326a13db63dd90431ed933de892852f19ee12bc2b54cf7a24a33dc72387bd1bc61bc43dd92f3202614bc2f787b31fc6502c72092fe9fc71a5414884af1fc533de67b85ef0f6533de8928cf71c423c2472387bd1bc61bc43dd8ca71d8614bc2f18f770c3a3ee48c093491d7e3c643df835b25fd33de8d9912525e6391c3de8de30de21eec7758ec325f61ed4809852f19ee12bc97f8e2f03721ea490b92a30f5645fc69b90550206422c90e937e9bc744947238c090f7931a68d987ab25321d6c63452f3a24a14bc97984af0ad54bce97985ef0f65413e8d991251a6e011482752f3a24a4bcc3dd90131c8e1ef42978c091dd6378c3d585370f524bfc0b192a29bc744943d18e470f7a4bcc3dd852f19ee378c34a828b050a12bc9db92190f69378e8928e470f7a3024809852f1bc6502c72092fe9bc7449472387bd18121e8c2978eeb25e61eec6f180d303b238ac3da92ff0ac20d6c92487be9bc744942f18e470f7a30246538ec31eee46047dc8eeb25e61eec78490131bc606e42b0908b1c5e1ea49bf92289bc7449429792fea5e7391c97987bc9c8f12bc72352f3a24a1bc46044e47a24a14bc8a38e46a34f46cc8928453222203fc83d9357008a469c7214cf79e5a33dc7234d979b2e390a652d1b31daa32d46b78ca520f5451e25791469a9b404c7758deb0e4e3fda8a3d1470ad615846a6936b1a9a1eec97986951bc6465475285f30f4946566a687bb232a1bdc37a8de306b21efc29e87ab228e4db42a4854b1fa61ed473b91ad26564bcc34a8cf723d6308491e51eb8f7647ac76187a4a3d746cc89287a90f7e1a5408b8d5b01c647ac24786b708d63d243718cef0b5216d407f87c31a6e3f6c776860d0c8a10346548f2ea32b35348ca4de39d6a44949958fd30f6a378c8c48ec30f4946268d991251a9a1eec9958e77235a46343d992f30d2a32ec8c49147217241ec6388c55232a4f5c37b8d7d1a0a439494c91810f5244ac880848f090e313c8d55195a0761e926a6d1251a9a3ad48ca8f1d0f520d740b48fd30f6a4cac979869519ee451c6f18d5920861efc96887b30b6249cc92952d18f561ed470292d1224a3f6c08152d19d861e926acd12526560d7475a8fd30f6a378c6a6919502d239dc8d692f30d2a0bbc8c687b3051648f26a6d1251d6a465478e87a906ba46b40b48fd30f6a39dc99592f30d2a35349518d591afa4b446f1918d0f660a2c9c2811919f94b461ae82850f6644946f1918c9ab344940b48eb5232a3c74951835d265641fc9eb8c090f49465616185370f5643941ae8fd30f6a46b499592f319ee41fc8ca8d590f66381496881089fa7451c979932b1cee449434a8cf71fa620a48748395073603942478487189e43f46488cbb0b5e1f0c63b864e9fa744948d98fd29cef4cac67b914708a6113c88887a301fe01143da8e770f493f4e30d85af1fa539de8d98ec31ced4cae9798695095e3ba2979d2f30f764cac97987bb095e1a3c97c87b523c644248fc87a2a2134bcc3dd8eb7a24a1e942f9927ea3c7478c97987bb095e1a3c97c87b519ee3adc3d1804501fd3ade22784af25e61eec3478eb70f49478e97991e320761e928f1d125228e12bc2b591e31c9e) (ReplayFast.packedGroup 6 0x1e3c7198e4f0ca217cc3d253358f5a0d743dd86f10dee0d643df90eb0562138c27584d71dd64cd46ed8e331c9e42e4665919d1942318c8c19114a66b1eb41ae87bb0de20d643df90eb0562138c27584d71dd64cd49b28eed1caa393c69b8e33062e455c75280cd1d6e1e8a752c7bb020205d40a4868f1d4a4e9c9b9806b24fe1e8a8abc72722ad4cd63d6835d0f761bdc37a83590f7e43ac27584e91dd64cd48d187ab24a23cb4088868f091e45c470f8bcf235245a43938dec979f1eec34791a30f56045c3df8ca11946460c18b8eb70f462f3c0358ea5274e4dca8b8d1a30f56045c06780f522e2435c96e9168a4a31eb415892510f460d7475b87baa1d70ac427184eb1dd646b48758cd706b20d740d387bb01fe3d3c37b86f11a6e4d5c7768e331bb605c48d187aa99af43ac8d682b109c613ac26b84e91ef24f3c85c92cb1fb603fc0808f2d034a044466b818b03221eac85787a9093612648ee91ff18b2123c65d915099af13ac26b84e309d242e49658c550f7e335c9bb87ab215e126c63f8499092a47fc243848f18b2313c8238e931e46324c3714cd789d6138c27490b91dd64cd43dd8cd7221e37ac6a6929d2769443e3df84d71e7e443c99950eba35a0ac427184eb09ae13a406280cd0f4643ac0c581850f7e1ea4a04931f1ef24f3c85c92cb1ac636b499d8f7d1e7e31bc823533b9a9a370a999d3331ef94cd626b86f726694c7e3d493f50f4943ae15884e309d63bac3d590eb0eba376c9498e3306b20d7472787bf0f7642e437b93af234244f2875c7ab019a1e8c06291ad09c6135c2748eeb1caa42449d791a921d6069498f933aa1d7138c27582b11ef23f6c26b90af017e033c875942119f946a61ac835d0f761bdc8d450eb819a1e8c06782b109c613ac26b8eeb1ef23f6c08190eb0dea4ff48098c689b971eac3df818b061e4e5c6e59374a49b493489251b3a3663552757d1b31d5d380e8d98e02a2c3458489250b9a36642e299dd33b224931ee8d98c7a9c1338248924d399a724492641cc8322493d167a29124a6a346cc9a85289a51244928c0d18122494bee8d992faa57f46cc95f4e359c6a44928c2d1b323094bbe8d992ee984b30948924c3398664492983d307224937866f09124a5d74bac8925387a3664e1a9abd357224941ee8d9907aa5fb46cc97e535fa6be449280ad015224935be8d98d6ea55b4ab48925299a3664a6293fd27f224931a693f9124a0ef46cc83b4efd9dfa44928c1d183224944ee8d9913aa347468c8925151a2a244928d0d1a122493d967b29124a6d30f348924fb99f7244927edcfdb2249392672491249d333a648924e9fa3663a7a749ce932249394e72991249ac70e448924dad872e44926a3c39b22494e861ca9124a6cb46cc85c4e139c264492826c829224937b66f69124a693185c8924f178c1a44928adc61b224942ae3129124a16718748924f378a52449296ec411224931fe2049124a0c7106c8925269884a4492848c41722494ebe20791249ddb46cc77652cba36641ea83cd1b320f14eb689283cf077e4eb49654d459fca3b0c3d24fe5822205b47f287ab1a8a4ebc3d481852122391c3d253af9a8a04440b693af2122391c3d253afa36644947f287ab03161efc06293af0f7a187493481110f4a418c85c8d3718fe4a2496e93450dfa3cdc957d1b3030a46b493487bd255e42cc63590aa9a8b03146a252cd86b60b349664d45a36644949d787bd0c3a49a485c8d4518d6044483d8d3702da31fc94492dd1996456c37e8cfb0f4a449430e8e47211e0d6c9d687bea2b746cc89293af0f7a49a430e907b1a6e3f943d5811118fe4a2477590b91a8a31ac0d5818b0f4a1efc62286fd227935168d9912502224ebc3de861d1fca1eac934907b1a8a42e462a8d3722b606ac0c581850f7e1ea478980c518fe4a2496e8eeb0f4a311480a864b0c721e1c62d8f4b1e2d456e8ad91b3224a04440b6908f06b61efc9d787bd0c3a49a483d8d37018a31fc9449349268a3bac3d2904d0dfa46cc89293af0f7a37843d982911a8a187493490b91fca1eac0b693512026178c84591811bd63afc08b8df6a2b7391c3d24d45a36644949d787bd0c3a49a483d8d37022205b46a2928925ba1bf437d84d722b6391c3d2515ba36644943de861d24d242e46658f89235a423c3d2835b0f7e1e243c790150bc6460c8ad4fe5a24a46cc9d787bd1fca1bf43788eeb0c3a49a49939365230a34dc9d08d451a8e1efc1ad8dad1ac64da27f2d1b3224a4ebc3de861d24d24a249838fe50f694d9689291b324d21ef464f9364a3e346cc3de86fd24d246b48f88c68a75f1e9476182c3224a4ebc92b87a4a75f44948d987b5275e3e143d28c1f228e05b41ae8da105864af47ed8d1325921ea40c881850f7e1eac7ea93fea59344948d98fdb21724b2474386fd1a8a3b6a743d1471b42044474391f90f454b263d28c4525924d8295ec35d184d4ebe1ae8111275e1ed48d982b11b260b0c062927b257a1eac72791a520ed4ebe89287a51d6a495a7c2d1250f4a3b0c2d787b51f0a14a43d591f90f464ebc1bf9072a75f46cc3d2816d228e0d746d081850f52044493e87bf0b5e1ed415893a11d86307c8d69013188a19242f485e3275e0afc6fb8dd7185e45ec0814f858b5e1ed415885b10f6616d49d087a5228e05b41ae8da11f0a)) (q (ReplayFast.packedGroup 6 0x3c7c3d290bd1a6e4d946658c552486192c80a859318b631cc64987b50d56378436e86d10db21ecc75c921d02023b946e485111a123f7c3e1840518a61222772cee50eae350c63490daa48742cc9b28169202617cc2f185ef0bd24a643d991810f56490c0c58e9121aa1abc07a8e051bae1ed4163941e986744b4944903f0f7a42cc9cd93d91e3e30cc3d290bd0f7a42cc81f936518aa1d0c6a28169269a404c2f985ef27221ecc6358c63248a310c2f187bd216640fc9b285e9230242f469b87ab1c424bb46eb81032132438c79691dd0f5149162f787b30be6404c92287a922e64b0a976c7bd216640fc9b2939118d617bc3d985e90be6404c710837f0f46033408086ab1bae4914976534d9a6e1d0c3d58d451c4242cc32590150b2618e43c5878f0c6e1ed46f086dd0db21ecc75c921d0202488c0788d19269a3fc47ef8d09990a3422896c7bd225a0d6c3df90b327b240fc944939b1e3e3e243d293070f6a30cc9d68fdb25964d946a2937b0f460dfc6de864b080a1b7436c8e032442121a6dec7a3272231ac77e537b9bc21ecc3da921d06b61efc3a187ab0d561fec71090b326f603347c081a70376488c7028d19269a36f477d864f0c964ffc3c3878f0bd2460c7cf4dbd8f6a074c0668e210b6e3efc36c8dbd21823cf460592c6a25b1ef489687baa17b40fc8d987bca4d349a49b24e919d221eb2a11c7bb284642f292ece470f493d963de86af1ec94e166f59384a5ff093c7054f899c8e1e92973c7bf061e4b9a6edcddb1f121ef269dcec320c949a69348d3aa1d73bac87587b525fe1e9492e8fcf184e43ac3da92ff0f4a49747e784eb09c63a7c9d0816902b604b43dd87a90dee3da494c91810f5634f46a88ebe9a7b138c92e92ff21d61ed43d28fcf274205a43dd86f709d6056c3d48f6925321eac69e8e9f235a32f40c58727185e37e26a8c7a9061e35443df4fcf86ba426c3dd53a189c643ac3da92fd0f46033427592cb1a8e4e8469b87a525fe3a7c2748eeb1f9e38849a186a919b620ec07f8d3f1e5a4e3c8098d4d182243f49188f71091e0df43d48c712136410a638c7bf0d86411c6388c731c1d3f3e87587b5271e3f3c87587b51dd6404c60885af0dc13f3e27190eb0f6a4bf43d180cd09d64b2c6a393a11a6e49743d292ff1d3e3bac7968fa91bfe415c8d682ad1f9e4ed46f5923f18de404c65393fd1bae1eac8488c7f184a49347b690bb06fa4d9a637c4ad0f4a41cc832847718de463c7ef87bf0b4e1b0c7ad523f9bd64bfc8d6925d09d6138c87587b51d3e135c37a86f70e5e41cc83284771bfa48fc8c7940721753f3e3d290eb0f6a426c3dd4cbd8f7641948588c631bfa32f494c8fcf19f54ed697f8fa9235a12b487587b509c613ac96593a10f4a3a7c77593b50dee1ca4397907320ca11dc6378dfd231e3f7c85d86c30f7d4ed67fb929d20264ed292ec4eb25fe1ef437887bb09c643ac3da8e9f0d5e3d94665816921561bf43d284e926a216bc9c8918524ba318c3d587bf255e0d6c7d4908aa5ff138c97f509ba2b6426a875c4e309d613a487587bd27ea34dc8278fdb1dda1e8c9848caca7eb13ac87587bd0de21eec9fa8fe502d21bec37e84e309d23bac3d28d1b1bca1ecc90e8cb506fe3d3c3d180cd265a04dc85c9351211745848599364a1731ecc3d287bb034e4d4485985e3202642e494c91810f56435c7028dd7211630d49044cb58f4a37943d987bb02d21ef48ed90731daa121c8098cb5182245548ee91ff23f642cc3d48d0f21724a6490b8cfd23021eac08b93529a3713ac3de86f10f764fd47f281690df6138c2748f2d095a12cc68d8f4f23b641cc76a91fb194a314c7d4835b0f7e42cc85c8f13249d3d3e3d284eb0f7a1bc43dd93f502d21bec37e84e309ae3bac1bf83870f461ecc82b80cd03a600c49bd921d05563d3c85b8beb19fa0a1496687bf26a24d14809921725d9346e79687a509d61ef437887bb27ea05a437e8d1b241a0dfc1c387a30f6603340e98031243a3d3c85b8beb19fa0a14757915526a148363de86a70f4a1bc43dd93f502d21bf427184eb1dd641cc76a9013196a45547d48ff71a9a46b49068e3523e237da8aac35b22aa1efa9fac4e325fd43ae8758e470f4943ae15884e309d63bac3d690eb02d2056c09d813d0f761ea43d286f127ea390c9ab932d27a543ae3d682b109c613ac26b84e91dd643ac99a8f79211e368485c92cb1fb63cb464687bb279e4d6434a93951d9a385c80987a51d5e476c6e18e430f46092406692c7a58e4cb29accc551976121c2478c59189e31c29e7c7bb1ef24b2c62a93cf1dd64d648f78e17090e316464451ef9dd647bc24787b3272a4f149cf8d0120260b4432586d51e7d322623c8c4f197632229acc7bb1dd631cc6378651202635347fb93591c1d32263e18f4b190a32242318c8f0f5241fc8578117061e3d0c6ad4c8d89d6138c1588f7921721bdc64686511bfa4192646c5f30f4931c66388c8d0f854cd63d690eb09c613ac26b8eeb06ba1eec37a86f1266a445471985f30f4938ce15893651c9e38cc7768d3706b21efc1ae87bb233a49e418b8ea5019a49fc3d15279a4f20ac43d590c522923e0493f87a2a22b3bac27583590f7e0d743dd86f70de2467488a8ded0f4a41946318dfd19f63a643838be3233144561ae87bb0be61e928cec2b11bb6) (ReplayFast.packedGroup 6 0x370c839923318c64d2483d8d371a221e8c16c90eb2096192c2c781db0b6e1ed477880cd26ad318e74f87a51d8641949cb927f06ba1efc63193512336393c89e4c639d86318c733cc2726c94d463d28ec326a149fe8758c32a72f4e5c93f90eb18654e5e74f8d931e6e4e5c3d5527fa4fe1e9476187b31cce1eec9e990eb1d3e367c3d583591cfa4e24896907ea71312049c4512d9d3e391c18587bb0be60d64761912d09da1ea47b9819126d639ac796868f270a421273ec7bb0be61a3c73e4d9f9d3e1eec2f993970d1e39f293fc7b31cce1e943dd927f0f4643ac6cf86952515367e3dd85f31d9d399e74f8359217a05a494e8deb05a21ea47338d9f0516508c6418e5b0f45399e74f87a51d86062c733918f0f560fa41f08f37225a4bbc23885e91c11367e74f90bd06b205a494e82d10f520b3c1668d9f1c8e3a7c0b483590f4a3b0c3d5830f1fd649f46c990b323663cb49b28e9f1b261eac3d28ec31bae4354871931920c6392461191611a224d826cfce9f217a0d640b4929d05a21ea43d28deb1d863cdc25c912d1b3e0fa41f083e718124bbc95f8f2d0bd238242388481070a42a42a68e930b5233143714e9f8f5a391e72387a49f733cdc7dc8e9ea17b42f47c487ad06ba436c1618c26a1b749fc86d87a9202a451c8b293ad0f49459687591650be61e928b2c7a322ca1ed485e91471f121eb486d87a902d2194431c90770f56045c7df50778c9619443da82b11e6e41dc9b2918d18aa4ebc62d87b29f7f192c02282b10f520614347918d0e7a1ecc6f58fbf1d9209241279128a2cb436c3d49015217a451c7c487ad02d20d742d7864b0e62459499384c3098e1eac9ec9242a64f4c9c69b8c991bba13b286dd0db0be61e9286dd1470e1243ac347873ca28f42f48a382b10f6a426c3d24c5b98b61ea469b87a321b63efc3d293d307460924127837d1a6a44a465983ef20c9451e8a38ec30f49451e8a390bd1f121eb46a281690f7e0d5c97e87b5058632646138fdb18fe1eac6e5830f24fa062c8bc8f2d231a1ecc90e8d19182a04cc9114d198d1e42f43df83571a320b348e493d498ff32649b292cb18aa43ac7c487ad1a8a31fc25c912d23423bf488886510c963cb46498c5b0d1e46347a587b309124e643d252fda2b642f47c487ad0b5e192c2f382c319324c9c97e91851a6e1e8c6e5918b20ad451e85e8f890f5a35140b487bf06ae1ea480a8191228e423c796868f091e3fa43da85af22b64cbc9c78efb252e1cbc7298c81189f32642764fe9a17a3e243d68d450f7e1ea48a3835702d206448478fe91e5a1a3c2478c4f05a20b0c8758c99184e32ec8c6922f0f66321490e8c0d09da4c9c9b28f731ad631647499392981b3b0c3d2522fa17a1efc1ab8f890f5a05a46a287a905a206448478f2d228e3fa4347918d0f6648bc2478c0d25fe398471880e119fa3ad461d522f9cb648bc3d14e6182d239843d291270be634ea961cf4b258549fe3d285f324fd4e6679b87a32732426c3da81d30d1e3b0c2f98f890f5a43ac61982c3180205a461393051d7245740228f810c9601ac7da8fbf0b6e4ab46a493572182312c9084c0186ba42f2956c7a3202616dc2d785b10f6a1ecc3d292ad03a608ac1188c011d8648cc9ab522f86fe1e926e0d3651d3e393c3da82b11b2d3dae7b58dc0a0f73b0c83d53eba2b64e3a6b7d3491add4d5e124935727d5451e8a3922f25d61ecc224845103220d643d28ec31dd63cb40d7903b05a24d6c8758ee9227243f47d68e8325ce1eac79b93871d3e41347dc938f202617ac75a8ff6a2730b443d29139202617cc75a8ff6a2731ed41588453089e1e8c022810103a61e9476182d126b6396c89c8f9b1f6a42c4836864b0b6e3efc8608249049e312c82d8cf9225233f47689028a0db113c3d187b50562011485887a51d864194229810105a24d6c72d90151c9e4d24859864520da382c9b093df0dc62f9c70a8fad1f493ba63d28ec325d61ecc22787a319663ba43da82b1008a178c858c6510c9a393c7df4ee98f4a4bac3d98eeb035e40ec168835921363ad494e503b9dd63cb41ac87bb0d1e1e9476185f320763ba4858906509b61bdc7bc926919553bae3d28ec3089e1e8c0c88359228e423c0b187bb213640ec3da8eeb09b60ac48d34ddd9f5a377280ad01525d61eca80ad015207e3e243d68c9f19361e9478b8f1f0f560614761835d19324d9475a81172302331c86b86511c0a404c2f98f7ea07f40fc92e87aca07f40fc6f687b49e3f3cdc76192989bdb1eec78b8c9b0f4a3b0c6f685f320764d443df8f1f1dd6387280ad0eb186542f685e87bca7334e6401887b29bdb17cc6f6536b82b6057c9b5503fa07e405464f8ca31c2616bc7b2920f1e0639d40b187a521361eea73ac7bf03224e3c80985af18123cb473a87bb20860b4415f8ec5219e1b8487e86ad238939d684d87a4a07f40fc64f8ca31c26326c73a50158f5a391c3d25243a28e061484750bd8de230ca78fcc9b193e3cdc94c53d99e5a4c2a7b2c3590f7e483e64f8ca31c26326c2d7920e9ceb39d47b2539b86ba1eea944c2c30f7544b625c912c99333cdc64c512da1d613b28aec37f070e1e8c3d980cd24664572619cc330f5a391c3d24c339866391c3d24c338f4a40ec6198ec30f4930ce61987bf1a8a44b49448e21207e1ef4859939b27b2))) (q (q (ReplayFast.packedGroup 4 0x3b0c7e7830f0f7e4a0c8ad85af261620b488584511e8a30ac6ff907920a23c9467085751992313c635939125e14a0e18787bf1a1e3cb49414fcf9eae3b0c15887b51f9e0ab46eb82a91c6e42ac79682b10f6a343c98587bf1d9e45e2855d0ab1b264bec96587a3185637fa83dd15b20f53f3e7e78e9e9c8f391c7484e419c823a7a742ce471d093ea67d48e9e9d133a2474f4ecf83163a7a78bc1851d3d423e723908ea7ff0d6474f4e999d324ffc78b9390a17b42f47674dc385ae1eea986c2cd0f754e5e74f81630f753d1e7a38e9ea7374e6c74f52eba5d64e5c3d287bb0be643ac9865397a72e1ecc6e18f371d3e49fc85e816906ba4a746f58e9f0f4a41946228d96a0cb1ea43d28ec320ca41cc70083e707d2411c6b78c551ccd35be7618d6f20f5411e1c287bf0f52411c7978ddb25264ea439f83451e2636fc99891ff095a1ba2797c7bf1e5e3cfc31b8fba9b2f3a7c3df87a90f4a3b0c2f485e31b2e393c83d936518aa3b547898c2f1bed3c4e7278f131f753b563df87a51d863b5469c8dfd19963cbc9258fad23b53cde79b927b0f55370e6e18f3724f61eaa6e1c7b324fe1e946e18e9f06ba42f48098f7f0516178c2f48169253a0b5c7618c271b824a648c087ab030a045c6da4dc39d3e42f43d9927f02d20d7494e87a51d86) (ReplayFast.packedGroup 3 0x3a643d485af184e41ec64e8ca1097a0f8489b92132276351c96153979e5a4e6c3d59177272e3b0c6e18f571a1e0cb478b4f2d8d1e43ac2f990bc9d9f3b3c79693051bad3b3e6eb87ab1d9e4ffc8bb908f1c823a2484d87b49baf375c98693749baf375c3d58ecf27fe45dc7108f47253a42247d487b30d2a43ec3734dd78f563b3c18793ff22ee375c7238f6a9d873b0c94e90590f65391e7a38e471d0a4a747fb8bcb17ba1ecc8098bfd26be31ec5fc8e36a6eb1eac767830f26e9375e98687ab1d9e0c3c9ba5177a2ee4a2274cc5af1d3145de158909b0f693c5e78b91769a1f3d5c68782ad1bae0ac43da82a91c42)) (q (ReplayFast.packedGroup 1 0x30ca85ed0bd1e5a4a2497550bda1d61a3c2f990bc9e5b0ac43da8f2d26d24fac2f485e31f713cb615887b51e5a45dc3d5936924f64e6c76787bf272e) (ReplayFast.packedGroup 0 0x3d290bd21d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002000200000000012012010000000000010001000000001020200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000200000000012012010000000000010001000000001020200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002000200000000012012010000000000010001000000001020200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 53, 60, 96, 112, 160, 169, 172, 181, 184, 225, 241, 256] 0x10002000200000000012012010000000000010001000000001020200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
