import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xb85692d0)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13583a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe75c7250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x148e8a288)) (leaf 0x2023fc7b87f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd1d9c244)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x129e4c276)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xfbdf03de)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x17e6f52a6)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xc3d8023c)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11de34466)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12c828)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14b866)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xdc5b1360)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13466127c)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10760740c)) (leaf 0x1da3346288d)) (.fork (leaf 0x19a27446885) (leaf 0x17a2ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 2 3 (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [128, 123, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 12 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0xbdd742e6)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xc214424811) (leaf 0x11762726c)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xecdd23a2)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x153ea028e)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd65a5348)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x13d8ca)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1025fd260)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x15226444885) (leaf 0x158880)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xcad8e240)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13a8c4)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14f8ee)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe0dba372)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13be704de)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x10c611420)) (leaf 0x1e2384688c9)) (.fork (leaf 0x13e2644b893) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 10 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 7 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xbb56f238)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x114621440)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe9dcc252)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x14685c)) (leaf 0x1fe3bc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd3da0246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12c6514a0)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfe5f525e)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x184f022aa)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xc758730c)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x139842)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf55e3258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14d8ea)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xdedb636a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x137e6827e)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x109e0c416)) (leaf 0x1de37c6788f)) (.fork (leaf 0x14224447889) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 3 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 35 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 38 6 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 25 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xc0d7a2f2)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf05d9256)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x157ea8290)) (leaf 0x2023e4708c1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x12581a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x13165b27a)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x105603404)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x2bf)) (leaf 0x1b23244c889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xce595242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13b846)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12e82c)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x1776e72a2)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe45c124e)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x142e7e284)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10e615428)) (leaf 0x1b635c69853)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 24 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(start h 7 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xba56d2d8)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11361f43c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x129822)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1458da)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd2d9e244)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13c848)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xfcdf23e2)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x181efc2a8)) (leaf 0x15a2ac1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0xc4d82302)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f637270)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xf45e1258)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x14c8e8)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x12681c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13f84e)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x108e0a412)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1c2364688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 28 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 25 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xbed7623a)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13783e)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xeedd63aa)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1488e0)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x13065927a)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x131832)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x2b7)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x121892)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x125643274)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf8dea25a)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1736df2a0)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xe25bd24e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x142854)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x10d613424)) (leaf 0x1e238468851)) (.fork (leaf 0x1ae27c4c897) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0xbc571238)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x115623444)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x12a824)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xd4da2342)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x12d6534a4)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1005f925e)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x188f0a2ac)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x120890)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12263d272)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x12d8aa)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x14e8ec)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xdfdb836e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13a66d280)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x10ae0e41a)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1a626c49883) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(inc h 3 4 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 10 4 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 35 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xc1d7c23c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x138840)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x14a864)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xdb5af35c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13365f27c)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x106605408)) (leaf 0x1da3346588d)) (.fork (leaf 0x19a2744688b) (leaf 0x1c236450899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x122894)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x128e4a276)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0xfadee3da)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x17aeee2a4)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe5dc4250)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x145e84286)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x110619268)) (leaf 0x1b2354698c5)) (.fork (leaf 0x1b22844c897) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 24 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(prev h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xb956b2d4)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x112e1e26a)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x149e8c288)) (leaf 0x2023fc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd259d244)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xfc5f13e0)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x1548f8)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xc458123c)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11ee36270)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xf3de0258)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x161ebc296)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xdcdb2362)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x134e6227c)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x108609264)) (leaf 0x1da3344684d)) (.fork (leaf 0x19a2b446885) (leaf 0x2023fc608bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 2 5 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 28 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 5 6 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 25 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11d88a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x11862926c)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xeddd4254)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1546a128e)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd75a7248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x12fe5827a)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1035ff260)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x2b3)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xcbd90240)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x124e42274)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf85e925a)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1706d929e)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x12789e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13ee764ea)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x10ce12422)) (leaf 0x1e234464851)) (.fork (leaf 0x16e2644b893) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 11 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 7 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xbbd70238)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x114e22442)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xeadce252)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14fe9828c)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd45a1340)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12ce524a2)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xff5f725e)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1568fc)) (leaf 0xc216428849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc8589310)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12163b272)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xf5de4258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1696cb29a)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdf5b736c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x140850)) (leaf 0x1181f5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x10a60d418)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1a625c49883) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 3 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 35 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11e80c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11be3026e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf0dda256)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x15aeae55a)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xdadae24a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x13e84c)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x105e04406)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xcf597242)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x128649276)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xfa5ed25c)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x1528f4)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1288a0)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1438d6)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10f617268)) (leaf 0x1b634c49853)) (.fork (leaf 0x1ae2644b817) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 37 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 27 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11c888)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x113e2043e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe8dca252)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14ce9228a)) (leaf 0x1fe3dc7787f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x123816)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12be50278)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12f8ae)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x12621441803) (leaf 0x15587a)) (leaf 0x820fc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc6585308)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11fe38270)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf4de2258)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x165ec4298)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xde5b524c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x136e6627e)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x10960b414)) (leaf 0x1de3446788f)) (.fork (leaf 0x12223c46889) (leaf 0x2023fc788ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 16 2 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 6 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 13 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xbfd7823a)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x119e2c26e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12b8a6)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1576a7290)) (leaf 0x2023e4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xd95ab248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc217428821) (leaf 0x130e5a27a)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x104e02262)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x19226444809) (leaf 0x2bb)) (leaf 0x15229444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xcd593242)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x126645274)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf95eb25a)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x10817b) (leaf 0x151872)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe35bf24e)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x141e7c284)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10de14426)) (leaf 0x1b635469853)) (.fork (leaf 0x1ae2644b887) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 24 2 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(start h 5 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 8 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xbcd722e2)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11662526c)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xec5d1254)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd5da4346)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12de544a6)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1015fb260)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0x13222443885) (leaf 0x18c7112ae)) (leaf 0xfa1b42e84d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xc9d8c240)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12363f272)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf75e725a)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x16ced229c)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xe05b9370)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13b66f280)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x10be10266)) (leaf 0x1e234466891)) (.fork (leaf 0x1a62cc49883) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 23 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(up h 68 [67, 66, 76] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 7 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xc2d7e23c)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11d633270)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf1ddc3b6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x15e6b5294)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xdbdb035e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x133e6027c)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x106e0640a)) (leaf 0x1a23346288d)) (.fork (leaf 0x19a2744888d) (leaf 0x17a2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xd0d9a244)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12964b276)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xfb5ef3dc)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1538f6)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xe65c5250)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x144858)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x11161b268)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1b22844c889) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 37 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 24 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb8d6a2d2)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1358ba)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe75c738c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14968b288)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd1d9c336)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x129e4c496)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xfc5f125c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x154878)) (leaf 0xc21741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xc3d802fe)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11e635270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf35df258)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x14b8e6)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xdcdb224a)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1346614c0)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x132834)) (leaf 0x1da3746684d)) (.fork (leaf 0x13a2344280d) (leaf 0x1822fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 2 4 (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 34 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 19 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x11d80a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x117e2826c)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xed5d3254)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x153ea053e)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x124818)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x12f65727a)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x102dfe260)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x19226444885) (leaf 0x18ff182b0)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xcb58f240)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x124641274)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf7de83ce)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x16fed829e)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x12781e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13e6754e8)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0xa212423845) (leaf 0x10ce12266)) (leaf 0x1e234464891)) (.fork (leaf 0x13225c49887) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 7 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 33 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 20 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xbb56f2dc)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x114e2226a)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea5cd252)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1468dc)) (leaf 0x1fe3bc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xd45a1246)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12ce52278)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfedf625e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1857032aa)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xc7d8830e)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x120e3a272)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf55e33c4)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x168eca29a)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdf5b724c)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13866927e)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x10a60d264)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1a626c4b893) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 3 2 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 52 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 38 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xc157b2f4)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xba15429845) (leaf 0x11b62f26e)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf05d93b0)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x157ea854e)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x12589a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13165b4b4)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x105e04262)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x63e)) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xced96242)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13b8c6)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12e8ac)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x152874)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x128820)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x143856)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1348b8)) (leaf 0x1ae34c49853)) (.fork (leaf 0x16e2644b817) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 18 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(finish h)⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11c808)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x113e2026a)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14c69128a)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd2d9e33a)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13c8c8)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12f82e)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x181efc5f6)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xc5d84306)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f63746c)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xf45e13c0)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x1656c3298)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x12689c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13f8ce)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x10960b264)) (leaf 0x1be3446788f)) (.fork (leaf 0x15a2744680d) (leaf 0x1e23b4688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 6 2 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 19 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xbf57723a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1378be)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x12b826)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x156ea6290)) (leaf 0x2023fc708c1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xd8daa248)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x1306594b0)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x1318b2)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x2b9)) (leaf 0xf21d434865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xccd92242)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x125e44274)) (leaf 0x1c236468861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf8dea3d2)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x173ee02a0)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe2dbe24e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1428d4)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x1921a428849) (leaf 0x10de14266)) (leaf 0x1ae35469853)) (.fork (leaf 0x13e2644b817) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(start h 4 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 14 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0xbc5712e0)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x13683c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12a8a4)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd55a3344)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x12de54278)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1308b0)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x15787e)) (leaf 0xc21742884d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xc958b240)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x122e3e272)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xf6de625a)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x16c6d129c)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xe05b924c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13ae6e280)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1338b6)) (leaf 0x1e2384688cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 7 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 53 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xc257d23c)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1388c0)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf15db3b4)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14a8e4)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xdbdb024a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13365f4bc)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x106e06262)) (leaf 0x19a32c4684d)) (.fork (leaf 0x15a2744888d) (leaf 0x17a2ec4e89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd0599244)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x128e4a492)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xfb5ef25c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x153876)) (leaf 0x3a06c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe5dc4386)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x146685286)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x110e1a268)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1b22644b889) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 5 2 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 37 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 9 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 34 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xb9d6c2d6)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11361f26a)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe7dc838e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14585a)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd259d338)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12a64d498)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xfcdf225c)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1816fb2a8)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xc4581300)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11ee3646a)) (leaf 0x3b83f0700dd1b43506605c))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf3de03be)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x1626bd296)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x134e624c2)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x15a2344280d) (leaf 0x1a2334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 2 6 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 34 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 31 5 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 19 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xbe57523a)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x107151) (leaf 0x118e2a26c)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xee5d5254)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1546a1540)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd7da8248)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x12fe584ae)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x103e00260)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x15226448889) (leaf 0x2b5)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x121812)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124e42482)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xf85e93d0)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x150870)) (leaf 0x3a05406805)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe1dbc24e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f6774ec)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x10d613266)) (leaf 0x1e238468891)) (.fork (leaf 0x13225c49817) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 4 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 11 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 33 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 14 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xbbd702de)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11562326a)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xeb5cf252)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x15069928c)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd4da2246)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12d653278)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xffdf825e)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x1887092ac)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x120810)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x121e3c272)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x12d82a)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x14e86c)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xdfdb824c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1408d0)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10ae0e264)) (leaf 0x1e2384688cf)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 35 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x11e88c)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11c63126e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf0dda3b2)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x15b6af55c)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xdb5af24a)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13e8cc)) (leaf 0x2023c4778ed))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x106605262)) (leaf 0x1da374668cb)) (.fork (leaf 0x15a2744688b) (leaf 0x1da3345688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x122814)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128649490)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xfadee25c)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x17a6ed2a4)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe55c3250)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x145683286)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x10fe18268)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1422644b889) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 18 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 34 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 15 2 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xbad6e238)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11462126a)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xe95cb252)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14d69328a)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x123896)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x12c651278)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfddf425e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1558fa)) (leaf 0xf21dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc6d8630a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11fe3846e)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf4de23c2)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x14d86a)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdedb624c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x13766727e)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x109e0c264)) (leaf 0x1be33c6388f)) (.fork (leaf 0x1a22444788d) (leaf 0x2023fc7c8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 3 1 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 22 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 6 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 19 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xc057923a)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11a62d26e)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xefdd8256)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1576a754c)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xd9dac248)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x130e5a4b2)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x105603262)) (leaf 0x1ba344668cb)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x2bd)) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xcdd94242)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x126e46274)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf95eb3d4)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x176ee62a2)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe3dc024e)) (leaf 0x1171b3)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x14267d284)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10e615266)) (leaf 0x1aa34c49853)) (.fork (leaf 0x13225c43817) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(start h 6 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 8 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 20 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05404805) (leaf 0xbd5732e4)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x116e2626c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xecdd2254)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd65a5246)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13d84a)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x101dfc260)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x15226444887) (leaf 0x18c711620)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xca58d240)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13a844)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14f86e)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xe0dba24c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13be70280)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10c611266)) (leaf 0x1e234466851)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 18] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 7 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 33 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc357f2fc)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11de34270)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf25dd3b8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x15eeb6294)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdc5b124a)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x133e604be)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x107607262)) (leaf 0x1a23344684d)) (.fork (leaf 0x15a27446885) (leaf 0x17a2ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0xd159b244)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12964b494)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xfbdf025c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x17def42a6)) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1448d8)) (leaf 0x2023fc7d87f))) (.fork (.fork (.fork (leaf 0x10714b) (leaf 0x111e1c268)) (leaf 0x1ea354698c5)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 12 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 34 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 3 (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34fe69d8d3f1105354644d88a3115534ee69d8bbf10dd34ee69d8d0b10bd34ee69b8d3b109d34de6a78d371079353e41a88371a97352c39c83c307961cd402d873a9a97015c02f8735078e1cea6a2cd491a8a245a6a4c9091a2a242a6a2cd431a7e228c6a288ad113a21e44404d459a8e351469b8d3b1a1634fc5df89051146241c4778d4d11b6230c6a4883d109e352c42f886f1105353647a88f311921e144654d4b9a6e34ec6858bbf11862314455889b1a9220f4427885f10de21e443f4d49916622c447a88f3106a20dc04b84250e7135166a38d4511e1351e4718d0d11c935166a28d3f1a86237c47088c9119621e4440889d1a7a230c6a0c8b10f0222ca69ec8a31159350e69f8d43110d34fe69f8bbf10e134fe69f8d0b10c134fe69d8d3f10a1351669b8d449a7734dc69d883e9a6f34dc69a882a9a6f34dc69c8d33102a205c405880d0ffa1fa43f187650fc935166a28d3b1a7e350c5df8d0b118e228c456883f10a221844388887113a21e44404d439a862efc4394d439a86342c4314d439a7e350c4294d3f9a7634fc4214d3b9a7634d44164d3b9a6e34ec40d4d379a7234dc3ff4d398fee341c3fc4d459a8a228c4574d459a8a34fc6a18bbf1a1634d444f88a1111e34e4416884310a6218c4398879110934e669d8d371032206c40687ff18ca1fe26a2cd45177e342c6a18d3f1a6a34ec69b8d331112222c43b887310c6214c4208843106a20b440c881b1016200400e87e30fd134fe69a8d3f105d34d64118d09104935165df8d4510e92efe4338d1310d135166858d4510c9342e42b8d0b10b135166a18d4510a9350e6a18d3f108a211c41a882f10462efc4124d459a8a350c4244d459a8a34d44194d459a8a34e44104d459a8a34f44044d459a8a35043fa4d4597622ebc3f04d439a6a34fc4184d359a7234d440f4d399a7a34e44034d3d9a8234f43f94d41975e2eb43ef4d3f9a6a34ec40e4d359a7234d44024d399a7a34e43f84d3d975a2eac3ee4d3b9a6a34dc4014d359a7234d43f74d3997562ea43ed4d379a6a34cc3f64d3597522e9c3ec4d33974e2e943eb4d2f9a5e2dc2698cb6f1a5f1d245b64d239a462972696cd2314b534ae6918a589a53348c52b4d279a462952692ca531a471d045284d2180121ea40054d1f80121e9c0054d1d80121e940054d1b800a1e8c0034d19800a1e840034d17800a1e7c0034d1580121e1c0054d13800a1df40034d1180021de40014d0f80021ddc0014d0d80021dd40014d0b80021dcc0014d0980021dbc0014d0780021db40014d058e961d0c3ad4d038e921d043ac4d018e861d2c3ab4cff8e821d243aa4cfd8d2e002a67dc695001533e6349800a99ef1a440054cf58d1a002a679c68b001533c6344800a99df1a1c0054ced8d06002a675c681001533a633f800a99cf002c33e800899cb002c33d800899c7002c33c800899c3002c33b800899bf002c33a800899bb002c339800899b718d40034cd98c66001a66bc631000d3356317800699a718b40034cd18c1a001a667c60b000d333630480069997181c0034cc98c0a001a663c603000d33162ff8006998717f40034cc18bf6001a65fc5f9000d32f62fb80069977001c2fa80049973001c2f98004996f001c2f88004996b001c2f780049967001c2f680049963001c2f58004995f17440014cad8b9e000a655c5cd000532a62e58002994f136c0014ca589b2000a651c4d70005328626a8002993f134c0014c9d88ce002a64dc46500153266231800a992f11840054c9588be002a649c45d0015324622d800a991f11140014c8d8886000a645c4410005322621f8002990f10f40014c858876000a641c3dd000d32061ed800698ff0f640034c7d87ae001a63dc3d5000d31e61e9800698ef0f440014c75879e000a639c3cd000531c61d9800298df0ec40014c6d875e000a635c39b000531a61cc800298cf0e5c0014c65872a000a631c2f90011318617b800898bf0bd40044c5d85e6002262dc2f100113166177800898af0bb40044c5585ca0022629c2e3001131461708008989f0b7c0044c4d85ba0022625c2db0011312616c8008988f0b5c0044c4585a60022621c2d1001131061678008987f0b340044c3d8596002261dc0090592002a61cc009058e002a61bc009058a002a61ac0090586002a619c26b000930c61348004985f099c0024c2d84ca0012615c263000930a61308004984f097c0024c2584ba0012611c247000930861228004983f090c0024c1d8482001260dc23f0009306611e8004982f08ec0024c1584720012609c235000930461198004981f08c40024c0d845e0012605c005045a001a604c0050456001a603c0050452001a602c2130001300e10880009803083c0004bff841a00025fec12b00012fee094800097f3035c0044bf781aa00225fac0d300112fce068800897e3033c0044bef819a00225f6c0cb00112fae064800897d3031c0044be7816600025f2c0b100012f8e057800097c302b40004bdf815600025eec0a900012f6e038800497b301bc0024bd780da00125eac06b00092f4e034800497a3019c0024bcf80ca00125e6c06300012f2e000806100052f260248000978f011c0004bc5808a00025e1c04300012f060208000977f00fc0004bbd807a00025ddc03500012ee60198000976f00c40004bb5805e) (q (ReplayFast.packedGroup 6 0x11e42504c0f8e72028404e877b056e0aec60a8c0f185e33fa796ca5f0afe2982795c47309413ca660f8c1d02d13c9e39f80c503753c961ac878f069d3c8e742873a9e4311cc2634f1f83761cfa78ecd1b1a013c6e06284550e7d3c665b98e7316e93c5e39f844d0e6d3c560c8873c9e27100c39b4f1183ba1d42746c21f1d193c3e1818d029e1b22341f9888e9e17049c3b881249e1301ec11b4f079256124c4964ed78e763b5c0924f058ece0282781c38f0e693c0674d871c9dff095c3a64efd83de1d8c6db4efb9a6a353a774c73900a63ba277cc257056d3bde1d0838e9deb297c2c58a609de729c453981d703c21d425e9c7390e7a3b34051818d03260d945e98cfe9de33bc413782791da633fc12582b89de30aec15b82511da53bbe09881929ddb0f941f88d009dd70154774c0771cc93b9e12582511d993b962e487469dc7399403b87349dc3100439b4edf8e9e09bc1bb4edd889a1ce276dc31b0e9d3b663a382050ed6082a76bc73b0ed2048a76ac55102621cf2769c28f052a33fa768c47909fd3b3e1d484a09adf35bc14080a29d9b02140448cfe9d971a842ed86be9d931cf40c68bd903213b1e1bc874e9d8b04c40a185089d8706a42a9873c9d8311341408e649d7f017404e4ebd8c2618746804ebb8e7e02f40dc4eb98122384467f4eb78a8215442b94eb5828605c2759c5db0bd23ac610087469d5f2fc40788d650e793ab625180e71d5703ac6814ea988721ce2753c7370752189c1ff4ea5889a1ce40298281013939f66e183071cfa1aea751c6fb0e9e0d9c39e4ea18e9a1b743794e9f84061d1a74cce990ec635a274ec6f30e993a6e36e832f0e993a6639a8bd117ae009a74bc0a50e713a5620387369d031f2c3a38e930e6a09dc7404e938bca08743a24c2997a22f5c6b587369827304c6148bd119fd3a460b784e902861cf2747c6eb0e993a362ef87469d1715542a8873d028605ba744c3550f560d42743c3510e993a1623984c69d07063c39e4de99bd21d3a740c747039a080273fcd4b00aa391c3a34e7d8bb61d1a73dc0df01c21cd473cc3a1094139de2a685789ceb0a041bb4e73863a1b2c3a64e718e8e086c737c1c3040139b65f88d029cd71d1c101879b040d39a630b860f1a01399e375874c9ccb027439c4e6383da1d12730c739086a1ed421c4e5f860e0de272ec6ab0d4e341272dc31b063a13fa72cc40b082a1d4a6efc4891bbd395e1db83bb0ea539563a7831b06f5394e39f87330add39463a7831b06f9393e3a783611c9b0df43ce837a9c971ab43548d049c931d3c137835f06f5391e39d86a1098d39160a786cb09fd390e23c85089c8313a426f81729c7f1d343908d589c7b0dfc3a74e359c6a2bda719ce33168938ee71a8af89c7338d457d4e379c662d1a71acaf31a322bd2719cb411a3e2d0a718c74f06ca0dea6f6c4b31bd938960d18e249c5f1cf407c82fd06c637440d6818c9c5b1d3c137837b185a0af26fecdfd161538ae6fe8b0c9c5337f45874e2796360a7c58e4e25864e05aa711c279046d388621887389c3f066c0dd4e1d9a3a0b5270dc5390e793866322874f05161d1a70bcd17063208da70ac5e90bc2384e0f987449c1b34647064e11883a025439e4e0f8e7e11342b74e0d852a0922705c6cb1c130ddc3a74e0786c20de2702c1f10e89380e1bd874e9c031cec26587bd099137fe07c82ff024137f65838d1b161137ee1d0846f094d37e622b856e9b9712ec6e54df785d60b526fac13102a537ce378874c9be31af435d8cef19ee34126f7c63b0c8634026f6c4ad1a0937ae37787cf0dd537a618c83769bcf347434e85890d09379605f84510e71378e6668d009bc3192c6804ddf892234126eec197035235b26edc3a90941376614583769baf0a0413e873907921d1a6eac47708d634126e9c73b01ca047a6e8c73b024a373e07880f91a05373639b83e50809372e25e80f51a0a372668f8d029b8f094c1268cfe9b8b1aac3614dc386121a8c39d4dc188f213fa6dfc73f1ade15ba6dec0bd018236ee2b7873e9b731bbc3a64db783ea1d126dacba3176534466888ad29b6734445684db19a222b3a6d7cd11159934f669e89989b5b34f44cb4dab9a7a26526d4cd3d1325369e69e89909b4b34f44c74d459a8a24a26a4cd491229368e6a489129b4335244884d9f9a92243a6cecd491219351e6a388ee9b37351c4764d999a8e23aa6cbcd4711d136566a388e69a87350c46e4d939a86236a69fcd3f1181364669f88be9a7734ec44c4d8f9a76225a6c6c87910f9362e43c887a977f2efc4364d89977e21aa685cd0b10b9361e685885a9a6f34dc4264d4f9a9e20ea6c2cd4f107134d669a88289b0734d44134d399a721ff26c0cd390ff534ce69987ea9aff34cc3f44d7d974a1f526bdc74b0da135e63a584ea9aef1d241b54d758e8207f26b9c74103f535c639a80250eba009a6b7c4590e6d35b62ba873e9ad70e841d58d69805a1cd26b3c3271acb137c27481709ac7153c6b0c47309fd357e39b83a907fd35760cb81709ab7121c2478d049ab31d3436d86ec982b0adc60a82ba9aaf123424b8d049aab1d140e1821b03d9354e3a285db0bd21d1c0e181ec9aa3176c35086ba9a232b246888aca9a7b262c687898c9a8734fc4628d431a7934fe69d8d3f1aa1350e69f8d43113934ee43c8d3b10fd) (ReplayFast.packedGroup 6 0x23e46cf4d879b0e367278ccd8711f5366e46c8d9a9f37235c6cd4d9991aa36626cbc8d31b313cce7998d969b2b233c6cb4d879b0e3652799c8d11b0f361c45a4d479b0e22e269dcd3b1a8d363e6c78d469b0f22946c388909df7361c44a4d399a723bea7eecfdd1df536d65d08db49b031f446c04f998fa63602697cd2f1f3134c66988f329a5f34bc7cd4d319a623c627d3cfa71f453ce679c8f369f4f3e9c7d24f399e723f127d3cfa71c6d3ce679c8e329f4f2cdc7d34f39966a3ce27d6cfad1f513ebe7d78faa9e7b3cf479d4fad9f5a38a27d7cfaf1c553cf679e8dfc9f5b3eb45824faf9f5e2c0a79ecf3d16013eb67d68e389f5f3ebc71d4f3d9e7a38d27d6cae71f593ebe5728fae9e7b2b8c79e4d25947a34927dacfb51f3d3ede7db8fb09f733ee47d94fcd9f9a3f227e7cfcf1e813f1e7e38a051f953f464ee8fd09a7b34f47d04dad9b5a3f026d5cdab1f8536a66d48fd69b4f369c7ec4fdb9fb625d46d24d9d91ee36726cac8cd1b2934de69b8d8c9b0f361c6c54d379a6e2efa6c3cd871b1134de69b8d0a9b0f361c4258d85101e360a6c0cd811afa1f9a83ac25920e73e0c3a250719ce61d3a717cb9f174236d261bcc371c5d3c86790873a9d4b11647524ec188b23b026b7cd6f0e7141be375874c9abf03146af4ff39fe61cea784cd171e113b8e1e48ee2a0db0ea439b4e759cea1d3a73fc0531cfd3ade75b873e9d173b0c745506b83721cfa6fbcd1d1bed37e66fc873e9c47345c7114dff9bfe1cea6a9c5e11aa53c96792874c9eb33a8c7ac4e899d121d32834cd07006d419e0c9873ca0cb063439e50639a2a0362830c53d0e79417e2b9873e9a1f343c26e505d899a1cea82dc4cb0e7541662bb873ea0af15c439f4d0d9a1a111a82ac5330e79414e29a873ca0a314dc39e504f82421cea826c1ef0e89412e1a7874ca09310d439c504780521cd2822c0270e69410e376874ca08314ec39e503f88661ce281ecd1b0c6d40ee6908698a073345423450379a260f7a81acd1f0d1d40ce2cd8744a0633464124502f83161cf2816cd1d0d0940ae092873aa053049c39d5027823e1cea812c1bf0e7d408e1ac874ca0430d4c3a6501f86ae1d3280ecdeb0e99406e377874ca03306e439f5017837a1cfa80ac37d0e9d404e267873aa02310c439c500f886e1ce2806c3930e69402e0508738a0130ffc39b500781461ce2802c2050e8d400e68b8236a00308243a34fff813e1ce27fec4050e6d3fee01587349ff3009439a4ff78b321d127b3c5970e8933f667e8f669b9703fc6e54ff58e7a325c64c853a9fe7037c08f4ff18dea19ac35d4fef8e9a1b1c74e4fed8b8e1d1a7f5c7271fd21af434f8e5c9fd31c9c35d4ed99a2e1802612cc2518563b627f3c6af0d621d4a7f2c5e10d753f8e3a683271f0d3d9e6788f669ed710c47548cbd19ae3daa7f0cd1f05cd342668485a307693f7e26f8e909a7334e44094fdd9a7220427edc99b13393f664cd899e9faf266c4d04fd593e627da7e9c9f313f13f464f989f49f9f286c50f4fcd943628827e5ca1b14393d067a08a2e9f933d045184fc79e8228b279ecf3d15d93cee79d8b149e733ce459e4fc596922d2a79bcf3716a53c6678c8b769e673ccc5bf4f359e6a2e427e1c99b13453f064cd89a49f7f27cc4fd4fbd93e627f27ddc9f313fd3ee650d8a229f6f286c5124fb59436289a7d9cf4114653ec67a08a349f5f3cf45774fad9e7a2bc27d5cf3b162d3ea679d8b189f4f3ce459f4fa596922d327d1cf3716a93e864cd89a69f3f3d0451b4f9d9e6a2e4a6a4cd49124d3e6e78c8b789f333ccc5c04d459a8a24fa7cbc72f0d853e5625b84af1a093e4e18683131a053e46263873a9f1f1cec02e8307023d3e36739831b0dd53e2e23c84730e6a1cec0298dd29f13331c664871a9f0f0d543a64f85894632442504f838c521cda7c0c6db1d393dfe11186ba9dc71ce46a583c51dc53df672e86c29ef711e473c4f7987421cd27bbc3a7073e1d4a7bacd4b00a610ca7b9ccf11a093dc66788c9b1a093dbe091873a9edb0ca41ad4f6b990234027b4c175032e06fa7b3cc971a093d9623c847308fa1cd439d805302413d8e029873a9ec33d2439a4f5f84461b127aeccfd1a093d6e27085029eb33a6c1c1871e9e030e040d28f009eaf31846814f5598f231f470d4f538e7611d41df8d7e9ea3176c3a380551d653d3e26f85089e9b0e0474d81a50e353ace2ed8eb303861d1a7a5c411083634027a4c74700b239c27a3c47b08da39727a2c0df0e693d0e39b8739086a10c46368c8918ea1d4c1cf840718d6128a79fc3910e69364e6a583bf079239c439a4d438e6a00943af80289aff131c39d4d338e7612b42664d4d8e6a037c0a94d358e6e0ffc20386150c3e31e46804d4f811a33fa6a3c8a3115135166a28d499a92351c69d8d8d177e342c69b8d4f1a6a34e4408880d10160eac39b4d479a8e34fc45188a89a8f351c4818d9b1202353446b4d399a7234cc6be87d30fa235fc3f187610fc9351e6a38d431b2222cc4588d9311921e044654f419e821cf479f873f145606745144f41945615845144f3f94563b0c5144f3d95d2345c5754f3b9e761ce4589828316213cee5898e1916213ce659c8d1d16753cde5a78d2116a13cd65c78ea317193c6678c874e9e672dec74d8b7c9e6339cc1bb4f2f874a))) (q (q (ReplayFast.packedGroup 6 0x3a3435d50d78e9a3eac8688457089a1ce4140845906121cbc86b4ea59f56152439d83090ad6434422b844d0e720a0422c90d78e72360c35d87351d1a014c6074ec1889a1ce4140845904ae1d141d190a31d82402c6198bd11b8d3eae7d590d1089a1ce414090d71cb6382286bc4571f5643442268739050211642a485411c121cec39e831706c60d9486b87351d4a433c84f8023003e036c1268d03057a306c6ed874505d2381286bd0d121ad436e34e8e5d0d7943661958e86a1af0e8425050d58d363412869cb1b217e2c72851cd4b00ba014c85150c99a0a13942569040a1473c0c2be8746a0ef341472e9076a1571d343138e669b1301dc27f4fab889a1ce4140874d1c16434425083fd203941de36b871ca17f196485f4c23984605ca6c1c3a109413c665b086b316bd34e67d18d391b2e36844918f191b3a25247d28da71b06368c4928939129e35246a2893d12a2366c4b48e3320ee3eac4b28e37137a26e46c489d3139e272c7d88fbd1f7e3f4c7a08f9f1c6a3f3c83d90aa9bcf1b1c6f350ab9f92349c6948a6d14d629a45408a7d14f22a5c5498a8f1fae2abc55590aaa1371f2c35e4f059df21d12867c73b089a433c39c50d188ae113439c828108b211e4239846d08f61cd439d8053181e43441848e8d21954346226845908ae1ce414084730e76434423c87351d4a01cc7828c3300f2426c84f8dc7057a0a5c23d846d1d463e2c7b290a30e7a154486450d188f21cd4226873908e61cec22c84570502014c23d846d181e1d343978e8d218e1aec1848e0aa19f3c140298187209d433615e8795057535be2ec87469e0b113439c828108b23c146b750cb8e52397435f50c98e52397438c50c79be23a72862cbd917aa05a2861c4b31a0943060e38cfea17f194c6804bbb97761d425e0cbc1001a1d4285ecc2d19fd42ee1f18d00a1730a6c1508750a16f052c0a38170a16b2a842d28a9ea15b2a0c53f907f215942ce1f78752a1631b5c74e50af80e61cd2856ca9715262ab455490ab9f86420e7e08add15b6420c5df8b2d1b4942a66a584c5209d429e1b190a58aa21cf2851c107030e402a850c4c5204d427e039807919fd42761968f86a1373b4c6e382bca133096c312874ca12f0ef43a95095951a2a9a849ca8d15453f465328a749b0f361c53d4d2594ca29ea71dce3b1a493f1e7e38d249fa7271c7e94f3b9e763f4269bc9c71fa13f167e289ae9fb73f6c4d74d899f8a26d279bcf3712b9367e4a2895c9f4b25144b14fb3923e24c26cec91f126d3cce7998d9c9b2b36546ce4fcb9f96361e6c38fb31c7738ec714ce291e773cec7d5cfab1f8b3f147d28f379f463cda61bcc370e753e8e7d18d9f1e333ccc78c4d6f889a35ba799cd471e653da67b4873e9a7334e46c44fdd9fba34da6c7cfdd1b1d34ee7ee8d3aa1233f746c44fcb9fba3f2a6c3cfdd1b0d3ece7ee8fb29c773f7471d4e299fba38a279dcfdd1e753eae7ee8faa9f8b3f747e24fa59fba3e9279bcfdd1e6d3e8e7ee8fa29b3f3f746cf4f199fba3c62799cfdd1e653bee7ee8efa9a8f3f746a350859fba4212847c5630da9423632f8648a1171ad424e50898dfa1302843c315044d34fe18a81fe9a7734ec69f4d899a7622ea842cd3b2109363e6c78d889df73bec45b4d379a6e22da842cefb1179362669b88bc9a8f34dc6a34f9d9f3a2e626c6cd8d173134be5b28d2e9f4f3e9c5ae4da59b4a2d727d6cfad1b113f667ec8d88a1073eb459250819fb22c92688cab31a213f5e5598fd6a0ff2ac47eb507d950e2a6a83dca8515353ed65438a9c9a47348c5374f419e8229ba7ddcfbb1f6938e671c8fb49f633eec7d850799c723ec283bc9c113ad35f64df89d69f3726fc4ec4d3d92da34f26cdc96f1a793ea64b78fa89a8b35144aa4d919b22366a69fcd3f1f35360e6c88f9a9df73bec4534d379a6e229a6c2cb9b173936063f18d809a171f946c04f998fc63e626c5c7e51f313ce679c8b5a9f5f3ebc6c54d899f5e2c9a5dfcfaf16413cf679e8b1e9b173cf45914d379a6e224a69dcd371a753bee69b8efa9f3b2e2c7ce4d8d97123e7279acb871e6934be5b58d2e9a632da46984fa796663e9a6d2cb311f4d3eb65708fac9fb32b7c7d64d11958e34427ebcac51a2136ce5618db29f872b046d94db1957e36c27e0cabd1b6136be55d8dae9f432ae46d74fcb9f9629da6c3cd8714cd3f2e6c38a629a47293c6914f41949a348a696ca4b1a593f265248d2c9a57291c6954d27948a34aa694ca431a513ece7d98d269a4b28fc6934d879b0e34927d9cd8714813ed650c8fb49f63285c7da4fb7942a3eda7cfca131f6d3ee65088fb89c6b283c7dc4fcd941a3f327e7ca0b1f9938ee71d8fce9f8f281c7e74d879b0e3f1a71dcd8714113eee4f88fba9c7327bc7dd4fbd93da3ef26fec9eb1f793efe4f48fbe9c57279c7df4fd393ca3f4a7eac9e31fa538a67148fd49fa3277c7ea4d879b0e3f42714c9e11b0f361c4e24f3b9392361e6c389ac9f57361c4d84d3d930e34f27d4c9891a7936b64c28dac9c67260c6d64dab930236aa71bc97f1b5536a64be8da89b4f25ec6d44fc59f8a369a7edc9771b4d361e6c38fda9f8b25e46c3cd8712b53e964af8d879b0e250a79bc9471b0f361c4974fa39266361e6c3891c9b3f361c4904da391fe368a6d0c8fd1b413c6678c8d9e9b3b) (ReplayFast.packedGroup 6 0x44a28d4c7450afa46a2863c6bb19d6431a8f6c3090d8547ae39c8f4b209147a6738874720663fdc0e88e8d1d613f867f0874ea3cf12c42558752a3cb01541448e64a2731d141d291389ba711cc6e951e388f2142a8f0c6a52059477e39c900f0f7640428eec737074240228edcd4b0792409a6c8caa10b522a7a5e1c35d1a0535c68228d7117861d426a0c73707420ffa86bc57b1db130167d08daf212747648494bb5976a30143a84beb97d6340a749ce930bc202f486b4d459a9225046a24d3ba2da34ec46588c91a8236428eccab522ea2ada8ebcafd20ea2bfa8eacb59229a2d5a6a4cd4923a7246423e891aa2db1cdc40683ab101536468488d90a23f447c8b68744a3a30ea480451cf874211d42504fe1863638228bcd11d22f21cf25dbc5510af1473636c9042a3671e5c80f4edb8e9e3a8c1448ec6a3631a6c7b9909a978b189c5e24be597ca46c403b87350e6e0e8476d874d20e212848558e8f1f0a33ac3a290c7236647328d8c737229a46c4350874f0e8e46fc18d8e730e9a42ac3a291b31d1d43262a290c8a367188c31591b2a36346c45f2d14d1ce92f16311862b23661d128d8c7371db646c439d812f025a45343a6907121563a847478e7b0e8a188c31591b30e8e1f2c34e909b0e9e431c19082811a2a3e1476390cd056e0eac1d082190e6a014c053904f1ff235ac5e28be518c2078c0f387511a062edc7f051cd8f961d1a8e5c88d21e2223a8e4cea32029471e06e8152a38b297c0e58a60a387146c8e0d14b02e146fe3a782891c1146f6080873ca3770d147474f4580ba0e847a283a90e8a0e848dd5085914642128ddc73500ee46e61d583a1236f1cd40e18ff8a36b355c25250059d3e1e4480251b1a29a1d3c8d8831b20ed46c639b874d0e9e45348d88f8d20ef1d3c1408e08a29b370c3a751b1a3621d34311862b0c4e1d148d987470d421a6c34e874f05023b1c15e8ea302ea453439a81c1034a0e1483b846f1b0546ce10d827f056d46c63a7831b1ce946be4598421116131fe63f8c831c3546b639e8ded208146ae7518f00a3530e947b351a7838a1d128d2c5410e793afe1448ebea347139c28251a1877e12046bf519f8d621af28ceccfd0949466e39c83bf202146666608ccb1e95465e0e58e62a32b14b428050d985d24362892c73d027e44928c9cf111df9464639c83c12021463e5b086b316bd463607c8f149bef07246fb518b94e61e4c538518994be074453051878346405a8c2c197202d460e2368508a30322cc04788b0a0430cac810517f91661074458517d9366272a8bdc92d229624aa8bcc9591b96255a8bbd04f1bfe03c4681502185d240828bacaa10f322a7a8b9c47908fa45c639a8059204d45be07b804f1edd3e667cc838d1b0145b652f858114c145ae82687911c0945a68b48718a193432439e516999de1c6a8b3c92d1aae24aa8b2ca7303b629c28b1cecd2015458653c8a8ea2bf37247ca515d9cca1e04053515b9d9a40ba8acc5e10d793fd67fa84a4a2af3fd47b9503988f611b46824c9b992e326c81c5155892a34128a4c41f2291454e7318c4b1a05454613f8746a29f1b6c74e514d8e76014c7f9514b9aae348487550839a4a2a545578fc31fa22a445559082a2933ae420991479a3234028a2cb1b0ca22c7262ccc592001450e6a581191afd45062528cfd20b937566ea84a4a27f1b647a5513d9bc21c6a89dcaa103ee2a7a89cc5811ecd40e682990390916396289bcdcb209d44d670d9051193a41da6f1cc7d1996340266cccd91bc544ce58d8b1d05220a5c67f51318db21c6a897cfe70aba1c72896cb611f262d7a895c41f08263402894c4a50f5a128a893c73d026e44960788f14a237102488d51239a5e3632890c40d082e1d4a88fca5f038a298288ec95901f6255a88dc40f0ea544662f386baa22f3d2c39e813b19023a0c20f8d009d6b359475a873c9dab154476a873d035205c288ac4bd0976341277ecefd0e8943762508f8521b9444e364863d0b0a3b62888c739077e4042887cd4b01321ce470c9010a21b1ce41dc900f081e105c680510b87564022884c9591f2a255a883c1b71b75441639c863b19b2403a881c7390a863d2c75451018e72150c7a58e60a1ff26a40a189aaa1fb0f841f48d00a1f72a8454f90e10b421d4a725cb611c962d7a634c735073a3a546348f3ea1f30a6410c82bea1ef1cf4078813f20cd3c460ea8f10a01b1cec07b900ca1eb2b5c7468ad49bc319346f050f39ffa43c6040807d19fd43be7398e08a1db3a3435d50eb81ce3aaa794cf29218a33fa874c4791b05430e0758c4d18aa128c1d5904c9cdf1d1c02c8e6e9a67417469990c2a1cf1d343638e8ea1cb410c67984a49ef301dc7bc9008a1c722cc04588b0a1c32a842d58a9ea1bf29cc0ef8a7098a705bc62981729cdf39bc3a34be997d23aaa649cc951926410286ecced1cb93df623b846b1ef93f863598fe0a137426c3614de398f2378a7c8cee31c8d3b066258e129cff3a3435d500d809a413a79fc7351e7e1ebc80650d19bbe128a850cd4b21413a966e59050a1af0adc15d8c2d1b8d3eae7d58dc321ae3a3439486baa1af3eac6e190d71d4a434422b844d0e720a0422c82b7181e352c73f87351d823e42867ce5d0d89435e3a68ea51f56434422b844d0e720a0422c90d71b861cbc6bf8d4b181e)) (q (ReplayFast.packedGroup 6 0x3b642818583028647d425250a38e8e1d3c92c874504ae444c23e922d21461cf2916c5471cb63c92851c7270e8e1d3c321925922261d1439b844f1ffa428c1d3922d01b6038c12b85db0ce2323c73486cf198a408c8ae8dc31fda0ee47f386bea2bb382480a82af06c63bf46288d029cd31cfc32192590e8a428c01d82571db2161c73182b502f21cfc0cb9016a227190c92c86190d923b648898e6924a6161c39a87450a8e038c06d873d22ba0d041748d0305fa496e1b19014a2bb1d1412b873f214600ec73182b522b949663a686190d921cb474752578a8e3d3a734ccb3196a39a486b50d58d3a435292ac5db1fd21a7472e909aa4a711f427f80df0e6a0f042c28f0307421cda928c5851ded48f65478a91247a2a2a927c7371d7a4742926c0db0e69492e1e090109e5b46247968746a493113480852478e72113c80852459e7a2cba76ac1631da9490e22b9008a4831cdc1d490a2a47f095c3a2523d9512462c7e8523b85321d42819d0330f8e3fda91ccd4b00ba35fa6a7c0871a9d48de6d98fad15b648d67e08db123b22a9275dc1011d7537ce36c86151be548ce6bf878909a148c614b8291217e344c67f4eeb9dd61ce2917c44d20112f565ea8cfe99db33b46488d04a45b1cdc227922a995f1cdc6578cd91eee3c4a915cffd18ca402289ac721226948a63118736a03f1ce47328e97050e3b3260bd04b182e407a913c31f04a609dc0e68f089b9322cc458917f1d721cf275dd1091d763722708c8b31c2222c2912cb2b1e733ce45b152058e6a342c00a8d8a9b43368490252159a96379421292150e7144e67b391392447074439a5221940614bc50051ff92b212d44ab4fad95ba3eb45df91fea43b4874539521f80720034823521d8b2629c288fc4e50a11482e3138736984b1d1c612920aa313462488f873499d701d467f4ea59f5a3ebc8ffcb2d1b4943fe4d489ab21fe13a439e4ebb92b2255c8a8c4b502061cf27aec4e50a0d45a68b48f5d0e313e0e1838e08a437486c746873707521d3c14085e1017a0adc7c19151094213f480e51518e9e1cdc903921b0bc245447468281017a0adc7c183a902f63f8475d8dc31ade1cec23991fea2bb05e48c251ff8e7635fc8a191fea42f29cc2c78a709d2732a438a4edba1d624aa63acc751afd362664f905ca1471cdc2279008a4371d3c90d91518e6e3a3405e915105020ea415b8f83214610bc80450a39d1a0a0405e91510e6e0ea4851873b0f7a12828a8c737075218843379008a4371d3c14087371d1a0ea490d8e731c12370c6b7873b08e617846bf80bd22a2352c7c191ff981e10b48044d6f860e35ba90dc73724361d34313901ca437486c2ec8746a437486c8ff874f050236247638edb1b12370439a8055062e0c6414092070bc21ae47498c0b00e602f48a89217014e45741a18d631d9a405c27f873b0e7a069423d8ea51ec936266e08735060e1cec2398d631b1233aa90dcdc10e6a1d3c1408e091c0617643a383070e763a4c6b1807319d702f48f251ff8e9e0a048ff8dc31d8e33ac2ec874699d71cdc6e087350502015418b83a909fe33ac2f08e93094601cc05e9151014e3e0c1a183370a0a3c4c5ea8bd90a2248668a5816ca3ff1cdc3a78281240e0ea405e92171ac613fc39d847b0bb247fc3a38f8306860c1c80490171eca3b1c76d8429034a128c0be86c319fa414290bc2810e6e3a341d492170c4219bc8045217856e303c85183430e7640642399142a40f3a3439b92071bca115c226856d0e721d3c1408fab181e3b1c6a58dc321463c8a78ec3e71e39428e39c83a9181e014c39a84792145483e9078e96a42b09fc6074ee39bae3b8a909c27d060e3f82908c41108363af2903c7371d1a0ea4903874f20123e0c3e482b704fa17643a3520f84f63b32906ce9b1d693c761fa8f1d21e1482e13682baa4131d343138e8ea2e719a415b4f0f85fa3c3a903d2070e7611cc39b83a90941481e0db8737075217643a39207060e1d3a6d1cda32021481e90391730941481e23984a09b4747ec7544d3d8af206940e04c8d8aca32346bf905d18de1d4a7b1c54b0a923d8c39c4d3986823a3a8b6c5e50bc20ada841c37b0e9d48068149201204d475e74685db056d47568ea91d7210542b68ea91d72159474e8e991d722da475469c4fafa3ae3eba7e5d1d322da3f2a714d1d322da38a27d1d1d322da3e8a6a2cd451a79366e6a28d9a9f5335147d44fdda2da3f726c7d16d1b1d3bee8b68efa9a8f45b46a35085a2da42126ced1d31b393cce8b68f329a7734ec6d15091a2da42427ecd1d71fb1361e8e9916d1b0d3eb68eb8fac9f4f47547d34fb3a3a63eca6d2d1d51b493ce68ea8f38a103475c8404bbfa3ae2efa79ed1d71e793cde8b691d31e6d3cee8e9916d1e7538ee8b691d31c753f168b691d31f8948168e98922a407474c4924d499a9224f2900cc5b17ea340a8ffc5e122a1385601d84a0a3fb1d3c1a082811c0639d462b8dc3187a47f439a80bd06921c8435d90ed056e0b042f08e7d185a1d1439d82e91a06385401d84730941385639a85db0e8e01542f087450386385460d909f1ff22fbc7fd51fd8e6e0e8423c84a0a2a317942ec9151056d47ee63c8cd71a0147e626f8e42a3ef15446ee873ca3eb377c6ab8d5ca3e7113c39b51f19ce63a8c7014d09a06e342468051ef891a) (ReplayFast.packedGroup 6 0x3c5e545918b1511479687581729f133a3435d5261a4c237947c4874709fa128439b873907421cd403b91e50e9d4986930874d1e2e33146f28737089a1cfc0cb90169e2f05ec78b51f3a3e61d3a662ccc50e7e113439b4cc5a0e233148a68f890e8e48fe91f874ea0d745348e44cc5a4c23e243a384fd09ea13ec8388d6b198947ce183923f84fa38226b5c74f23e21e748e44cc58e9a05ec3a78ee31c3610946bf830704fa3822771cde50ace069480b4c858942376c8e9509d8e9a093484e4f89a4c213f427d90711f1240547048c270e9e3794642873b0d423b8a642c7370e9a32146f28cc5202e35ac6ed923e9f1341c4930874d190a1d3c6f284fd09f645347c48737198a405c7718ddb0e8a095c7168d6b8e9a3e1c73d84a107421cd40ab832d24a3054c675c07b19d53b8e39d8ee31afd37966f287369f13498427e90711f1249443a78d6b0e9a32148f9906b022e1cdc22787391cca0a1c13a8c169ad7331439b4c1785fa0c0c83581170226054c39b874d089e376c74b874517b233fc60b82e90942340c5fc8d6aa3e747cc39a8737074212827c4c73b0e4e3542642c17b0e7e331439b5261a0e2498439f8cc50e6d494e8a69252a14b0d948524cc58e9e113439c82811f56380a930c72124a249848a6907117ca1ce48e48cc50d9213d427d8175230e405c0d281970e7a410470d8c71190a3d2c7c486d90e3a1c6c6508cae9a6745240cb9066a3e701dc8f98738a4c3498466284fd09f641c40ba8d331ab2188c39b4d338d8e1d3c92891870dc2405c0d281970e7a371435d8d330cc639f48e4871a9ab3494466281751ab2410c63b92610e9e1b1c27e84fb1dd6065c3618e5d0e0e3fd2775ce9b24a21b0c35d8e5d0bb61d1c775844f0e6d3bae39c828924723bac732873523de42da6acc1a5202d31de66284fd18ee06946ac4c77998a13f463b8d59a4a2405c0bd8d590e6d31de930874f24a21b1c27e84f509f641c439b844f0e7231dc3a382891dd61cd41d091bf23e20c1c39d81970d8612a467891ac98ef4984934c5db0d7549860ba92609ab312841fe8d58a4c349443a78cc524c21d1c36384fd09ea13ec80b84a10d761b0c0d2926918ee174c2528ca518ce377439e9061208239648f882810e7149a68ce86c2a4c313ec27e874f198a09f4930830723e21cdc9288d7f24d2052c80b81a522ae43b490a52699a961d3c8f88cc524a239942129157034a05d480b51d3a3721d128abccc524a213d427d8e1b032e05d480b4cc5a0e232fc39b52538bb61aea87acd6f0d75355e1838746997f1d3c7d58cbea4c31d3c13e8e0a997f1d3c22687390502380a64dc7391c3247aa740d14d1d0132466488c9aa4bb0aa492e4d499a92254a901cd4912a134ee69d9202a4a3379439b4c37851a1d3a6f2c4591bca1cfa86dc7cb21b53e467c8873aa3873a6c8e151b18d3a46c28bbd1770e7530e661c8c369e5330bc7944c6998d21cda699cd330e753dae7b58738a497492c39c5249a4921ce290fd21f0e6937ce6f9874ca45f48bc39b51e5a3ca1ce28b7d16f0e7546868d0873aa1db45348764d39a0e234e2854c47d2151428623e90a09bcf12146f34f039e061cd292fcfe72135496639b92590e9a187c364901c9e37318480a52598e7e496439b8f1b24be1d3c23e87471bb649443a28cbf0942129473d80e301b63ff493082e91a060bf46ab84ff0a06151c39e819701f20d8c720c1431e29355e690873724a202f478d86431a2e1b3c36690151dbe355c630836321e21cf42a391df0a120f2472081ad1dad496692c8b29172a497c3a7873f1b6a1d1c3218d17147611f455a88f3202e41ac0d28b670226045408290f5128225cc4ab8737114649446ed80df01c6036c3a28a8b1386095c929922d05d212842528d0307420e9c1cf8d21032e068c8e5873d140236148bf85471e3213fc2848e5b0d921b3466284e51f0e472473a8b8522f6356c682915714c23a6c19688c91b1a33d438a8cff1a5e29cc90291d31636196c32e8e591eee4144637903ea4cf160c8165265865a33fa916c26f1d8e30b415e5253a4a61d1c23e922d24ca494439b526581c6036c930522d87521cda930d2611a0648b406f873507421cda916c74504ae1d3c17e873f08fa48b439e836301f2405473985030286065c78a52618e8a095c3a7847d0e8e498439e873724a2037c916d22d0a8e1b2427f52618e8a095c9308736a4c7435435d5261a4be1d3c39f87470c8611f41d5925101be32fc93086c91db2140c2c381431c0a314462a8dc31ab949868258e871ce6314476c85871c09497e0bc873ea4bb1d1405c80c3055a464a7f6c36f1e29370e364861f0e421b6c37a515d8f9a1aea734c73d03360d8478a52518e6a0f049284cbf997e11f43a387371cd21cd4781c3a11e0539a639b861f0e8a1d3c83a8cc108fa037c07180db0a0613fc2a3873d02861cf439f8197204a041478a836321b2340a8d5c5df0d81494e23e84a0991f0cac6814f038e6a0f0478150a3a1aa444e36087cd0d75496692c861b0e6d4966920874708fa496439a83c10b0a3c0c1d08736a4b31d1c39f86430e9e49643a28257222611f406f80e301b6428c1748d031a420bf4647873d0a8e494c2848e5b0d9a139480a8e0902f2341415890171f0e1aac39391aa991f0bf4690873f06c64054739833f066a)))) (q (q (ReplayFast.packedGroup 6 0x330c6d1516d8bb245b413e8746a3c70eb439b4c5b87523d9a939ca791f822a545544be58bb21b047fb8cf521a939ce1b09014a30b461439f526d8a9215e2802c7390c82401276aced50e7249b439f80bd1ce53afe1b28ec69ce73b54936831b02a239cc3a68ebf0e722f9483a82810e6e0adc7a28e8d0e8e1a8439086ba97cb188c39b4ebf8e7e1cec39c8ebf0e8e1d343908be524d21aec746907524e539ce18d8e7320393b5618d874d1daa1d1c62d91e30e6e3d1631190750c4e1d1413e8f44a3c70c6c739901c98b70c6c739901d0e6e3b543a3926d0e7e0c6c3a6920b0e8a39cc19081510646053c0a4814d18b6379405e91e30a9e466c39a81c308e63dfc31190750c3e4044824850b23d6352c13e80b901863adc10d873d20020dbc15f8c01205e445c0cc8d70a3c71d3490587450e8e1cec183873704fa478c23c8f6a98b71cfc3a6920b0e8a1d1c70c8c5b09f2153c39d830723c61cdc7b5c3a10941316e3a68f7f197a38649058745017a37943a38c5b1ed6352c92f8473077e142c39a91b700763a5428884a6a4bf1d3490587450e8e1cec18391e31ef61cda8f1cf490e693dae7b58da30a16478c23987350e76070c02c8ff900763a5262dc74d1efe32f470c920b0e8a02f46f2874718b63dac754850b23c63d2c23987350e76016492f4c5b997a386490587450e8e352c62d8473190a1cda62dcde50e8e1cec183904f204e316c0d691b918a639b40b951b98e8e1cdc8dc8f1d1d29497e3a3873b060e413c8138bfb179a06b462d873d24be45dc23c8c530e6a2f7c0e18e6f042a35c27bfc6150e6d3b5676a926d0e7e02f476a926d063639cc80e874d0e7e1cdc313862320ea1d1414087211efd49d6236847b1adb3974881c72121353b56936873f063605340a483211ce63b5427c854f0a8e1cec39e91031ada38647c4874d0e423a8474e86db032e3ba2861c73d1cd20d840848ec6a4bf1d3477487211d413e2617e83631d8d440e18d8e730e9a1c847479103094135b676a84f906361d347398d6d201e0ee41de873709421c841cf8e8f1d3a426c1fd8c398e161c246868fe69adb3b542a3854f09f235b27c0c7211f0135b6936831b029a05240a78323064239cc39b873d0e7e1d34390901d1ada3a8474e861f0db6452461c90169b731cdc3a686151ffa33446dc4ed586361d3476a87371cc239cc7c4863b1a6a0e7c1d38e610e9a407430a8def0812103c390925e9f130c6c3a68ed50e6e3984936873f029a05240a78323064239cc80883c90e42407474e8d6d1be63a8430f86db202e47ac84d873d1e8e452461ccc391dd135b63a68e8f0c2a187c7a581970e7937763a6872d24e3188c7474ed586361d347398721203a440c2508f472135440e1fe8736a4db0c6c3a6872524d940be39e9149205d44a66f790d6a00f0d7c1378ec69d6f1ce431386150e8a142c60b8d931ed5399e3218f4a9dd305c487584a4a08b35a43b19044a4db0c6c7398e8f24da3ba418d874d0292053c19181511ce61cdc855861520ea187c31187451cce3c7475b90071bca36f489487471d2a086c13e91b9057e352c5ea91031d05401e3a687370c4641d474e90070e6e188c83a844d0af215447418bd505721c2c74686bc9d6f399c18d874d0c4641d4774814d0646054475b815d02c23b5493885789ccf0c6c3a6862320ea3ba47338eb71bba1cf42a985791ada113439c828117ca3e2415b4e67863639cc733814d02923a840b751298e7211348808e610e7a45247415271889a401e39c8281200e2f5415e50a7a29a3b1a939c281056d3dfe15b8be51efd441e70c82812491399e18d8e730e9a1b6c74e4bd5985e307c5ea526da4da1d1418d8e730e9a482c733526d86361d34774926d220e3adc6f2837106de05340a4814f064239cc9398579214e154439e92711d423a3c74e817124161b5c38590eb0e6e1294894847308da11ec39a873b1ba234147a490c30d3646aa939c5550af1441e6f29106a4e30c6c73990751d1d49b639b831b1dd23eac2bc837106de39cc855874521d249b439a8e9d0e16426c7a4526d8e760c6c3a68e7306e242ac3a28ee908e649b47c8862320ea1d1c7a2c21b056d3ba62a5854909f21cdc774831b1ce61ce405e8de51d3a1cec2508f4520ae1d1c385909a9dd3152c39c82810a921cec77490e90e6949be879816ea4db39cc747505f9d1a176c2ec8f049d6f06c46f287251d6e417c0d4873ca3ef06bc8fb8d6ca4d706bc6dd87c520b1417e6f281b120bd490e39b8623248548562a58dbaa06740cc3a2500587924042631c6ab21aa1aea891cd851e32448a62dc74718b6318c802515784ae1d141d48736a12f0ee484b50f5a29a43d2909d2130e9d418639d869f20b946b638d87cd0e2930de72d874e9c33386461b8738a17b307485e50b78e6e3bb47fe51ef9bde40426accd4b1ab13fd639d83c91c8d3bae6388ea898ef329c3a94d599c32026c8084caf9b9e40a260bce19198b375c14090109e774534350923f0e8d35268338c611d0530ce78a8c3320cd35168c48d451a76363c6cb8da1127635244b48e3313763e6c83c8f41129a259471b89b713aa37f47cf8fc914da24d44a489611b4e26cc4e88e2b1c6a349c5358a831f6a351c6ca8fb31b3e3f6c4e68fd51f9e34a45348a7f15323f5c6e48cff1e7644ec7e390ad23aa) (q (ReplayFast.packedGroup 6 0x1b0a7e1cfc325713f267e492bca44b29fc53c8a8115322a4c93dca8f24f53e667cc8734980b3c4c3dc8e94a623115c9885235a46a3014912531587ea3402683cd0721714c4e68b92cf911a223c96783e71a014c462aa8578a3b34bdc6cf4efb91463bea859c88d111e0fac85952a9a5524af2688c47309fd3f5e7eb8d1123b22ab289dc747156e44ea90bd0d3242d37e67d68c2b153d3b864b08da6a52739743614fa19a4a48f454a8aab154a48d47d09225a5764b1c91250bb87da42ea88fc471223d3bb6776929298d731ac77051cd8e9a18548e64d298e7a280494c8fcf1a51470e0ba813123854aa67cf8fc89b2f42446cb91c5126a36744958d9502aa4aa2984d3091f9d353e22b8d4f1bf14bf67ee92fca61f49543a3530d9b9e340c1b48f149a9f1f0c82b51afa35e353a985cd97238944ee89d8fac9d4b30145578aab246a4b1c7e192bb25723a92968d2d11f654c267ea930792c2369c4e55217a46e485c680518d86c64632982c1011a054c0e0b5878b02d94bf66ca92fca603453470452ff9b9e419a8bed17d1f8d4bf67e38fb322fb45f469b52fba38a365c6cc88cb25f345fc7ee4fc19f824aea97bcd951f654bd63a3805504fe39c28b0c5d50d724582720ce410e794bce28c89da976f115c5db52f19f72349a977c88d1e3a223a976ced3057d4bae4ac80f512ad4b7e3a38305039e3ac2964d0fb1f5934a66cf8d291fb64b2469b8a7f1f8e4b7a5dbc72b176d4ba6196824f1d0d4b6e39d92db20b938be5cb8e2ea54f1d1412792a71d0d4b9e83a86231d0d2fd68328bf51d054b9669492c914fe451a971c28125214b8667f8ed304960afa96fca99228d4b7639a8d8b1a16003c0098750a28f349454a923d24f72abc93d527da4fa1cd293dcd11246d41663e290589a9f22c46a7927b228d4b6e3db9012a5b3347468152d79f424b1a96ace351a4f349c95f529992b244544ab4d4f9166353c458523b853a48ea8ead1d51a4a3c5c54a92989b4f369c96552d39c6a3f3c6becd271a524afc6be52d19fba36527aec46d1eb93aee4ac8ebb12ad4b3e44683f5111d4b3669492c89d2f3a5c3c18ffe9afb4b247d64f2d9386363c6cb91c51a76253496289351292259c6d692c113a63ea46fe8fbb1e821cf450190e3223a3e7c7ee8fc91b2a4af47d9907d1e59351693d88b0a1ff3e946d392cb13963f547dc8d27257e3eb49648d291b433f3c7e68a011a6e44748becd9f1fb5411682287349d0b3a1439d4f2d9e5a45f291ecf2d247947168e28da0a4bf497c8e290ff1a894756796925f23a93f2e87f91c51e5a3f2a714d0ff238a38a27d1d1c51f453cce8e28f329b2b47146ca4d239e5a348a7e8cf2d1fa13f6692f8fd89b0f43fc8e28d869a4b3cb46925081a4be420279bd1c51e6d38ee87f91c51c753d067968f409f8b471487f8fc49fb743fc7ed4fa99f5243fc6be4f9ba1fe3ea47cd52cba1fe26ca964cf2d14d14b1e92f8ad8a407480c4b44d3b9a7624ea962d20312d54b0e87f89b6a58343fc4dd52bf9e5a29aa95ecf2d14d94aee92f8adaa573497c56e52b79a7624e295ac5d90d814ace5b39122a5632a4c53c9299955e4a62957cde51f56405a70bc2551c2d4ab639d8545073e0e9c2399161a3ce417290bd21722c13a6635d8f852362128a8d9d1b31f0d49ee45990e324f5387618b82eb03920c0c0718e1c9af741c46bd4bd78e6a2f5c74c4e17838e385a955c70b1d39483e9078e64a55322347ee52a798423bf2939c5511b9e1cf2729c5491ca542b67018c411d8d3eb692f8a8314fe2a645568fc31a223eb48568adb1e2e49ca952c32702e14a8e23e80e30e6a0e842504be988fa2fa425252a18a1e415a94fcec320ad308e6118170a53b48c415f529b911a1dfc4474edb9db624b294cca8f246f497c91b4ef588a61ccc2bc51739d1a38648b94c05a12a3012884d11d22121cea6cdcd3b238a43fc796925f127225344b28e37136e273c7158d8f1b2e368449a894912c2369c4d989cb1faa3ee46938a6b0e7a280c8718fcf1fba34a46ca8a691f6629fc6cf8a931fb62abc69b8d111f8e34945479237955648da8c4c73d010a3a0a8b5d16b0e893ea69018fa923121cf46cd91ff12e546269018fa91b3644744b852039a7625049014f2d9e5a1d148c48ef50e8d3ea64b48fa8a52f120c94ac6c709fd4a4e78e816aa523381c3a74d3b9a76471647a8de511e5430601d8c2921823fe28bed25f21fe270c4b08dab136e273c7158e351a4e29ac8568a691a523f3c6cf8fd51b5245f277acef5238a1cd27fdcffb17ae33fa947c4df0a8e1412946c72102f21d32945d09f25054a264b2896712b2252425e916712694a1e3a281c305d23c4477e8e05042a00e43a852858e6e05e43a6862720394a0e14080a6a50341c480a527f8e7a137c7a585471c352f7e5ef8e2ea4fb342c00b8d8aa4f7108c39e527992e244744b0518b95062a5c54c8a89231629f293bcebd22523402912cbbf1e7a2cb49124f399e7238bc6988bdf9e6a2e5a736c5130a1a46b27c1cf830e9d46fe18391bea4831cdc310924098a711cc6ed51b98a92375c8834c8587ca3af2911c5812445497e56b8e8d15a93dae2528c990a11445e363902c9da3152c768502fa29a47226abc3c11aae1cea600c739016a020c8054c5998b23ac2733c7392022399c7304eb7a022) (ReplayFast.packedGroup 6 0x3b1c83890ed266538167478e9d07fa4c6a5f4d0230e8e1d34397909b2506150439e854b0a921cdc874873500a61d3c1408f2d20e242ac7478e9d1d4241d45f490ed181e379405e870b20ad2fa63a2874f05023e240298f8b204e3b1c7b784a51c2a31145f4818702fa060c07680f70a36402c74b8169016e02ec0118e049e5b1d3c2a0873d05023e242a588cb0e9a1cdc874873500a625043a3872f21362e0c55a8b2911462e548418e091f560d848a690f5060643b495992b915163b6c6078f470d6202f425084a51472415c1cf85170ab21c2c38790fb13b63a748218b1d09f60fec4478f2ca5071cdc8748735250634443a6872f0e6e36f4029874f05024a0c8388e45266643b481352838e9a1cbc39b8dbd00a61d3c14090831c12315c7d590f5060643b46d685790e8a0adc60a8555214a41d4128909f2012410c67f92831b6a3a6c5f490c49a2341c40a68d10a0471d1c3a782810e6e05e4811834d068e43a439787351baa1cec2a486a11b7e475c95e4dd58e5e1d3c140908300a638247d590f521da36ec82b92150e8a0afc77e8541214a306c39e909f1d2e385c766502382ee1e3c5c2902320e2358439d874f11460c646ea8317068605dc4e18fa902f228e44a08ab50e8e0a045948b9512e64d3c2a0854b0e7a280c46590e31f1244749858d97240636744a489d312ca25847d88e371b4e3d044e789cb1f7a3efc7cf8e351f92349c5418fb525c645341b7872921ea1d145458a971fae4d5482b8dad0aaa44944ed8d031faa437c7e78a7d259a2a4c53c8aaf151e4624899923725661c4c36151898e7a05048c453558e521d3c1408de523ae457435f535382823a0a971c1791472280c0bb89c30e7a447490189d31282228c6ea930b1b3a259471b89cf1f7a3e7c7e48fa91f623d048718d97129225846d389cb1f7e38d46938a831f6a1d3c1408f891db62ca439b8b951d8e3e2c9718fab06ca376c95991cb0e8a2a2c3948fdd152e415c6d692f723b23f5c2aa8d9f1f9e276c7ed92cd1b3634dc53f91331f8e2a4c0428d25155e43dc5558fc31a0636c49a8d0df1fa14d3e83884ff08f611b47c5914d269e1ca46dd534f8e9e0a046f292c2a0471d3c140873720464d1c7d590829ac315246b05305a2a24c126a6d14b09453de639b8d411ef2353277bcef70e69474639b862123a147667ea8fd313b63f6c78391d8a69b452c0b6534b838e3c229a4cfa920f23d048488d97261634ec4a48fb312ce274c71b8dfd139e3e7c7158fc91c6a349c5418fb51df625846d389cb1faa3f3c9668a7f1532451c7e38d371fb6367c97b8fa312560554446520fa68e3794029873720ea455c1269009089a483a8c1c4e523054d1e83a915720114d1668a8e5ca687347c6e7534181b6038c681533f8a1a1292657ccaf0e752eee2368f6aa6774cec39b50b9963642e458e4e059cc6381410c8bbaa18f3a3486350b1a1621d328ead0d323a94cf66a5811d1afd483e90782710112402a907c053213e483a99dcffd0f623a5299cc4530ce14cde2728508a3531d1402e80530e8e46a439a533582861cf2999cddd056e41d4747533189be1412997d0eb02e14cb62aa9056a657412c6248f86a38b1d341268e87183a0af28d4c5d923514b0e15b8e8d2195456e39e832b065a373c8ad52c187f23b6279ccb2b1e714afe39790ed1d8d4af639786baa31f45ec8c78fcb1b6234ba707c54d1c1d4aee5e880a69b6b0e8439a80532182029a959d2b31b69448e8918db49b0b36146da52b98bba1aea719cf711e7d445623e80df1b061cd296cd2d9222941ce93e8d029b0f3f2c6c38a91155636c25f5c965258936be49a8d3aa5632a0471a8fcf152e349c9668fd714fa4ac26d8d0951b61499609a92649edb093c7b650938e7e05d48c24d4f9a9e1cfa6d2cd0f1eed416e82d873aa47b30c4800505b9afe1efc82d4d259a4a48f26ead0911b1e22cc458808d239549c6938874ca53f065c94f4ddf9bbe37526d8cdb11b4a2cb47d792d7212636ba840c747156a43ec8404d498e7a0cb41958ecd1a922fac8335099a13241ca6d6cec30356415a7d3c0eb02e142067e08aa5177e4b5c922d24521013f667ec8fa6a10342047d34da59fb23692963d0811b4936be6d792c6a58b4b146d65203a40638ca7d9d2c51c6534ee69d894e9b3b34ec4a652b7a56e25326cacd951b393cce7998fb29b6736cc95c4db19b624aea696cd2d257934ae69592be9b5b36b49604e339c664b026d5cdab258538de71b92c29b3336648e251618bc64582648cc9919214306860873497cb2f943a253298af2405a8e1c19723854c36986873ca54f4a9c3a65129996244a2916d22d0e9d494e3989252a5974b2c39b53118e564c42974d2e90e99394e729873ea1af187486b5007a00e1d3a90ad2150e7d3e267c4874ea30f461c39f52698e5a49a2885cde52215443e6f2910e9c8b11f472253279c32191a5ebce8d044930166028736a5c74b8c3a74e979d2e1ce28d9d1b30e992f465e88bd69ad741c46b54f319c323cc2835d07120d54c9634e86baa2cb1d14545916525613b864e589491dc14c8e30893218c36340298fcb1b24622c7298ec74704fe1d1c02e821b1d614c6e3859056a597188c8045313a626472a8c5ca9723162a2a6d4cda925953cd67d08d311e6938fe3118e3ea6331b5c8215317a1ba))) (q (q (ReplayFast.packedGroup 6 0x42d44e592cf1b4e3f74857c96125ee252a796d2c320e63cb2773d075049609447738d4119fe42bc74b524d8e9a1cbc7a3909aa0e71ca43a79073063641c492692c30a8233bc1408bcd0a06438c76381091c823b0c0d79056a1c733bc96185410a9225cc2a588cb249a41cc5e687370e8e1cf43a7831921c60dbc838831b0a06050c18b82811f12352405e905f1b5b426c25286bb0d56348e64c90d49a931d3c82b932d1d8615042a4909b1dd21a9c9398d491ec6413a871ca030e7a44749018f9b0e9e0c6c4e189d31f62438c848930b11461cdc18c836523963f746ca8d3b12ca38dc4e78fbd1f3e348c1b090710a06050c18b82811f122ca45ca81b5068e36b44a08ddb14724cb45c289490e8a2a2c7e489db2566258483e8edb1c56369c97b8e351396367c6938fd51fb62a0c7e78d37152e4b347e38fd71b3629fc692913315262aac0428aaf1b66419c6d893511b9d2f363a79073249a4b0c2a0873d0502152c2a48cef0e8e2fec7638f4723d92fee23c873500a611b423e874f062e0c6439b934705023a8c1b2836f201a3d947a38bfb1b9e03ec0c3818302fa347c74b900b2072435484f81b7016e2f3481d832920ae4cb42cf85a70aae15647bb8e9521e205a40748c550ea20a4c81850738e6e49343a792c30a821cf41408f89223a438c501854912e6152c6778747210638241b08365229a0c0c39490f50e8a1b0c7a390731baa0d2c8fe82e906764cb4681813f253d41ce3a782810e6e4d1c8418e09229a1ca487a87450d863d1c1818113022e232c59488a3172a2e1495990731a7243b473c84a1057e1cd460e909f21823a5a839c1b5128228e482b932d0e1e276c58e81771e4a270c17493491cf241ca926c74f25861d1c14087370ad64932961ccef25861cdc3a6872f1b7a1d3c1408d111f563a9c2bc874521d242948118e751c163b54282933309fe325486350238e6a014c08990ed056e3054128909f257633fa961c74f2586396c81152c38e9e33bc3a382810e6e11ec23692c3219649ac9a390232516429c39492830e9d4a2e3a7831b20e2141418b831908f21cd41b78f650e52307e029874f050236f48f08579057a48b49398e91183e2f549455273865649ca811c74f0e8e0a04704914d0e524a0a865c74f0e8e0a0439b8fab21963b1a961ccef0e6e1ca40da846d08f61d3c1408dbd1b763eac84190a706864b0a6b0d0711daa3582677c7470e9e0a04677874d0e5e408c39d854908e636f47fa8e471a963e4460784ff21da382a811c74f0e6e33bc3a6872f0e8e408c69e85410e7a483c1408f8922ba41c476a85031d423a3c74e814320ea426c95f8bed1a2242b405e92a1253d2fb63a7836f263602f40cb81c0a2bb1cdc67790231e5a34f2907cf8b1e8e47b269ec74f0e9a1cbc1408dbd0e9a1cbc3a78d111f5634f46dd4cefa0461d1c3a782810e6e33bc2a485410e761cf47c4920f22ba47f4397834106920cec8418e09257e426c996830321ea415c3a28ec31e8e1a9c1748ee91ec6340c5f69200a2bb483c3a3902319de152439d85410e7a1d3c39b915d195e41c461f831b066a140c3948be98e7a050c3a782811f12493494f84e117d23b1c6e880bd267e415a5f4c74f05024cb486d80bd17d149366f28fab20be429c35d4caf8a92150439e915d0e9e0a0439d8f890e6e382469c914d0606312468187290d861a9c7b18caf1cf249328aec73b0e9e11f423c8f8b0e6a45341818053195e0ba43a285d922ba4ad2907c747204633bc3a782810a921cec2a0873d1f121cdc9078f390e5e3754838831b062e0ce41a2850302864afc94f84e118d23b1c7028dd098d31cbc3a78281265a436c05e905f0d754a7e94f8ee8a57f37947d592bf056d3756397874f05021cdc8418e0921363eac8a690ed268e4ae415b86b10d5e02f482b8dd50ab21cd463483a11bce1d4c79f838b1cb93ce6394874f0e6e0a04677854b0a921cec2a0873d1e720c648b18e87063641c4281814322b5381605e855520ad37468a6828120be457435f515b8e9e0c5c18c873b22b63eac1b78dd0a2c741d49a3824d04ae46a46f291629e731d3c39b90831e72412a6e8c73d06564a7c6a48dd0a41f1d1c8118cef0a921cec2a0873d0e9e11f423c8f8b0e6a0c0c029920f195e3e2c8a6832b1d0e3d1c7cb4cef8e9e0a046778e5b1c124534394928299df1d3c7c5914d0e524a0a69cc74f0e6e420c7c38f399f564d1a865c7290e9e45341408dbd20be432a996cfab26593cf65b38b290e8a2a2c86f8a9314f22aa45478fc1154a4b5c7d78b2d1fb24acc6978e271b1a3cf479c51e19f5615542bc5283850236f45f4d05f0d75408e3a3873720462fa439d8473094a15243508e4720ba4a0c3a692bd1f2e16f467e86c723c14a0e3a7828102f20cfc7018fab0e5236ea5f4d0230e8e2fa43a6872f0e9e1cdc941909b05023cb48388d39029a3a7483a8cef1e8e128425285031932435495e91d7017a38125f4c74f20461d1c1408737067e420c7048c57229a0c0c5f485490a821cf439486c321ea3d1c35387451cf23d8c1748735268232ba5f4d0230e9e0a0419f90830e6e3eac0bc87291b75408e3a3874f0502408c3a6872f17d21cec2a484730d42391c6de8ff5257a352c7468c0e9ec7352c7b18ef70e6a16241d08e3309514c6e3a782811d8e3eac98d4d11a106) (ReplayFast.packedGroup 6 0x478460b8e09229a1ca473b86c30d76155c2ac8cab1cae3ddc775ceeb09a1478639b84a11d16490c39c839f074e113439d91f30e8e39848f08fe11c3240441dc87290af2426c6448fe6a3c3490c39c8737089a3a2c39d91f30e8e39843a784a1073e478470c90110e52453439b92430e7211342bc91d123d947863a7873b05fa453425092430e721cdc2268e8b02f647cc3a38e6107521d141d087351c3a0e7c1d38e030e5215e435d91e11dde3b0c2ab85d31cb249cc39e81311dd13bbe39b839f074e490c39c844d0af21aec7618c890aae174c72c8f770e7a106477751d18d76329c64485d3212d30ae3618cab0d75306e60d8c2b19d54c4639b92430e721134808524582f6412a8fdce95201232f466591faa12b3f0484a8db125ae2ca47d7914524894cc67e78da114064be497b4e8b86361d3a785cf0b0e75429674686bc9a9f0ea47c24f5b996a32e48f5515f877e3aa28a8d15122bd46f625a91bca3172a0c8c54e919b9e01648274bb784de38c282bc74f05fa0d8c7284f6d85d23db2868c47b21a141de3a686231d1d328639c80bd194144f6921873e9b8742fc6f082bc9b9b068c6b34c8d999a334e6808cd323d533366638ccd1ff949b67a58cd9198e3ff2729c4e7206d3ad68758eb49ceb453435d51a59d3646b2926c6c90de94cf61d0803b0e69490e921933d0e9e49346b0873aa67b1d3c1408e02a49b493499e873124861d3c1408e7d1d8d490e39b924d267a490c1d384570c463ff463287310e9e0a048d28e751d1e382c8a68e7d0e76394c93684730aae32342eb86baa34b3a8c39b86230e62115c2aa91a51b9a1b6c6e1913c9ceb1cdc3a7933d249a115c14086231cea382c83b8fe11bd20d1c19c9057176e1cf41b2819721e649bc7488f5aa0af1cdc92684570e9e188c39890571a9e3b0c852873d21e649bc7458f5b83063d942814e75a67a1cdc92684570e9e490c1d386231ffa3194398914d1cfa1cec729926d08e6155c64685d70d754c3e183930ea67b493499e872b0e9e0a047018ec71ac239f439d533d8e6e4cf473a90710e9e3b547ad93310e7a0d841b8836f0e9a0c5c92693110aaa115c8e88ea30e563d442bc854b25ce426430d8f5b0e7649543a3805d18023e2c28184e31bc239b42524f8b8e76017423e84791f1640348bb8735025e04b494352e7a49a1cdc22b91d126221cec39587451a821cd492a8f489eb711b47ad53118a924c4273ad33d0aaa4934395873708ae1d3c936873b1cfa39d299ec74f0e6e4cf46b0873b06de1d3418c83171ea205e4926845723a21d143958bb70e7a0d8c1b2819725ce0cd41748d031b9e04fc7b2929ea5cf1cf43a692e91d9a33fc87b81411a060cac973926ea67b1d34926873708ae47443a28f5102f246cc195872b0e9e2edc39e836306ca41dc8a6933d1e4a0bac3618e7d2232340c7a386ab0d4e1cec68a84a11a0a1524936839f20c23a142ac8c6f1fcd4cf68a6873d032e0cac0bc924d0e6e115c8e887450e9e42646e3825520123504042814121e61cd4833817300762fc468183031886072439d8d430a9211cc99e4bb78a822eda8e3c13d238d46961b091a523c13d463a78f511ac21cec9268f610e6639f43a782811d8d3d467b0874f0502380a7b0c737249a115c7b08e530e75313e6278efc9ec349343a78f610e6639f27b0d0770e9e3b54926873708ae47443a2873306e241c47b0850309420e8439a8f511b5a3d227b0c46d08f249547b0531b81ee3bca650d00b08463af27d5d2610a152f168388ed509fd416682c8dba9cff44b479e5331a0e23b542a09330a4731d3c18b8e08a1573b542824cefa2664592968c8a30e6e3f547e989db1fb63c349688d9e9f1f086c77c524da49a3e3c3a6872f19de1d3c140873721561cec2a48d611e7636f470192391e46417473f92bd178a303c7d586c318de402473b8ca1195615647bb50aba49a3e3c3a6872f19de1d3c1408737060e382c74e90ab1d1e1d145e280bd2636426c97a8d830e694936677874f08e61cec18384790e6a3e3c3a6872f05021cdc70590ab0e8a49347a44f8f8e521d3c67782810e6e3e3c72d85490a82152c39d873d23e60c648b184a10e9e47cc83892130a060c1c1d083a923ee1cd43a28be903864c728fbc3a107521cd43a2803b1aa92fa63a78317067e0cd45f44e5b9f1e1d3c14087371b7a396c7018e091f5643b49a382b69f1f1d3c67782810e6e11f423984790e763e3c39a91f324260174183907106320c5c8278ec718c23eac9a391f70a82152c39e836517f645dc0c3818302fa4bd48058e970e8a06dc84f83a926764cb419480811d5a05a28fbcdbb23ee14140da8c1e99f333e46b94cef8e8e33bc39d85490e9e0a046b08e09229a3c8c1e48473267a1ca46de8c0f1d1a1aea5dace63176a36da677c74f19de1d1c140873720e61d3439792c321363d8c3a6872f1a22420c0db90712556415a7b1d0730e9a1cbc3a792c305021cdc6f28d10a58741cc3a6872f2586150439e854b0e9e1d1c14087371f560d947538745249a426c3538f631dce3cb48388ed506de3a74281931b017a475c6d65237a4063e6c83c8f4113a637f47cf8fc920fa42449858daf12ca38dc4e78e2b1c6a349c5418a971fae24d455a874711461cdc53e8a93155e3f0c91b92c7151e2cb453c8bbf259a3f047e78aa91faa)) (q (ReplayFast.packedGroup 6 0x4cd25ecc1b5036e06bc5ec8cbf0e76305c92187391dba1d3c2a58ed51bf6478499493391d1e3ff482186c919a2326c8808f830e8d4ce639b8f450c3e481c3a35329836a06dc0d78cbf0e762f6460b92430e72152c3a78ed50e6e3b749948dfb094a39e439a91e1222a47cc3a3909b2672344483a8e2d0aaa1cf476a870b026237d47f78ceb1846123472e4d118e16410a99cd2430e72152c39b8edd1cc2188c93885db0c823ff43648cd9267137ee65f8bd9035e06d40db92430e72152c60b91e10e99305e92187391dba1cdc3a7873b0a96376c99484ff0e8a2f142848c170e9a46cc2ab85510e7a050c8c68dfb1a2233a473c86bb0d861cd47468cab1e8638649964dfb9a2a32646fd87351c3a323a688c4a50e763b7492187390a964ca42a8873d0286463439b8ddb0e8a14347d38e5d0e6e1cec73c92ab23da1cd43a38e1d1d234d047484c17a4861ce42a5874f178a13fc3638f6b255647cc3a352ab9cba426a8e3cceb19fe471c6814c6b8e6e1d4c7bb8c6b094d32fe2a48bd9197e30dc65f907125561a843a3874f036e1d343978e8f1e8a1cda65fcf3b25572f642a4874f255641c476a84fea5574aac9218738a5571cdc0da81b717b215243a784a125561294633872f035e32fc9948ca3182e1cbc2a48e09023615649738e571afd4aae5ec84a125561d141d48736a55706dc5ec85490e9e12843a684a518ce4aac27f90711a223fd48dc87369feb1524704811b1afe3fd46c487471f1e1ccc77a8c2b0ab2395a955d1d10e993936726874e97b32f64239873a9a23490c39c4fffa2da1d1263bccab18ed33b667b8ceca40f490c39b8edd0c2a44028ccd199201135a6394857897b32f64394874f08f23d1c6b492070e8a426c76187349ad33d1c39486bc97b31d3c3948f4723d946ee83a91ba97b7352c0a98bdb17b235a41df8ffea2c741c48b14f638e5a39f28dfd1bf0e9d3eae7d5850899cf24ac073892c99c33384673916699c733746719166a58729fc88c5073a08a2fe40a94e6f9d5a3a3423984790e761cd4737921b0e894c36071930ca2c3458439d4c9199221cf2861d0c30e9d35166598d449af31cf40a18d789afb4be46be530d81be4c32788cf110e894c5e39093169923121c6484df7820a37da63fccb518fd407e80f8738a1a343442505245a48a1d3272fce5f0e9d3e067c0874ca6334c643a652899b3a4a22894ccb5225147ee21391fa9b6f41c48e44e739ce61d3a97dcd8f25f5351665b8d449ae741d460f87471e8a1cda60fc28123ad33b66788cec9d5b0a0482f532da0be39ba74bcf071b5d4326864873c9d8306942a890249e133c2415f4c439a961d1c10d8d93077e310c39a81c301ba31646818e151d82355296cc0ff25b12fee27f8c950a0935166a28c6f0e713b4e6c7930b1b323b4c465531d9a8633fa6fbcdcf021237da5f4c2e905d6373a857ce2b1f7e276c4e58f07215e369a986c73d08fa036c28181432619458e76a8502a03f407c03c909f1d9a09d48054efd8e9a1b6c74e4ee19b2a3b848ec4ed398de3f7294dc9db2536351a6c1d119151644749018f9b13a63ec47a0907d0e8a360c93d92f71de63f74459809311613c267848ed29e230c447888c471df939be3a383071cdd4b7e96f87469843308470950d9a1b21d327d3c32b1f4d3c0e39a847f0b123c0a75bccd11d6d396e2a39182a5b303d496c4d83a232451c93d8fc71a6e3f6c6cf895912ae03f40778ef2a5eb195c32a87529c773f1c71d917f14054b2658e92c8a3df1ce41e491ee9dbb1cdc9218edca0b341644594dad9b5a355e1df8d569b5b352c1df90269ec33b544e14c6f916644ac4584d87a4f634ba96fc05925bd4be66c7930b126a25244b08fa5223a4bdc97c873ca60f38d47dc8a011faa4474983527b950229e454b927a9afb4adc6c7930b126a25244b392c513a637f46d589cf1c563edc7e48da713963f547dc93311af93e6695b8d8f261624d44a48967258a274c6fe89611b56273c7158fb71f92369c4e58fd51f72349c8c58a7f22322abc7e18fa91f763d0483e8fd71f32361c4588e3b1f9641866928aab2129446654a8a931e2e29e294fc739209218fc7365287972a4aca729ce191d46380a7aacfad256534ce699873c98ff1cf463f8f551e96394a806c7050dfe386a928c13318464942736c7391a0218e48f54f8b990240fa8bec73d140644748be52e59f8e3f349725253a4a61d1a90ac74d0e6e490c39c844d0e4a05d490a4ec38e8e086c7614c018c46187c59492ef1ea1361e6c7930b1b3a259471b89cf1c5638d46938935129225846d389cb1faa3f3c9668a7f1526480c4e98dfd1f3e3f247d490791e822a0c7da918b1fae3e6420988b31b0d42665578fc2a5cf4af465586c2a3a70ea48e9515198a23bf28ded1bd22a13d4698f91649cbf09f472f518da31a1cf2761c74704fa39ba97ecb671a5e0c0c89651659b1e4c2c6ce89651c6e273c7158e351a4e24d44a489611b4e272c7ea8fcf259a29fc90189d31bfa3e7c7e48fa91f623d045418fb523163f5c8b291471b924bf2777ccb3216a4c7c7d651d1a3c2490c2a587389dd7395c77587529cef1d3c1b08c171c0547868f08e7708e61cea73bc7291d1647cc3a391e11e8e426a82cd149116147868f0873724861ce42269058a3c31cdc250839f24861ce42268e8b0e9e) (ReplayFast.packedGroup 6 0x3d1c6b986bca45336643a680bd0e421294914914d1c12382c85887371e8a458c6918746a45341d435d8e8d24520ada837c74d0d8e41ba6ccc0bd1b314c8605e8d98a13f427c9874c058e6e30148048c7d26414ca655b85c3156936661408d989ddf444c3618e8d0e4e0ada6cccd9902f21cdc777873d2652453490d874517ce3a8c1b791131d5a39bc7828747237e1cec39385d7182e12848e7933d255a1cd43278d531e9a47f47c3532982f2305c77781a114021cf439b8d9924864ca46c2901917fa069451d88a3172a43347048ec71fc241c418b8f6124c63704751904d1f5211cc236847b1e8e3d94737874515121cec4b9921b22f645e40838c611b9641b409792030d7a128c4a089d30e421c9c95b8fb1170a2ca491682b7057a25947a08d8d2566472c6bb8bff1c6e4bec1b692dd139e24d469f90871f7a25245eb8f9f12c23f246d3907d13963efc71a8d2720aa276c7ea91af0c3a3fdc5f2913919ea3a7c81c8bc919f146be9218a3b14023f3c96692c315061cf445191af263e3ccc6728d28a0ab1cf439b84df251e146482a900b1e2610846504eef82f2065c60b521ba436444a6ccc179182e065c39b907502f2490c60b901917fa1cf40d08d990e7604bc777914d1c123b1c7f0833d068a498c6e0904d08fa11b47a38f651cde1cd43a291a907521af4251872717ca47143a391391d623a7c10b8d709ddf05e439e8d990e763bbc3938fe51fd21d1468a846d24c638247b18f0f065646ca777cf0522253fa69878fe91c1239bc9314d998e6e314c12b874497cf1cdc7018e55209943361438de8a13f34547874e3f9c7e1d32826c179182e413439381970e7a498c7a38e6f0d7935c66b88c31213d41360bc8c17209a065c39e4ecd80a63b32826d071209a358c4b9873b1df208641108179182e43345f38f8f156a1d1c5948319062e068c5ca89c31f524a3c8bf85471b82498c4ed909123461cd423e847b1e8e065c0cf917b00a645e48818a0125ba490c9018b8520f23bec51d89d325663d046cc89411bfa367449a8f9f12ca25247e48e3712c2273c6d38e2b139638d47ea8d271f9e2a0c8c592cd1f6a3f5c7778a7f19de37e403992ba9bf344cc6fc8cfe99df3464605927719dd413677c8219044205e460b90cd17ce3e3c3a382571e0a0c6418b904d1b821cd4931847d08e63d1c39d910300a6490c8058bd1203230bc0968cff25d243640f481e72226411c8a690a717823d5c7b25263a4c62f126e0d07108f23704931c7c122c541360bc8c17032e1cf2766cecd213e029a7c7c27d1f1d45ae07c8ed6a24f449c2534bdd8e421b0a893c5111d294d0e39d914d21aa4d0c76b4f2d8e8e0c1c7614c518ba636927bdc72724a946668cc8e949deb137c2824f05817a3a3490d8f04a4f338dc93c8daaa04340843a6531587ce4c52728c3a10941457e8af87389c1f383c39f4ff58e7e066c8124d879c6e36ac4b991ff12c133965b38ce5243a392c6c34ee7a34634026f1d1e11bc63a52988d0151c3240ac813817d1a96443c9888f1e991f323c39f81971dcd2ede5db874e9dcf1cdc7738ff51ca21d3c18d8c8f0e7e05ec83a9025025a04bc80b90571dea13e46ed8f7b094a12843a287350912124c248933d1c3a31446818df7026e418c0a98f2d003201dc39c854f0a8e413c8939067229a0dcc5ee9113261e2f047468293057d31463a2907505d2412c1ad86e918a245ac82687471d1a498a728cc8f0e9e1cfc39b8ff502f6405c6f2831b1dea13e46ed8d410e8a1cd472883651ef23db46758153027233fc13c8e169ef31d3c647873f0e6e3b9c7fa817b202e379477a8d410e6a13e46ed87451c3a442c812812d025e415c18d8d031bee04dc0a98f791e5a1ce4127854f0a8e419c2528bdd0926418c00c801b1782413c0e9914d1c263a348894e51991e1d3c39f87371fea05ec77a901709f2376c3a2910b1bca3504812831b1ca2042408b8ff91e1e04dc8938f790a8e1ce27fcc74f063639540bd8f6d1ff2304c0a94ff98e6a04e40a38ff9038e09bc67f4ff59dce13ec7c04c1398260652773c7370e9e3b9c76a874d191e1cfc0ba874f02623bd46fa84f909f639e439a807723e61ce43a38547231a1c847fa8ea1213634740b886a723693b9e77387369e5b1d3c18d80771bee33ac79687389dcf323c39f817502621d3c18d8ef509f2376c3a28ee71bea415c8128e79094a1cd470e80771bee340c875873924a23cb62a38c329dcf3e9c2524ef59cf61cda7facea11dfa3ba2647c54b24861ce2996c73d09be156c70d4c238b06308a674c7390a9e47ba611c6cd1db13fbe7c18746a61f1c9c9874e2d82f246ca972d20321224c2c7ee8d951a76259471b89d51f46252c4b08da713a23ef47cf8fc91f363ec47a08d9f1fb627347df8e351a4e2a0c7da918b1dc24b94880cfa31b3e3f6c69b8e291b7b3c1c4ed4e3b9a8e4bdc6cf8fdb1a6e38ea642d009190a3a5260fc1a70172305e60b81c0a57b155c2ac83070e8e45343a692bd1f2e4b9c38590431d3a4c5c60f8de51b7a1ce439b8f7f1eee39847a1840f1bdd307e83a8557183e45cc39c8737089a3d0a855d07121554ce66688ffca653068c80b51e19bca40226fdc3a91e55305e5ec9016998b38646624bdb80ea2f6a65fc7391cb2398481f8449212d2f663948bd8a37741c48dd533589d2))))) (q (q (q (ReplayFast.packedGroup 6 0x490c7e24d639ac644f27bacf7522793d4e7a9913c9b27364c89e4f4b9e9644f275cceb9227939866918e609cb3396489e4e579cae44f2710cd231c4143261dd913c982b0edc89e4f97877a44f2688c3b922793b46321913ca093348c8244dad881a44f26f7cdef227940fe691903ea22b1ed489e5193879244f2876c63f227947be31c913ca40f190489e4ccb9ac644f273ac3c122794b9e1df913ca3b7112c89e4d35889244f29a1c7b3227948be2a3913ca547113c89e4f6f889a44f2988c54f227946e6209913ca057105489e4fed881644f2939c425227935a620f913c9d17105c89e521b885644f27a1c41b22794ae6208913c9d53348c75450119a464042807cd23201d2fee74682be990b1cdc1d48c849ed744f439b83a923f5482e83a920b1f0d3fbe89e8e190c823fba8cdd13d1a46153c8cd5211a42244f2653d13d1a960f248144ff3991e1cf2775d2bd204939ae89e873b0d420f2482d5215a42a1cfa6d4cda71b5225cc8ff8d9e986330c47354eb79a463adc7fe4c5b98b61d126b0c74f227a11342a58dbb257a1cec23985790aae35842ac84a1073e0e9c79d913d1a4630ac775510784f20c8c7044bd9a0ea41c474d86df1f0d4af676e92bca557348c80890a109fd4af679192bd0e5215e295ec569257a1d1c9558f23178a47ca95ed2ab257a3c8c89e856717b2441c6a583c10e6a0f247f98d23227a12942508c672136329c7308f6b191246c46159096a20f1cdc8838bc51c114aae95e8bd908fa11e4239846d08f61cd4813805925561d1a95ec737227a3c8c394844d0af24af4691913d0e5243d43a28bfb060e1d1c84d914d25721aec6158f2305d23c3c39b844d0af239840d28ca719123d0c8fd839f1eee396420c90f697f72fec76e8bd91e46486c3a681791d16412c18b8bc52156358423e93351ad21ca42bc855124e63fb48154d69834a35a290dd21b23a21cbc90d8f23252a3a2c8dc83070e8e426c9a2c32b268a3c3a8dcd21b1d160ce40bc8edd17b23c8c2bc81a50aa2305c39e87371c1246e488793111ede4a8c939521ba436348c76e9215245e1cd406f87370e4a2fec7918ea70e8a3cb49a18e61034a322460b80b90186426c69a83a7073e476c80892e71e621c2c74e52e7a27a3c8c9a1909b194e4534973911b239a37ba8edd13d17b20ee48ed8c771ce934d6691913d1e461d147968e610e6e2f6474a90091a6a47ec6658c790c3e481c20f901123de1cf487b8d4b23b640a407b80ed1e1e43b48c9522f9a4644f439b8bd91e460e849178e950c2a187c6d191151b59486e691913d1e463b7490d8737268641c48f987470e4a426c6538e611da2453473a92e725723d0c8fd839f223637bc30a8d109da3348c83891f30e8e1b1c5ec8f231e6249248508f6b2555486e3928edd1d3a486c7688744a437482439b4ed1a27a3c8c9a18ed10e6a3cb4385909a97f72fec90d872f0e992fee83a8bfb0e8e3b7490d90431e4615e4385909a97f7486c3a691bb23e53a2e0bc921b06b63a2c7439071062e2fea9a1c72f0af12fee89e8d231da21cd45ec8f231dba358c2828ea7252a2fec3a28f2d1cc21cbc2bc851f0e7a4d0c72e8f96a43741d48ab8edd20113c8e2a5913ca4a71d3c1b090149d173a2c1ad52439a46232289ecd230e714ac695b8fb312ca38dc4ea89d11f7a3e7c7e48f9b1f623d0483d89cb1f7e4b449584d238e9e0a0469153218e12410a5f3c46d17cd35ce6b984a49a471d3c691874d264244f2691cd23229a1c849218e8d0d75490e92192530e7611cc3908f23227a02f490d8d4b1a46453415b8c1520ea43243a28ef904a23c840cb905b0e793c86873873b08e61d3c790854f0a8a38048728f9517a5432676787369e47348c90d8d4b1e46494c39d8473229a432439f8f63182e05e470087370c4645342528c971d993d8e90d8d4b1a463c8c929873b08e6453482d873d032e1cfa864cd232436352c79180bd0e7d494e39f921b1a46045c05e873f20321e3478f4f23a29a1d3c791830724a53c8e39d85491e45486e89e80bd24352f2e9018f9b21224c2c6ce89651c6e27547d88f411fba36544a489611b4e27447de8f9f1f9241f49728ee1215e4b747e78e3517964b346938ef32449486e691914d0e9e486c86484730e763d8c6078e8d2225432690d8d23229a43246078e8d22254326864878d243639949148e0320161d3c6cc8d2318ae45347b1872d0e761aec3618d511d1a1d1c180913f0a8a1cf40c284a519e21a9c6ef90eb0e6e188c8e790430e6a3a6c80f80791e5205a460c82c09bbf377c3638f80a43743243a78d23229a486c7b1872d0e761b0c2a7913f8e7611cc0ba92952281486e691914d24363a34889521ba1921d3c6cc8d232452380c8a682b70576305483a8c2d24361cf40ba8e5b1d994a5623d92949d9b2f7439090e71cb9486e83a874f1b32348c8a68bdd0e423d1c8738e5d02ea3dac25087372436153c1d087450e761cd41288ecca1931d3c6cc92291c063a8c691914d182e06940d1819722262f74390873d1d1a1aac35390c9056e303c83a854721ce407482191350d9244fa864c74f1ec61cec86490b121cd48a6921873f0e9e366483892292039348e9218d229d5b065c60b4be799321292691c74f1c161cfc6cc9229203942c631187369ae732648b152299b321d3405e87212452) (q (ReplayFast.packedGroup 6 0x1d1439a80df222a4cac7878f8726964274099815300ea33ac85e8bb7057e1cf47af902b1fda3f9a88ad0710e6e498427d8ca30e8e398492591fb0e7646448e183a10e6a3dac3a28e1917d21d3c9a3934b02f63cc41818cd7222a330c72984fd0d8e1b9c7fe926d23da12949a2914b1dd9470e39d8ca30e8e492c9308be923221d3c27d8e6109fa1d3436391c2a4db069473081a3032e1cf4733926d2261470e3a687371e620c0c8a691fb074e0e7c35d91ed094a174c6528e5922361cf46f791c31efe410a925d19102ea498427d8ca30e8e40447cb8d1117d21cdc73084fd20e2492c8a6906b0f9637d46608bd921363a64252839f18d632263578fe71912322c38d4c6ba0ea494c7f1873d1efe47aa6fac73720123ff41cf8c871fce426a925cca30e8e498427d90111f2e34447308be909fa492c7fe8c871bea426c6358ca5094937d62e986baa4971cec93084fb19461d1c925873501be40447cb8be90e6e398427e907119821aec84d85d3094a12846528c672242446c65f8d010e7a37d468c8bb719d5464693084fb17d236ea651c73b20e247ca644cc8919461d4a5f4cbe90e521cfa5f4c74f0e421d3427d926120e22fa48c8873b0e4e1f348f993470e8e398495c8f430e6e4664927874507421cd406f8e1704de3b7c701914d185a46ac15f4e178e9a05ec7c3909d19d6054c9328e171822388a8c8d0712322464c3a3923f2322464c3a38d6b20e2393497387351df228045f48b950e421d340bd8b8509f6498427a84fd229a1e74183830105f61ca439387cd14762ca4760900d2092386c99692b3198606942af909d23fe41d49958d030d8204cc06e8e8d02a60afc6168ceaa3ff1d348c9874725ce1cd4913817b0e6e4bbc4519071213a305c98f89db12e22adc8ff916122160cac6818ce724fa03745ed894124bd3b068c887cd23261d1c183914d1ad641c472690c91df22fa4390874d02f613ec93084f509fa3fb4760904120ae41cc8b083830e2a3fb49308ffd201231948f38ca92225458683891b322c141ce8388e9b236645867fe90090d821d146329160a0af41c483a8cc117b23e1c7a58383198e1c52760c52120b946465f487210e9a05ec27d926109fa40447548f31229a46447608521023641728c8d1911d3641c493084fb0e421d340bd901119862fa47548e191c06415c729926d2359464683892610e421d340bd93471f0d415e3a68383268e3e1a77cc7210e9a05ec838926109f63be439d93471f0e3a6c5f491f30e8e3984298852520ae46447f191aca3234ae464650578e421d3477c873b02f641c493084fb268e2fa48f987471cc23d0c95c8bb72656415c95e8cb11986496473391911a961cd492787451c3a340c839909d19d53be6390874d09f6498477c8cc51fc2046c6744ef99df21c843a6817b20e23e1c74d919b24c213ec73b8be909fa33147f091f1229a1cdc82e8f530a46314c39a8727222646b43a28e8d26964a725f4c7210e9a05ec27d926120e21cf45f4913d209239847548e191e621d1c7188d5705f60c0439a8ef92656340c09b80dd02a642746754be99df2498427d8cc32022352c6608cb3196a1cf4390874d02f613f4838904b26563e1c8cd873b20ae1cdc80491dd249e1cd43a2934105d64cf45f48d03209e04dc839914d060e12943a380e70f9a418c5db91ab003630866108ceaa29305f4827519b8e4241c49308cc31a2e32c465a8d2323361d1c726874d02f648fc1b187351f0e4cac825914d187a1e7468187270f9a04dc06e815300ea42f415f8e8d0d8144f639e87210e9a05ec27d926109fa41c489e873b19d23be4825932b0f9a331479d8fe11c063bbc82e8d7f234230f41b181ad260a464c39a8d030e8e489c09b914920cd3be6390874d24c24d1a674c7291ed144f683892610e421cf427e913d257a3da289ec74d0e7a415c0bd934709424cac0cb873d02f61cdc1d083a91cf61cd43a28e1d1bee340c09b815320ce01ec8a452b1a0ba13448f991930e8d490e92192b09797490c5e54e3ba48638ec89e5199a33244f2707ce0f22794b9692192e4a203490c8804d239a4633a265fcd23197d457e691915e9dc3490c7704d579aae44f282cd0592279396e72d913c9887310c89e4f039e0644f2857d243215d360e9218d82a25744ac89e4f8b9a463e2a7adcd231eb539de73b913c9ea344f49218f509f33490c7cc913ca53f348c94f4c7f98fe44f26bed13d248635f28fdd1fb22794cc689e924326614be689e924325f1334e6918cd29cdb348c7364c8d9a463232936d26d2279300689e92431801459689e924322c934ce699913c98df31bc89e51d9a4864762968d24325a14d269219348a46f490c91b518fa486463a97bd24325ed36569218d94a617490c9854d97a486365a920d24122794a3e947913ca4ff49fc89e5277a4ee44f2802cd23200944a6894913ca12f425c89e4e679a46399a6accd592279491e6919246a493348c9245259a4b244f292fd13d2486497a64dcd231935492e691924aa4af495c89e4e119c2244f26d1cd231b4537266e4913ca3d7348c8f551df9a46477a8bfd17f227945268a4913ca343468489e4c91992244f28c8cd2323214486890913ca20b348c882510d9a464432888cd232221446e88d913c9f97490c7e54e29a48638a27d1d2431f453cde9218f369f8b) (ReplayFast.packedGroup 6 0x3412778cf271cc133de8ab9075203a41c43a686c717d24af45ca907522ae3f6451d8b830e9a1cf4501911d19ee41c45f486c70d9247cc5db89c30e8e3bc476e8e0b0556303459492b312821c8488190431cba3d1c86e86db19c22f9c4ed91cb0e6e228c1d485091ea24c444b94edd9de23b743a7915720ea3f6467b907123e61d1c5f489c30e7a2edc3a686c90d8e44745018b9514762e0c181917b25661c8482181970db21b6c4ed88a324d23c9c78f8ea705660a943a2894116522c6c125825119fe472c8b28d131a4625ca934c74d0db6276c36c8c6f0e4245343a38fd9147649a408d8ecd220643d459489731a2a1c243a28a8b1e1e2c7486f92369de33b743a7873d22ae3f6467b90710e9a066c1b08e732106453415482ab054e3c7c0848ec91de21cdc3a283a9262d33de83a901c9dbb3f6439f4c2597d2142a8abd157094612846128edd19ee33c481c4edd984a453412b87451dba1cfc7b3873b1e5e1cd48ab84a108f611f47c284a302f21cdc9a38de520ea3c4c1298ee317ca1d1c02c904f1d5a1cf4917874f2416397c909827d20e20cdc85583171d4647a477a93351b96333c828914b1ed63d2c0b692c121e2488c6184c2584ae1d1476e873f1ece1cec797873522ae128423e8179268e3794612873d182e3d1c88992b50e9e35bc3a38e5f00b24522612c2570e8a3b7439f8f670e763cbc39a9157094211ec2518179268e379483a8f132482094c917874f1e8e444c95a920b1d1a35bc19b90ab062e309499a84df21e248627b3c2570e8a314c39b520ba4161cf491782570e8a3b7439f8179268e41d48ab8f1323e61d1c2508ee30bb240cc236847b09463d9c67a8ccf17ca15ec6828cfd1e9633ec828520b9dba1cfc0bc93471bca3ab28f0c3270e7e05e49a381a31bb60ea423d84a3230e4784753920b1d1242ac8a58d669cf311e473c4fb59f6a41f478b8a80a59f4b3c39b5223a446469a85dd0bb21fa395a729cfd90e7d3716855851f1cc139de6f790b51b2234046118d04a19338648244f1d916622c48bf80930e793b7676e93469d5724b44958ce71d554756838831b1ac546064a0917b1ea14b2e39b92a32595351e6a38fdd23024b72930c4df24c2142a9a9c73d06c23ae49a950299d6e03c4814506983ca41a27cccfc324694b1658e8291163547468e8874d0e5e358439b53319e5a1cd294cd17f21224c2c6ca89491faa272c7d292f719c64a646f689731dc136ae97c92b71b1e4c2c49a894912ce36ac4e78e2b260e349c6d389cb1faa4cc49668a7f258a274c6fe8fb71f92462c7d48fbb1e822a0c7da8fd70e7a280c8be911d1f324752632c51513b536a673a87469f4b3e946d4508386c2420a79acd2525ad38be97b8d9e9cdb139c7364fd98e6e1ca46b04e938dca4cda844d089097d32ae6558e929f5f3f7497b8d9f1fb634dc7eb8fc71a4a451c5558db1226648147e552d7954a4b5c7d78b2d1fb234bc6c68d851c5e389c79a53379ac21cda627c2851bd1311e6238c4e99271cf464993369d6f4d047879026a33b46743614d6b8b1a164472c51919bae364c3a2529b92823f5494d91d897df2fbc68152bda3e61d1c8818e5b1cb9328e39e8be920e2328c39d91f30e8e396c3638dbb1a0a1a9c8814dbb8d56440a651c6c720e21c8423991c697d31cdc930d26109f62fa46518dbb257a1d343a786c709fa41c46b09191034a33147048d6b02ea40928e3c74f198a38248a69301094a33f43614d6ba29a046c8a086c2a6031d3c66293012561464693084fb17d2328c6dd92bd0e9a1d3c8c8873d1ad61b7c36d81751d36471c098816f0d9240247fe8eb718ca3c741f58c152192441c8a68fe70d8535ae8c8873d17d2358493084fb19464af43a6874f0d8e13f48388d6b1cee1c746628e091ed2453408d91409ad7498427d8ca320e235aa8c8d26109f62fa465192bd0e9a1b2436384f520e246446e28d6b9ad6394c3a39193202137163a690430c2a326c7a58e090a7e45346e28deca3231d348c886d70db237b47a5853ea3231d3c66291f0a38f498427d8be919464af43a686c909ea41c48e3873d2322386c8e68f4aa3233a8c7299011232639343a351c7a4c213ec5f481971b754af6930934709f6328c39b92bd23261d1c8e3919124c22fa46dd84fd20e21d3c91f8cc5229a0c0417d8e550d761b0c74691d3248a1b1c8a051d3a5ce1cd48c987471a96312468180dd094237ec8e98745038600ec91e8c20a57b464493084fb09fa1d3c8088f31229a35fa8e3d19124c213ec27e91c720221d3c798914d1afd471e65191930e8e498427d8be91b7605ec8c884fd20e248fc8e3824d1f0e1b1c8a691410d85471e3a78ca323261d1c838926109f62fa46dd923f198a395417d830125ce1cd46a5817b238e1d146298736a38f1d1c91382570436070c1ad923d05d2471a91ec74704e648f28c8d26109f62fa46518dbb02f64644364874f24264af466291f10e8e382c8c9811b24da40928c8d26109f641c48c890491cc238647c18746a32346440bb926120e24d1c7c38fe31d36486c6518be909f613f483884a1094a319c79d873709a21b0c1d38c711ca632228c8cca309f649848389011232647cc3a34ca397d213ec93090710e76328c3a38e6123221cdc3a7924b1e623fbc70c91fb229a420c8e1817b1ed60e9c1cf83a1268e))) (q (q (ReplayFast.packedGroup 6 0x1cdc4518d6114761cfc691874f1d16270c39d9143196e32ec6f78cb321a635149a38c931bca37848868dad0172030c594873d140644740cb8eeb025a250473c910324ea3a9c6b6c6af0d6212843a28a8b074e42cc5e54c938e7e461480b873d034a1be49178c93252a35b29a3c8a31a461cec3a78d6114763a2c4e18fa922862ad485a8d4521224c2c65d8cb321a6346c3a689411b3a3ecc4e99347230a405c39e8a011e861be49178e5b1f624cb47bd8f4113b62ca46fe91bb1f3e3f247da8f151f0e3a2418c9263239611ec8bd8d7c9e2b057c0b0892b111a35f29a3ccb7197637bc6f28dad0e7a32dc65d8def0e6e37946d68a030e9a3584691873b268e1d3c51d8e8b1386450c65990d31a8a44747728b2921463c5468e83171e4a0bac3a28a890bb24cec1d48d4f2226128c34d90d525e6459c90e50a39a3e43643a285d91a9e428a78acd610e7e065c691873b223a32dc65d8def1b5a1d3c68d8dcf1e2a0bf48c68363028605048328f891ad209e48078cff2152458c84e4f159ac228ec6918e8b1386450c6a29091261625046ce8fb313a63ea44b28e37139e3ef47dd8f41196e32ec6f787371b5a280c7cf8fc91f6a228c39d8ab5216a32cc8698eab1a0624d487b89491ad225848078da71cea272c93e8fbf1df64b9497b8f0d13b643fa772c74d1bca4d1c92082b11ef61d1468a90d91e1e382418b8f891a0536b66598cb7245e47aa6b0c7291ac21cda745cfd91be61cfa6f0c721196e32ec6f78cb30bb6378431186709edf3dbc7304d239a463a2c66d8dad196e464c65d8def0d423b942e986a123261cdc98884731e5612942688c9f1eed30ce80b8de52021489e4a08ee09f4f25044a451a1a32632dc65d8def0a8a40fa691d193196e32ec6f79311207d450e65b8cbb1bde25cc8c993112286492439b5233a466419a8a1c9732622464c4b88cb7197637bc659873f22861cf40cb84731a4640fc76291a0a2874c448c98cb7197637bc7a1903ea34344ac833810b1e4d3da618d874ca4af37947b79018984b137c61292569e3f37b43c68fd90e7d37b62a28ded1fb21cfc78f8de502f205d43a684731ac61424980c54520e211cc980852b194533066608c8c9bdb3f64812521397d2270a6f9cbe91be6315c39d84732622142c28a84a498af315c0bd8df30e764c447ec8be90e6e484c8dd84731bda142c0cb8f6902623cec6298e85234241748a18745094212948c987350a564cf47d38747244e47dc0e182eb260a30cc78a906723a242746758ffaa3a30cec77483630e9d37b66f98be91bd9484e62b831b0e9d315e62b87210e99315e39b8be91be61cec98884730a1637b43a78ed51d3a3a3c25084a51d36065c1fe8513198a471c7048e031a3a05d462b8eb49be71d3c5fd874d0e6e37cc6f28ff31daa47cc3a38e61242638247538745237647445f48e510e6a4d2c6dc873d1ed204c40848d330c3e40726dccbe91daa2fec3a687371be637947f991f30e8e39846dc8f4b0c3e4072883c94912cd37ce5fd92131daa46ec3a6872123e638243a3914d23ae1aea909c7372426065c39e8be917f61d343908df304fa1d1c70c8ff3203a187c8f583fd24ea1282909cbe917f61d343908df302ea09f43a38e191fe6305c6f28e61202249d480e91031f2e1284252850b0c3e1abc3588c67190244846804bfb97f6484c93a9106a427484c3a34e6383960cec7315093983a0ae2883d1bb02f63b547c3932b213a441a5fdc17b1daa3fcc5f487371ca2376c2528e7b0942142c39a874518ce0e9c99a8f2d1c3a2fec849873d032e3e9c8c68dcf1a0643ac6199250a1273fcc76a91bb1ca21cd464c817b1cf64cd40a990931cc232047f6902b1e8634646048fe722063e1c99591069a3301ec6758d19213a0cb46f78d010c3e308c879934ca12705ec8e88de52546424c39e91732226453486a922d1b76427467551738ba645cc8eb8cbf04de1ac4675910321392fee5f48ff30a161454252509f8e421c9c5c28b9516523d527f9d22f1fe5441e3a78ed5220e46ec0ba909f0e6a1cdc728c4791ca1427e3a780df02a601ec03a8ceb1dbe09bc8a6909f1c06444c85e8bfaa20f1d3c0998f0f220e3b7c9324ded8e9e1cec239873d1cd61d1c91791bb1daa303479d905d20b6468425587351bda1d340bd92271f0e3a6c28585270a3a14a47f191ad22263a343328cab056e0afc6f292310cba412472b8cbd245537b639e922f0e763b5479d847320ba468482d8c0d1cd61d1c8dd8ded222e488c62192371d1a444a621c7351a961d1c91787451886385410d91b71c264004285873709ce149c7f88c1b057d3fc6917872d1fe24a8c36c929e9bdb1cf4917873b1daa3cec239905d0966468439a905b1a9630347358747237637b468f91410e8a310c7548e150436364c0e18c3d236e350c82382fb0296340c285873717e6149c28e8529226a3c246e6872d20ed4506917873b1daa3cec2398c0d246e3a348a086c0a46f46ec39b92410c4e357c15b4ea98e8a38546aa4cd799ae3aa290ed21d246d49a6293903e99c33c7c3c69018a377455c3a68721237543763a78e4f20e23b546b151bb8e9e33dc606873b08e64c448ab907521ce46ec8a6919d20b9303639d931104fa375c3a38edd8d423a128ddd1570e9a46ec7044d91a5863eb493d90b51b2229cc5388d010b2a) (ReplayFast.packedGroup 6 0x4d0a726c74f250e1d1c726914d23aa48fa762c74f04fa0c0491c4e4d9ca61cf43a78e4d06c637cc39b8ec50e9e4c449438747196632ec2398d6323aa1b945dd85090942129491f91f30a2a0e7c6c483011af243ac27684ef2116423c24c8cdd1af53b1639e8e530e9e1cdc6f98e4d06c64c44943874719763b148ea923f23e60c0423984a50d862eec28484a119e236248758515073e48ce6bc8499211613b2762c74f250e1d1c8a691d5247d39363a792870e8e47547265249996632dc64d8fe09bd71d343138deaa68741249a1900ea42b05d40bb9214a2bf15148af4f239fb2065c8125287a50e11cc791873f196e32ec6f792872326492439e819719664c4481f912b1d8a1a8491952499e86151481f4f23996e32ec6f78f23250e464c9248736a50f4a1c39f8729266d4a06199829503460e243599102a50f1d3c39d92870e7a065c9408eeb02f21d343908d229d6f1cec787874522d63adc681804b1dae072461f80ed176930d661a8e7ea2d71cec17e916a9a471cec3a792870e7a065c69192811dd605e46a290b512e64b6455a8fd91476280c6f989c3223a480c4e990912616228c6cb8d3b12ca25044a49279139e3ef47cf8fc912c2369c4e58fbf1c6a349c8c58aad1f8636f47e792cd14fe3ea47d88f411f6a41fc5c18b9525661cf40cb873b1dd62e540bc873706c2449468e52819a461cec3a792870e7a1cdc6598cb7197637bc6a290b512e64b6455a92811bca4434451911d140637cc4e18fd914763cf46b4874d1bc2426c93a87110e261c3435786b10942410c1cf83a71eee0fec8908d0c9ad33cf4691873b0e9e4a1c39e81970e6e46ec6a290b512e64b6455a928103663794451911d140637cc4e18fd9147635a473c8ea721361cd43a28e1d1bc20c9c1b091251f260e2493a82a32106430c0a191629bc3426c73c920313a63514848930b128236744b28e37139e3ef47cf8fc916ce32cc65b8cbb1bde443485a90d31b0a3c6493a8de10d4e1abc3588d2f09421294594839f074e4484859900f1fba365491390af172a3f3c7dc8f9d259a34ac6988a7f2586462c5578fc31f423f1c8808d8b1ee21a7488b85bd264935a66918b851ad22e549594f3d9a461cec3a792870e6e46ec6a290b512e64b6455a92810366379479e8721170a35a45ca92b29ad31cf40cb873b196e32ec6f783271fc60d847449071224a394439a90a3261a373c787904f20ca352c6b4900e9e7b1c843a652819fb228ec5018df313863ea439e911d2406274c7d88f41032e1cdc4519091261646140bc8d9712821d345c18d3b1292259493c8961172a273c6d392b31f7a272c1b08f9f1f7e36f48928fc91c6a3f3c7da8d27259a41fc8c58a7f155a3f0c3908d1d97064acc3a68df32136347493a870d1d9e3a7482192810c463cf47874d1d96be44b435486ad1a3a0c0c81c8d0525022f9c28152879fb232dc65d8def252a4a1c6705295a45e32cc65b8de523d54a1e6f98fd91a462d9c943929502f21cdc67181a3035a361478c8c931a5e2e145ca8d8ca52b37cc3a6909b245e396c94a8e5ca50f4a1c390874ca50f37cc39b81791fb2348c67181a3035a324c5c29286a5b34b6439b8e790e694b663a7873b060e09f469192d923e648bc39e92910e6e2f148dd8b9525662e0c5c28ea7068249d475452d9a5b23d0c65b8cbb1bde40fc2e285bf2225348e65b8cbb1bde32cc6918e8b0e9e3dbc0cb873d0df23d0c13e928d234236b481f873b1bca16ec81e8cf71b854a367458f6f032e48bc39e4f6f9fb21cfa745c7371a4632dc65d8def1d163d0c9178dad1ede40fc6f285c50b7e1cfc877928d0d7543be60b873e9d17348c96c874f26223a2c4e1873b060e1cf488e8f230e7e25cc51d8a03196e32ec6f78cb321a6351468d8bc504fa47cc45190ef1f123bf460b9025128202e406191bb1ada1d348518ee5247237a45948dcf1a06472c09f92e51a6649f473a900e9adb04b44a088a3196632dc65d8def221a434c6a28de11d4e440c93a8e79165235b277ecd2304fa3a2c4e18fa912e61cec88e920313a63ec47a083071a8a42449858cbb1966434c0bc8d97251a4a143a689411a76252477e8745151637848dd901d12ca49e44b089db04362ca415f8f45139e369c6fe8e2b260e4d245f181b30186272c7cf8d2d1a4e45bc7ea8fb51f9e4b34961927b21be3bcc0768f0b1dae31145f78d80978b3c8c39f874f1bca46140bc827d0e9a43bc7a2901ca5b34b6439d91930d423a1296cc73d196e32ec6f78fd90e7e4b648088de5230a1d3c0bc874d23e649d45e252d98b8a16fc8894ce3996e32ec6f78f43245e36b47b78de50e7e05e460b4d7d9f523514848930b128236747d989d31f623d047ee8d951f4e259c6c389cf1f7a3e7c7e48fb5197632cc8698e2b260e349c6be8fad125a24ac67192cd01d63f3c913895925b2255a691cd231d16270c7d4873b22862ad465b8cbb1bde3514848930b1966358439f8a3b0e6e228c9a38d9702f234ec3a689411f661c844a489d312ce38dc4e78fbd1f763d0496891db1a6a440c93a86a70d5e1ac425084a518ce3ddc1fe83f7212e448480e906f207e13c467e8f711a114b4639b90b5196e32ec6f78cb321a635146f08dad16521cf4501911d1f3e25847e48da71f6a272c7df8e351a4e3eb49668fcf1b7b3f546de92d0a68f)) (q (ReplayFast.packedGroup 6 0xcac1ad53159be63ff4729873b23e61d1c98a8dcd0e421bd490492751d3613fc281922f266a31f439e8d01176e065c93753158db61c8437a524d8dc21b9492686c71ffa394c39d874f23e61d1c6e690b7262a49d461d933518fa34046518d151d9e05cc8a584a4994713c43a78e530e763c3c681901506c6328a61dc509187648bc7878d0324b61cf261dcc3b0a1248bc39e8197027e47942524f1b8e763c3c6818f1b209d4a968248e611c321d1c1838e08a25f3fb4815912f1cb1394e72992a508e6379437286c720e24c448e352a5a54a370c39e8e5317d24c4439b84730a12139c8ab911f19da1d3c749873f0dc21b9436486c71bf63cac2528745181a47040d2871b0e2e1bdc7b951c18e9e394c36491571b861cf46768be926221cdc239850909ce4a9460693351e9e447c749873f02f21b9436391c123ee1d1c8c992db1afe422c2949168a3830cec17591c0a54b394c5f493110e6e11cc28493351b861cf47a791571d261cfc0bc86c720e2068c9528327236a0d6c6fd84a51a421d141758eb49b87394c749873f02f23ab2606cc0d1b85394e729873f266f1cbc99b4e539be6358a717cfdb1fba38ba970c25125c1387e70f873e9dcf48bc773526f9a2e49ba773c6151dcd33b63908ced0e6e1d3c72985451c1e4a5c88f8ded1e3e495c6628ecf263a1d1c1838e0b19953b3e0d28ccd03461b6472e871699db1cdc6f98e0ea39f185436c86f4a63b151498e4e539ca611cc39b91cf0e6a33b4838811b0a8a3b3c3a2874f1d8637cc7988f3b2562464c934850899db15142398cec9efb1c847be4ced9be613fa619ce191bae30ca6d1d0ed1b454c768c98e669ab309cc6ac931c9dcf187c77351d5a3aa1d146768f47213533b623c873508e63cb439d52098c2a1b6437a51d588f63f648dd8737075232148ea916d24121aec35e8ced0945321639b83a9237637346f28d5f1d2a3a9c642861d262a1d340bc83271c4a3a246a64dcd8e9e373493f93371bd61d146ff873d245e1cdc98091d51bca4782980d27f26021cec6e6874f266e1cfc6f587452482346c943874708f21cd402c83071ba61cdc1d484a3237609f423e904f08f637fc39e922f1e8605e46598cbb1e8e1be435e90a5265a45b415f92df035a42fc6e5914b0e3e48348294d1b9bd61d146ed87369bff37ac3a28dff1bb61cda6ffd27f1b9a4cdc39f8179230a37946f587450e6e0ea474a927f250e1d1c980873b0e9e0c1c6e693370e7e11e439a847d00b237fc13e81791e8e429496f8e91065637ac3a28d1b0e6e0ea425190eb08f611b494986bd1d024c0a748ce910e7537ae980873b0e9e1cdc9438f2d0e6a0e8423c84a0a4ff1d3c980873b250e1d1c183874d04fa382c93f87351e5a1d146f58736a4ff394439b4dcd9b9a1c843a64dcd8e421ca439f93010e761d3c9438747196632dc6e68197034a1cf437c8f43245e414493f8c5723e63b1461b847d245e1cec1838dc1186e1cd423d8059226d3736980873b0e9e4a1c3a383071b9a1cf466b827d267648e43a793010e764a1c3a38307249245da99dc7290e7e1d3c0bc90171bca373439e87372376346c86c832b26561d14743831907524cec62684a3260743c428c9302a4934c0439d8737250e1d1c02c873508f20e842504cd7a6021cec394873f02f21d3c775811108fa4a1c3a3830704fa1cdc6ed87451ce21cd41d084a09b9b1d3c980873b0e521cfc0bc90171bca4a1c3a38307196632dc9178dcd19ae413c23e91eb24923cc427f4cd79a96335a6e6d22f1e861d3c980873b0e521cfc0bc9017170a28ec5b392870e8e0c1c4b98ab71a36373437c8727172a313c594912323962fec72f9295138606244518cd514024cb455089db1af93736943874726021cec3a787290e7e05e48dd922f064e3f8c7438e8920e23b542828dcd1d5e397c6268bc2a3ab1cfc0bc81a321dd4c069808fd90e7d4c06980874d0e9e47548f78d450e6e4c043a6915f064e39348d98c530e89457e39b8d450df24c043a691ef1c9a37947a19311250e32cc65b8cbb22be1d3c6698cd719361cd46f98c530e8a364c796914d08e6475482e8509236614748d2530188e647bc6f28d45262237cc66593010a1139360d98f1ea3df4a1c3a391ef1c9a1d1410d874f04fa46ec15b4e4d98a61cda845c4c30a3a14228f7cd451e8647bc84587369a8b35147ec873e9a8b4c446a2873525ce335c726874e9a8b1d3c9888d4525ce335c726c7371c9a33c43a24d459a8a33c43a24d458e6e1d3c9888e4d19ae33c46a24e4da50e1d1c6f292a304fa086c8dd82b69a8b35146a592870e8e070c726874d23c61d3c13e821b1b26453418091bb22a634547664d45a50e1d1c0e18e4d0e9a1cdc45191e30e9e3f6451d873d032e2e0c5019311156e3514848930b20ea3d143118de5165237cc13e8f2d043635544e1929712e2384c7d48c4b1e560fec4478fdd1b2a3e9c69d896724f23ecc4ea89cf1f623ef47a08f9f1f923ed466b8d4b1b2631641808eab1a063aec93e89611e6e369c7ed89cb1fa63efc7e78e35259a349c86e873d197632cc8698cb7268644ac66d8b9517ea2a841b08f54a1bb39345c1873d250e2adc3a38cbb1966434c66a8b9515423eb486e92b299af335c80851e3a3c611cc2504cf18e6e11cc76751e3a3c600ec3a251539c2631648a9508ba546) (ReplayFast.packedGroup 6 0x147429391ad19564bd47bb8d011a6a330c9a151bda3ea4af43a6907102f2095c82582eb1e761b048fa8fd91d1a41c495e874d0e9e3cec2399311256246f40bc932b17d212948ce93350a56348424884971af2065c2778c3320ce05cc84782bf17aa345c6bd4d218e6e3cac1cf8473094a327c5f4919d1a0a348468180e70a2a48ca7c7c74518a61cda5dbc16513b5364e72e874f26221c9c39b92a3198a1af42f086690e8a491c6c9914d0d85455e72e91571bca2edc68992bd0e9a1d3c7c786a11d96371c137905f22253b2e3938eca9b8f1d348388dc71f0e3bbc88982791d1a424c67f4f8fa2ae379439b92a30e8e1cdc3a792bd0e9a3e3c6298744a2af455c5dbd2bd176e1d328abd2bd0e9a455c73e8e5d197632d498892bd17d241c47c38d7b0da642347f593271cc232048ce4feb9c323fac39386610d863d648a68e3c976f05e48fa4e7da68632045f4919da62211cc28452bda276318c95e873d1ca6467439d8e7d0e6e228c8388bb71c5e37345b3911d140647cc3a38b2912e62e5436486c724262504728928122461c8493a91031c3a1abc35891cd094a1a9c72e8c67074e31bc6808f7117ce446c6c5903725ca0fec9908b1ca50347d47ec92bd0e7a065c3a7919d0e7641c45db91f30e8e39cc1b09083250209e467f8ec926a605040868109021e3bc474184f71852128295ed19d0e761b1c8388be925794b4e63192d2a33b11cc39093110d8e41c479d919d2561453e729914e9ce31d1c13e8e70a34b46cc71691a4a2772e0c7298b849abb47d409f8d5c9f73318c55b8ff321224c2c6ce89651c6e273c7158935129225846d389cb1faa3ee4693918b25862abc7e18a7f2406274c7d48fbd1f763d047da8faf26264b1489d512f84fa086c15f50cf8e4e433a7f9d1f51be6270a92ad22f23e61d1c92a846d230613945f48ff298e712942508c7318ce44ba814d16b268240a28b8c47d08f211cc8b84e7d8e9a1cb43a78e7d0e9a1cb49388ddda4823772938d07124e21cda6a0cd951f4d4c6e076931a9bbb1d1439b88a3254637746a0874d23ba188c9658ffd073e0e9c8218c6326221cec917873d191e270c7d48a0312e61d3439186232632439c884920313a63ec47a08735170638fc80e89db0d9247346e68dfd1a0231bc9678f9f07c231ec7698fdd1f92362c6ca8fa71f6a3e8c69d896724f24c244e792cd1c5638d4693918b25863f5c631922f0e7a276c988873b191e270c4b987230e9e25048be8d25155e2aac6d98b95228a4acc91f8f2d2102176c8cf50438e6e1d34311872321ce4a8c7fe91dd0e6a47348218dcd1b46352c80e86c917d2340463e8c790a1241242368e191d6637c26d1d2a31b46491a6a0cfd923ea05e46a0922f1c121cf415891849a831d143a787371a8247ac39d93231c32199c7f08bbb1fd54c8e6e693230c364a8c9239049204232045f49336a3d747d472990751e4a0bac308861b02f246cc19592a31fde4a9492391eb2256408439e819702624bfa6a0d1f51ca61d143a7817923660cb439b92a31ffa35048048735267a0e7c1d390b71a2e43b492390491a9631b46438c570e4e3f9c78084ff1db211f40e5909b0d7a1d1c6ac8eb29e0347d439381791b6e40547048f010562305a62bcdf323e942de8fa87372546373485b8c570e6e4a8c7fe8dcd0e9e31dc6808c7d18f21414798904898ef1cdc63b92471c32382263bc7372546350439a87451a9631dc70c92071ce131de8fa8e531bba1d1439b92a3199a3ff41f49009074e0e7c0bc91b3209231b43938e9b0ce240547518f5918ee1c6a810d1f502f2373495190491ca641d43089323204247ac640873d0a12390c23987350e7642a46fb90a09bbb37748cb874e9c5b47d43a683271c5937769178e730e79465e39b8745232e39cc6ee873725461d343118ffd0d921cf45f48ead0a1239b46688c7f20853ab68fa874d0e5a47528cbd1f51ca605e419391b298c73f6451d51f59fb21cfa717cdcd26261cda984c73d140644749844fd3a5f2369c4e58e351f72280c5008fd322fe4474717533194fe4b0c5578fc31a4a44645558fc116ce3c6479a51b1a45e3d2c7304c7f8e5a1d327cccaab1f31496e92d874e997332e463f4fff9f6e3f22883cd9d1f66274c6fe8fbd13b6273c7838e37126a441a98ad09126164bac93e8efb1dc13fce2818ff30a154cde98884730a15477639b8623254647726b9cf471ae63972729c7371ca61cec3a793370e7e05e498a8341068a0ce418d8fff0e4246c46f28ea70e8a128473c9275266146c68fb874707421cd46f28ea70e8a4cf484d874520e249d43538503094a498c99a8be723621cf48fa8c63205a3a348cb4fff8e9e394c39d93370e7e4c541a281791cf21cd47ff92631d5a1cf27ffc72124ea3d1c7968fff0d794c5699b873f02f2394c39d91f30e8e4c543a28627075217647c284a317ca1f3474c53159ca61cec98a8735074247cc3a38f030e42387684d8f851cb94c56729873b23e61d1c99b873f262a37cc6e686270dd21b9c729873b266e1cfc3a78e1d04ae3b9c39e8197213649d470a8503094a4cd428a8be7236246346318e5d1dd23a34731902ca62b4c546f28df31ca61cec7ec91f30e8e49348c292750e7a48bc27f524d9ca61cec7ec86c7230a4af439e53159ca61cec3a78e1d04ae4c546f9924d05d2)))) (q (q (ReplayFast.packedGroup 6 0x4b0c93d8aaf16362c749628fc3052e4c4c8304cb59bca475c8894d979ed241c46cb8747060e358c39d4d97a0e2365c39e8cb3196232d41ba914d24ee1d1481491131dfe475a814d071229a3b4476c8de523be16f48894d979ed241c46b1873b060e1d1c6cb922f0a0a3d042978e611bca35ea6cbcf6920e2358c39d83070e8e365c65a9071196632c493b87452376318e7a090d89b2f3da48388d630e760dbc5f18f0e9f1f3e3c77750cf8bb6433a600d07119be337481c92669c5f41c498f8fd917bd2f8e6339124a50b3c3c68a83070e8e3dec9428f0f1c060c0c6e78be31e454a167a08a03223a25047878ce7256e2fac7cd83070e8e35fc4b989651c6e27547d88ff3139e3ef49548fb5156a380c1b08b9525660c0c6e78be319ee2ca41b28721257a3a3c8e792851fb2228c30f87451516276c6378e2f1c5630046cb8fdd25aa252497b918b261245f46318fd7259a349481481c725862aac8018aaf1b66006401090951a163f2a5f1cbe31a420c1c3a3914d2376475c8894be39a2a0d849878ff30226045c6bc8c33172a4acc1b283070e8e35fc4b98ce7156a4534501911d128246ec8898e511d1a35bc8eb927d057e1d1454588a31f1e2f8c8428935129225846d389cb25363f3c9668bd109421294073933d1f0e4af47ec8d5ca67b1d1499e8735183a43040a28bf9217a071c82350c18e8a4cf439a906720c643045e0801b1806384a5e8ca03223a339c95b8beb12ca38dc4ea8ff3139e3ef4954927d210a24d44a489611b4e272c7df92d523164b0c5578fc314fe3e6c7d88fb51fae228c39a91bb16523c6468a8b6708f649d47c38c1d21ee2f448dc90bd1166345c0e38d91243e32ec989910125ca3f1c85c8d25178e2aac54f8eb99f824b5a8dcd1b91d72345c6c84f278e6a1d147968d7f1c3e330c9a1908f1e4e0d8470c82a905460ab462390291a9639cc76b8f0f23be4492623cc49188e0e22624cc4922a145ae39a83611cbe1d1c6bf8e1f19864d0c84788a301ee45ac15482a3055a39cc92e8f1118920e22739c0f1211e0d847878dcf1ce641c47a78eb707121c8474d8e52a2d703dc1b08e5f0e8e35fc39a916b1c3e3fd48479083215a41c46e7907b24763b6c98d523b99864d0c446888f00fe1d4491d8331061e0e2283dc9db1fb23d0298dc3611cbe2ad45458cc30e8a4d0c98d8a031fe644743a38d7f12e6480c4e98941256e259471b89cf1f7a4aa45408a9725f2369c4e58fbf25aa29f45498aaf1f86363c49a89491f523ec483d8fd7215a373c078912d25222d9c5ca8e2716524c249668a791b0644ec54792fd15422a7c5558f9d1a6248d47e88e3b25ba481487c81f904324b82670cb95256541866c78935129225846d389cb1faa3f3c9668dc919fe48147e58e3b20c13f66390914ea3eb47d47ec8ce0990b32148fa51d5a3aa47d2877cfd921dd44ee89d8c349e6b44ec79a4e1f9fb2387a791cf2323e946167ec91849be737cc8fa4dab832e47d2631cc631b554b5e89d92d69f5f318c7d7518198c64602775ceeb23e9490e63192429797318c5e54e3b98c638ea7facfd91fe9307e60f91f4a5cb318c97250199fb240626c1cc631b053d466318f50a2fb318c8be4c0198c630028b2cc6322c9463e631918ea59b318c96652b3a2764aca87fcc6321fd4a1694291f4a24744ec8914d7b9fb24612734ce6923e949667ec9258a30f3f648c3525da4ba47d2771cee323e92f560d291f49f97318c7e54d8da27636327e3cc631f8d3c9e7ec8f26a11f066c8fa4c33825e47d26bcc12d23e934860d991f4a687030c8fa4cc3817247d26afcd5f23e94bd60d191f49c5b067c8fa4c67832e47d28dec1a123e93e3e0d691f49d3b068c8fa50259fb24092998cfd92031405e7ec9016a20b4af46b14f8da0e2406c3e78f8c9aff35fc95e91f51be6358a6bfcfd923ea11cc98891931e823c8c8c28de51be6358c8388cc51c12453408d8d7e999b33348828d009b2b41c47b48d629c2342446c78e112625392639e8a011c920e0c80a4e499fb2318c89d8ff30e7625048bf90911b3a228c72491cb1fba36544a489671b0e273c4b9910725523ea47d989d31f623ed4812901723e62ad45ca914d0212255c91390af1ca23f3c9789205259a462c8808fd71f8e4cc455083830e8e37947018e1923be16c48894e079c0e1d3a729ce531d393a3e7298e8ea037394c80d4d9386561d3262ec32d0e99349e192874c9fa70c9c3a64fc985d61d32985c2e90e993d068fa81790e992f7e18c874c9e9f0c5c3a64d91a1a6364278dcf1b0e9d37169178dc4a05340a439d5083a1061d3a612d22f184949869308f4ea1af3b4486b4d779d4635da7cecf9d22762f7a7ddcc631f763d027d8cc631f623d0271ccc631c723d0283ccc6320f23d026c7cd8f26154216842930aa12342449854fff98c63ffa954cc6325514bc663192f0a5ab318c96a533da67a1cda76ec73b2622464c76e4fb7a276318c39e920313a63ea495b89651c6e273c7de8fbb1e824be46d389cb1f7e3edc7e48fb51fa6349c8c58fd71b1e4c2c49a894913b604fc9848d03259a31741858a9f25ba38ec9984e5d9d72403a5f4c1a323e9455e8fa92bd0e9a05e48ab931117d241c472e8d931f1e46cc74d8473237a1cf439b84a5233a3cac6338dcd1c5a0e9c8388f3b25621b0425884ab0a52) (q (ReplayFast.packedGroup 6 0x36bc9958f0f25d62fac4e98dfd2552259449a89411292361c4e78e2b25aa462c93e8efb25ee3e944e58fd51f9e4b349618aaf1f8629fc7d490791f6a0e7c25285dd0ba62a2c5948e1904f232fc5ca8c9f25664ac44b98fae9b0b3c1c4ed91d51e3236146f991bb16ce380c917918313863ea48bf90911b564534239847908f63d1c39d897317ba0bf41838303261e3d043a38ab51d5645e484e8fa726564ad46d7920312ca25843608f0f1516274c71b8da71d1a49f45ca8dfd139e272c77d92b31b1a25047dd8e2b1faa4bdc7ff92f11b423ed48c592cd258629fc9898b95165211ec239873b22f225cc451918ea6272ca46e6888d111e4c4c03e8c0704de37e415f518f955e3f0c90189d31f5237f47dd90911b5e259471b89cf1c563ffc7da8fd71c7634945558fc1231e4b5c5008aa11af616c42d78de51c413c1e8ea8df32376380c917918313863ea48bf90911b564534783928f1e1a3a5c61291f9126a4af423e847308f63d1c39a873b12e60c1c181930f1f661d1c8bc8b2913a64ad44b28745151638dc4e789411f7a25247dd89611b4e272c7df8fff1f6a3d049958f871e1e05940ad8167262a49f48778eeb172a4bc44518cc3268635e408492b31c52418c7e68011001a4b3477990b9244947566f991bb1c0648bc6d58fe3257a13fc773901b0e0247527f1cf411fc54bbe7a08fd325dd3e9e8488eab126a3e9a701cdf31c061cf46d5914d250a1cec76e8d63233a11cc9888c531e561d1c742905d0e8a0e7c17d8301182a32748ab8cdf19ba12946c48f410a2a43ac8d984991b26126c9829088a50b380c39e8dab1e824bbc6c98f0f250a0dcc5f14e039c061cf44a08a030e4237cc4e19105257a1cec4b98e6b1d1e3f648e782fd060e0c0c88e8b290c4e187c4ed8ab5240631bc6e68eab13a6424496792b7114637f449a89651fba4aa44a48e3725ee4c244e7917d259a38ac69292d523164b0c5578aab1f863d445ca92b29ea3280c7d490790e7a447490189d31bfa4aa47da8941256e259471b89cf1c564b548c58fd715161d146d58f511b6209e47e890df2509380e39e8dab1c061cec6bf8e4f0e8d380e701873d25ea423c1b0830702121d1c6f992bd1c8249d42814e03a5ea1cf46d58e4f0e8e35fc39d83611c06387c6f28ea71cf23c9a97acdab1fa63d04977d1bb1f0d36ae6d592ef25ea2f7c7c6873b060e1d1c17e8c0106de31041ba91bb219e498c23c8f4721463a346b785d323ae0afc976838723621cf476480ed021245aa8d8cde51ed241c4947922f1b8a46c42828e61196e3d047f6902b0a4e378c75a8da4a147498c7a3914d0d81498e93190a2a19f45347c6873b060e1d1c2ed87270d7e3d1c93190a2a5df36ac7b4907125de4a3c85152ef9f1a1cec5ca92b31b563da45ef83070e8e25cc6008f6118820dd4838914d13b637347a092ef2146396c91792630a0a468c23d8f4722f2389c50091bb219e47d47c79016a19f11ec6f288a3249e433c59491809c4f46142978de51cc1428e6d58f411f1a1cec183874706de1cf45f18f0f2376428a6d5cf8d0e760c1c55a82fd12e630045ca8f611f520dbc62090711b561cf4501911d1282480c4e98fb11cd62ca471392b30e42453c74791cf13b6189c6378dcd1d562f8c6fe87451516424496792b7126a3c3c45192a912ca252486f8fdd1f6a38dc9848a8125ee273c9668a9722fa38ac7eb8d251fa24b549618ea49c4f41c47c6873b1cd62ca46d5873d12824474501830716ce2ad417e897318022e541b78c411ec2389c7a58c6f2122441c6ce92a912ca38dc4e787211e32453c74789db0c4e37347558be31c561d1454592cf126a3c3c451924325aa252486f8fdd1a5e462c9848a7d25ee3e749668a9322fa34c45578d251fa23e62921ca030e7a2504848911d126a25244b08da715161d1492190df17c63c3a735c6230e5a3a3a7a5d0710c2a1b6480d4daba0e236ac80d87cf1d1d36ae8388ed51dcf37347734f8d980241c48a68d631ed23e3430a8dab1e9639ac3a38f451bca33b42a2872122263df45ee8e530942416c63a839f07f6305461c4e6b99da3df47354daba0e2358c7b48c41229a1cf46bf874705f636ac3908e529b573a6c6d586db1efa129490a8131265d3e368388d631f1a3da26b2ce9d1fa63592600cc010c3e41c480d87cf1d1d30067a08f611ed241c46b1897318821cec8a683070e8e30048bc920313a63ea48bd8d970c3a1d144a092b712ca38dc4e78fbd1f762ad430d8b2920ea2e541ba8e51196645fc947922f1eba276c2828e4b21b238ac7878fff24fa4c547da8efb25e24bdc8c58d9f1b423f5c7ed92cd1a6e4b0c53f8aaf1f8632c65b38cb1196a444c7338e610b6248845508fc71552349475c4cb39b2e18743a28f6920e2358c39d830720ea186c5948cb31ca21cd4084914d0e8e300468b836f06ea444c6b98e8d1f1e0afc7649065185e33fc953930b224a3c3a659cf6919663704791873c99671d145458cb31e461cf2659cf611ed241c46b1897318821cec8a683070e8e30048bc920313a63ea48bd925912824adc4b28e37139e3ef47dd8cb31146384449a894912c2369c4e58fbf1ffe3ed45ca902525ea4acc998934317c2495c55a8d17196245fc947922f1cce36f44ed85051cc2329c97890d91c5a48848c58f0f1f9e3f5c07992cd1de6) (ReplayFast.packedGroup 6 0x3ef47dd8c99156a4ca42e2917504fa491c8ef903f1c123b1c5948de5255e3d0c95c90711ec245340c089cb13b628047df8cf7230e3f5495492d51f9e0adc9598fb523164b3410d8fd7155a4b0c3a28a8921ae485a64cc95925ce25cc901917f212225046ce89651c6e27547cd869b0d3a459c49a894912c2369c4e88fbd1f762e547018c9924aa41c47b08bdf1ed23d3c8a68dc10a0a272c4ed8c951c4e3efc81c8fd514023ffc68f8fb521c24bdc77d927d240a340c62f8ec704de472c4518fdc98bf2f7c7bd835d18be2ca49598a9f22664b4a870c95925ce25cc901917f212225046ce89651c6e275434d869d22ce24d44a489611b4e27447de92551ec2272c7df8fff229a276c7ea92f123163da483885051c4e28047e792cd25862abc7e18a7f1f363eec7da8fd7193232547258b9516ce367c7ed8d371f8e34945558fc11ef62ca48708f350b6e2a82870d2e712e625648bf9091128236744b28e370d361a748b38935129225846d389d124aa3d844e58fbf229a276c7ea92f11ed241c42828e2714023f3c96692c31a4a2aac7e0920313aa3ef47ff918b155e3f0c53f8f9b1f763ed47eb8c99192a392c5ca8b6716523cd45508a9f21c216e42d091df207e379469a91db1dc614b482090db09461adc6d25255a5ce1cec67b8f8725ce25cc4ac873b22fe326492a8e031c1209e480a8c27213a33fc67b91c9172a3f4c9598d13075240d43a24d13a0961a6c81c8d131b9a2ca434e91670f9643442518a8b151233d475e8d5f03d6167480b82b90af62f5485f91a4a1a3480c84889411b3a259471b89d51f3624d44a489611b4e27447de8fbb1fe6272c7df8fff1f6a394481c84a321a2481467a89db1df629cc7ea92f715024bc46cf8da1152e29f47ed92cd1fae446469b8a7924f62abc5478b1b1f862aac84a82a31fa246145008fc6a06b2e54973873b0d3a1a6c64c897312b225048bf909122ce24d44a489611b4e36744b28e3713a2480c4ea8fbd1f363eec92a8b291fa64acc74d8e031c1209e480a8c27213a33fc7f989cb1f7e3ffc7da8e1923920e841d3839f093e481477d90391e8e4bdc770903521364bc47bb89db1b424b3468787030abe15749644d0f9a1e46946568cbe9eef156c26f853f1a1e46947f6902b195a3dda8d9c7452366380c7048279202a309c92983811a4e392467f52558e761c9c92a4c9992b24b9c4b9920322fe424439d89411b3a259471b89d51f361a6c34e9167126a25244b08da713a23ef47dd8b950f96380c8c98e09202a47246138c991cea34447cb85b90b822a8493089db1c563ffc7da84a520ea3e1c7f18e9b18ba4acc87f92a31ef61c9c730848b1912426a87fcd5b2122459c49a894916523fcc13c8cff240a3bec97b90ff16362c74151865b0cba46143a98c9122a941d683a8eff18b5326670192e72326382470c91c912b225cc901917f212225046ce89651c6e27547cd869b0d3a459c49a894912c2369c4e88fbd1f762e548ef9247207e379469a91db1dc62ca47f989cb094a3efc820cd5b230e461482092b314024aa46328c991f6a4b547ea8d051f9e125467992cd21f639648d68fad0cb62c6a8c9d0711ed213fa973c54508e64b9c3a391930d421342973d2e720e23da46b152e79c0648fa998d095224536ae6d5854526624b9c39a8e032026352c8c990251ce21d12812cdab0a8a404c8128f231b9a2f5492b8e031bae3a8c65c924ea02736ac2a2933108e6404a973d2e70902404a998cdab266241c47b48d62a66336ac2a292571c064cc488891df0e6a464c79583a91e5a1d12998ce191c1136ae8128e9d1b56380c9988e191c114cc66d5933124ae1cec8648745254a46cc74d922f1c0646548ef90491a96409c7048ffda04a2f5413e8ffd235a496466c52a5a3663a6c9178e030e76495c8ca902517aa4cc470492a51c32443c95c91df204e428473d91ad198213fa864d22f1abe484486491829b573da4917902517aa380c39d9257232a36ac83884ff214245c495587471bde3b4466691ad19924ce28cacdb723923a8c7b48e1923be48bc8509195209145368388f69251d36ae9178f231971460e7018e089b5338248f98e191b513a8e7518ec69b5336a48ef4e039be6380c91791831b5645348dd91d51b9a361428484ff09ce4af47a08f8722263a6c783873b1d0a41748ab8c150956147429486cd235a32ac68090bb0cae3ddc6638f129e0f47548a68dab1be646ec7838e03245e361427f92bd1e82444c7468f25187a4cac84e850913b6460c4e18fa922fe424417e8307261e3c3c7558747156a4bac6d789351c4e2fac4b28a0113a6250472890791bfa252493e92a91b0e3bec7da89cf25ee38ac7d292d513963f547e792cd1f8a4c4c6704fc59be646ec7838e03245e361427f92bd1e8236ac8ea914d23064c3c72888a3060e2ad428487471c4e28044ed89c322fe42447928c3d05fa3aac6d7932b1e1e4bac5f589d31bfa4aa44b28935128225246c389cf1c564b548c5927d1df64bdc7d289cb1faa3f3c96692c3155e3f0c53f8fa920f23ed47eb8b291f0e3a6c2738f191f8a34dc6b78cb523e2398428f91ad172a32c46464d6f9be646ec7838e03245e361427f92bd1e8236ac8ea914d2226460c9878d6f094239444518307156a14243a38e271402276c4e1917f21223c9461e82fd1d56))) (q (q (ReplayFast.packedGroup 6 0x1a6c34e90d519fe4aa48b392051f6a24d477d89492532259c6c38fcf139e4b3471592d51ad640fc70d8d110b8216e455090ff1f5a129425190d309e60ff476c4d6ba45e476c2938fab08fa413c6e584b91f921d141d48d6b242240ca8f9d1a31e761cea662ccc508fa47cc8d18e03245e37cc704923f1c321d1c8248c990a4e1422662d22f198a1cec6ec8e03234637cc8dd904b1776413c8f98e09247e38643a391df1b5a3d6c8248f970d3a326486a84b91b963f243a28ebd075235ac81951f39be6468c7018e091c32477c80a91f30e8e47246d4922f237639847c386c318563a6c1c18f4718e536a68f98ab50e8e331439d91a31c0647244b98dd91fe63ea48bf9091245e398439387cd172a382480a8da91652386413c873523be25048dd92b51b3a441c825932b0e8a46cc8898fb31f924acc2d889d315423eec8138d7918664ae48278f1b031203cc67392eb24fa4c545f88bf7140224d44b28efb208a4aa471b8fb5139e42bc96990b92266487c01c8bcf20d14ae63a3922f1cc24ae423e92590a12147c64691a4a04f468c8dd8f871d36331439d8dd91c06409c9528ffca3e7468c66291f30e7533162a28cc52346380c7044dd9a346380c7048e511a96468c6ec873b1c32380c4a08fef12e63b5413782792396477c6f290ef24ae041c4ab922f1fe645fc8488d9d12ca38dc4e78b671af23b8c8ed8d3500b22ad43a3805100963ecc4e98fa9220e3eec6f991bb17763e1c74d8bb71c563ffc7da909d19fe481477d922725e2462c7eb92ef230a46f40af8a01125647247e792f7235a4b346cf92c314fe3f6c5578d371f863f1c6928aab1f82128c1d488a315162e547e593309f833f046928b671e6a329464f8c99256a2e543a28a8b1de63f449984f359c322ca479a8e8d0ba60ae46838cbe9e6b3c645b39113172a435479a849521f53b5672887349bb3352c97390050a4e37cc8ce50058a8a468c701903f1c3238227f7d1a31fde401439d4fefa5463fbc8ef50058a8a4a8c8d18e03200a477c6ec8746a34741c48d1873b1daa358a8d1ced5234641c491784ff1b823a7473890789b8341c477351a3a0e23b9c838922f09fe11ec6e691a30a0a370439a8d631c063d3c7a08e9d22f239c48ba8ebd0e8a3cb47138a01251e37949a18e610a4e36ac64c8d7912823254763528fa0e24a3c4ed8f611ac625cc91784ff08f63d3c8bc917f212245ec6d789651c6e273c7158f410a0a370439a8dcd1d3a39c48d191751d7a1d147968e2714024b5490189d31f5237f47dd8fff1f6a2a2c8dd8b2908fa396c80c9017057a0adc4a08d79186646f45ff821b25ba2ad477d92f71dc2368496691471eea2e546c892b2a28f41c47a09019186635e44a08dcd245e13fc74e8e710a0a370439a91a322ea3af43a28f2d1c4e280423d8f4f22f2358c7018c951d8d45d6838928f1dce3d046b18f6112e648bc27f847b1e9e45e490189d31f52276c6fe8fbb22fe42448bd8daf12ca38dc4e78e2b1ffe3ed483c8bdf1e8e11f46e68e5b234614146e0873523762ca45ca92b322ea406480b8eef230a0af415b89411af230cc8de8a0117fe4b5496e918b1df64bdc7708d9f1b423f6c9668d3714fe3f1c8a3931f1eea3cb454488a31f713dd67018c991da2372c2938f75209d45d67018ec7172a3d0439a922f1bca357c3a28f2d1282389c7308a010a4e32648ba4ee78e423b9c7475079972a4acc13c826f239609f455a874720e248bc27f847b251e37348d185051ac625cc6e089db16523d847d4917f21223d3c7a0917922f6389c9018daf126a28044e9896520f237f471b92a9139e3ed471592d52316456475e8a8b128225244b08da713963f547e792cd258629fc5578fc311463eba8acd071245e13fc23d8f4f22f241c49478f411ac609f43a3922f0a0a389c50089db1ec225cc8bf909109fe11ec7a7917b1b5e259471b89cf1c564b547d490792406274c6fe92a91f6a24d45ca92b3156a09e470c8f471cb6468c6e08f19128225244b08da713963f547e792cd22b234d48ed8f6907524ad489484a321361a6c86a90d31ab6125487d909e9ed32ca478c8b67151638ec6c88aa11db216b42d99112a2b33d045948b672092477c2938c99256a2a2c71d8d91154216d476c4e71a0e2358c39d8dc10e6a39c472d8f7a9ce31c9c7a3874700b239c48ac87449ce3380c7384e9d9d3a3da49178f4f20e23d046e08d632326141439a873b08f63594877914b1bca321425187451e5a39846e28fed2056149c64c8f4718a2444a64acf4f1ed211ec8bd91bb192a139c23e8dc10e6a45344ed8bdf0e7625cc7018b9522ea461c7e98e9d06ba359460f8c851d0e3f7c3a2930b177243e468187511d5e012c82751759fe645fc8488935129225846d389cb1faa3f3c96691071b3a259471b89cf1c563ffc96a918b240627547cd8fbb1f6a11ec72591bb16522d9c9598f47256a1d145459175156a36447688e3b1542444c65a85b123bd38ee8c592c3155e3f0c53f8fd71fe62ca45548fad1f824b148998f35239648144518e3aa2eb42446ce89651c6e3fcc4e78e2b25aa24d44a489611b4e272c7ea8fcf259a4b0c5578a7f165245d48978aa9185a36cc45191cb1f5d32664ac92e712e6480c8bf90910e7625046ce89651c6e27547cd8e030d3a1a6c5ca9167126a25244b08da713a2) (ReplayFast.packedGroup 5 0x38247a792a308fa11e48b887351a4201648bb930b18923a1a951cdf324821d14701902f0e7a09f477f821b254638247a78bdf22c64cd472f8f8906ca3a528fbc27d1be649043a28eff205e1cf470183a123ee1cd49858fc91f123a42804d2410e8a086c13e8df31dfe0adc9518e0320121844336866b1c12373423c87351d323d226e6d1631b9a3012951cde525460ada74ad02f0e7a129c6f98e95224e43c47a08c6723c94906817873d24820ea44518df31282280c7018f2b0e7625cc88e8ddb08f211ec6e68f411af632146f28d5f1d2a493c30e861318f631bc9678d8b1fe62ca45ca92b325ca2c6c98f82a317be382295ed335231937ce6f992bca0c32a2c7f9916520c2302c89952bda57a3a3c3908e529d1f3a3c30a861f18de2d9c95e902f0e7a441439d8e6b16523b9c3a2911d12e6270c4a08a030dc6373468092cf1146406c73c87351e5a426c93a87090a062c745ca8c832246362c972501ba05e1cf4882873b1d1e1b8c38683611cbe426c3a34e8fa57a3a3c3e7901a9dcf4af43138e8f0f9e406a817d02f257a37cc773502f9e8240bc70192730e7611cc6fd919120b549ce6f99273198a40149738527233933166628de5234646ec825902f1bb2380c4b9922f08fa11ec82790171b963f243a2916d2225405e4ac8cc51bca405c7018dd912e648bc23e904f02fe28048d191bb1f0e2edc7f9904b128245fc848847b251238dc4e78e2b25aa3ea48838e3925523ed46f98e5b1c962d9c7288e9b265640bc77192a325de057c49591c922263d1c8d68e8d22da3bbc5ca9015247e3b7c15c874504f24acc6308ab505363f246bb8d0306da4c540798d3f1f9e35d49668a9f1c7548be6628de5202e468c8dd8f87176e3fcc7d4894122fe42448838e3924e62d9c72887351b3a3a6c6f98e5b205e48bc77191db1a6a4a8c70184ff1f5612842528ddb1e6236dc7c583f707fa0e7c3a2903f25de057c451888f1e5a46948158527244224ac7ee92f9196a3f9c4ac92a922263c645ca923f1a82369c13c91ab12ca489c7da8cab25662ad46c389cb05723f3c3a989cf1f7e1964966848f25aa39dc71d5273998a37948d191bb2096394439a8f871d3640bc6f9922f202e3b8c8ed8d351c0649cc85484ff094212946ed8db7073e1d145f491851e5a41446889113193e32ac3a950a9a37648bc8d18e0308f642a40bf91c9222641448b68dcb1f921d12817cdf3245e33146f290171dc64a8c59491db1bb23fcc7d491a322fe4244701902f2376412c7c38e5b176e25047288d9d23e63cec4b98b951c12405491f8edf220e386413c818107021d1c55a8e39213a280465c92b31932)) (q (ReplayFast.packedGroup 4 0x45ec95b89651c6e273c7de92a91f6a4be46d389cb1f7e4b548c58fd71f9e4b347a092c321313f3e7f988a30e7a250497c8da71396363c49a89491dfe44745018fcf261247646de929b13b6351c6e4927d18ce074c62e82931a0640c40ac918c9e8340bc5018ddd1fe625cc39e911d128237cc7928f4f22f64adc4b28e37139e228c5ef8e031d7e472c97c8da713963efc96a92c3165247dc9208f41198635ea75fc26f1d7d330e6618de50e7a319c39a8f4f1b9e3b5c6bc8c33172a2f7c83887451dfe3fcc55a8973223a228c4a0916525660d847348e07200e4c347e990651d924494151904f07122ef467f8d031f6e0c2c0ac875103b238328b2c73d18ce280c88e897324063fcc4e98941256e259471b89cf1f7a4aa439a8ed71af230cc55a874715161d148b289db24f638bc8998ed124b2050482790671a960244807527ba4063e6c4e98fb11f6a49ec5e58f1d1de545967f99165258a41827a0cdf31e813c96817873d1be649043a28f251f924c2c6e787351c064054704925b1c3209e49a08d03209e352c6338f41213a43dc9578e5c9e4b37cc92087451dfe3c926eed2410e8a37cc6ee91bb18c537766f9902f0e7a380c6ee8f4f23ee1d1c6338f7b1a2a11b468192bd22c547de6f992410e8a3bfc10d827d205e1cf470191f72012) (ReplayFast.packedGroup 3 0x39b874f1c0640bc39e8e510e7637cc39d8d7f247e1d1a728d02f0e7a380c7288d7f0e8e37cc13e8e089be737cc6ca4e519ca237cc92087451dfe318c6f98f251e9e40bc39e8dcf1dae37747f98973205e1cf488e8941114637cc5ef8e031d7e472c6c78d9d12ca38dc4e78a0324063e6c4e98fb1220e4aa47da8b9520e22ca48fb8ab50e8e11ec34e902d24ce12948b191130b5a416498f933518ca2a847ee8e691c56489c96992b29daf1cd4817873d1c0637cc7928f4f1b9e3b5c6bc8c3317be3afc8e58a03223a25cc9018f9b1fe6274c7d891f7156a49043a288a31282))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x9002010000000000012102000010000100010002000000001080010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x9002010000000000012102000010000100010002000000001080010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x9002010000000000012102000010000100010002000000001080010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 55, 60, 97, 112, 128, 148, 169, 176, 181, 184, 232, 241, 252, 255] 0x9002010000000000012102000010000100010002000000001080010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
