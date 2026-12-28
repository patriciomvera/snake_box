import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2981b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1de39c718c7)) (.fork (leaf 0x115189) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b434851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c230450891) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x10117b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1a624c29813)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc16028020) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x73)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d232462849)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1c23746c861)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15a29446885)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1be1842f81f) (leaf 0x11b886))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1c234464851)) (.fork (leaf 0xfa1d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc708c1)) (.fork (leaf 0x1ca2b452885) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19a31442845)) (.fork (leaf 0xf61b435863) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1121dd)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1762dc59833) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xda19431845) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b859)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x11221404805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1c437867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d638c51863)) (.fork (leaf 0x3105209411021441004) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x158880)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23c4748e5)) (.fork (leaf 0x15a24446885) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21c434829) (leaf 0xccd92242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f21e43b875) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1942682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234450861)) (.fork (leaf 0x12621441803) (leaf 0x130830))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1822e450899)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c21842f859) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a62cc4a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1e43b837) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x5a034)) (.fork (leaf 0x16e29c43827) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1c43686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822e458841)) (.fork (leaf 0xee1bc33863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc74871)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11e22c0780b)) (.fork (leaf 0x1622b44682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1da374668c5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1ea394718a5)) (.fork (leaf 0x18e23c43883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1c2374688cd)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23045c899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15626c4788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c468871)) (.fork (leaf 0x1b22644a819) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c698cb)) (.fork (leaf 0x10a17b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13225c0c817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe3045f89f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2644a885) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x106a0b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x7f07e)) (.fork (leaf 0x1d62b45588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b879)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c237450861)) (.fork (leaf 0x12622c42883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x10915f) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x340580a012223044010) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x128820))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4708c1)) (.fork (leaf 0x10f1a5) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x19e32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3846f89f)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214424811) (leaf 0xe21a428849)) (.fork (leaf 0x1161b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1822fc50841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc768b1)) (.fork (leaf 0x16e2644b817) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235464899)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e21c07807)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1da374668cb)) (.fork (leaf 0xfe1c43784f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042882) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1762cc5589b)) (.fork (leaf 0xfe1842f84f) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23c474869)) (.fork (leaf 0x13a2344280d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1e43a835) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a29451885) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca32462885)) (.fork (leaf 0x1d21c434829) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13a26c4988b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea1a432863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1f21e43a869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109145) (leaf 0x10a20c02803)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1c43786b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d474879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1d639471863)) (.fork (leaf 0x14a25444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023c4608b1)) (.fork (leaf 0x17e2dc59897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc216428821) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x43)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1d2324638c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2d459835) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x202304588a1)) (.fork (leaf 0xce18c23827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1422644b895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x15e23c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc36869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19224444885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x119802)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23045c8b5)) (.fork (leaf 0xf616c2981b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e21c436851) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1b22844c895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x104a07) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1322540c815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1822fc5b83f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23b45686d)) (.fork (leaf 0x16a2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca12422805) (leaf 0x7c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1d232444849)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c237468861)) (.fork (leaf 0x14621c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x16a2944a885)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x10115f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15e27c4780f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1e238468851)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10113f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1ca2d452885) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1762744d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x19231c24847)) (.fork (leaf 0x1111b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1822fc58841)) (.fork (leaf 0xea19431845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x114a27)) (.fork (leaf 0x16e2644b887) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107147) (leaf 0x5a09406805)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23645c879)) (.fork (leaf 0x1be27c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a27446885) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x19a32462845)) (.fork (leaf 0xe21a424829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d45a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1c628c31823)) (.fork (leaf 0x16e2d459893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c61ac31823) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1aa2744a885) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43b859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1161ab) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1da1f43684d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12a23442883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x202384608a1)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c21842f851) (leaf 0x11c888))) (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x5d03a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19231c43847)) (.fork (leaf 0xe21b43582d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422744d895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ea2d459895) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822e450841)) (.fork (leaf 0xee19c31847) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23bc58871)) (.fork (leaf 0x16e25c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f236464899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12223c0880f)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x108a0f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c23045089d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19222443885) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x2023fc788ef)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d81f) (leaf 0x11a884))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1962ac4788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219424829) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14226444819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x14226410819)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x16a2644a885) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc3a869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762ac5182b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43284d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c236450861)) (.fork (leaf 0x11621441803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2c851) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a626c4a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b867) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4e01c)) (.fork (leaf 0x16e29c51827) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ae32463887)) (.fork (leaf 0xd618c2582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17626c4581b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe218428811) (leaf 0xe21b42884d)) (.fork (leaf 0x1722d459895) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e4588a1)) (.fork (leaf 0xee1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16e25c49817) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1fc3886f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c23045089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1da394718a5)) (.fork (leaf 0x12e23c44887) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1a2334648c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe1842f81f) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x15a2344280d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1e2384688c9)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x1aa33462885)) (.fork (leaf 0x1d21e434829) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1141f5)) (.fork (leaf 0x13a26c4981b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459833) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x5209404805)) (.fork (leaf 0x1622b45582d) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b63346584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c71863)) (.fork (leaf 0x3105209411822042804) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2dc59837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1c218428821) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x64048)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d2364648c5)) (.fork (leaf 0xfa1c436865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c237c68861)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x19231444885)) (.fork (leaf 0x1722d44a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x20230458841)) (.fork (leaf 0xf21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c476871)) (.fork (leaf 0x13225c4a819) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3205c0a813)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc34851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1c230450899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c718a7)) (.fork (leaf 0x19222442809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb0559232)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 0 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822e45a899)) (.fork (leaf 0xb614c2581b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1de39c718a7)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e21c436869) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x400608be1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023c474871)) (.fork (leaf 0x1422644a889) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x102a03) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x420740c815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x380400610bc17028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a25449885) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf3)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1c43684d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a26c4681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c2374688a1)) (.fork (leaf 0x12621c42883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea15429845) (leaf 0x19a31446885)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb7567236))) (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15e23c4580f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1e234464851)) (.fork (leaf 0xfa1d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e4788e1)) (.fork (leaf 0x15a29442825) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ca35462885)) (.fork (leaf 0xda1ac3182b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213424845)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023045f8b1)) (.fork (leaf 0xda19431825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12b826))) (.fork (.fork (leaf 0x104147) (leaf 0x3a05406805)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21bc3384f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023e46c879)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3105208c11021441004) (leaf 0x104e02262))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1ee2dc59897) (leaf 0x158900)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe1842f857) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32462885)) (.fork (leaf 0x1d21e438869) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1c228430821)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c619c31823) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x16a2744a885) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc34859) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca15422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1131ab) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x20238450861)) (.fork (leaf 0x12a22442883) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1f23645c899)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c28821) (leaf 0x11c808))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c4b893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1ce32463847)) (.fork (leaf 0xe21b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11519b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023045c8a1)) (.fork (leaf 0xde19c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23846c859)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0x10716f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14e25c47887) (leaf 0x132834))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023e4788e9)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe1842f85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19626c4788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023c458871)) (.fork (leaf 0x1b22844c889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1b634c6589b)) (.fork (leaf 0x10c17b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc216410819)) (.fork (leaf 0x1822c4578ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3345686d)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x108177) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d62b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1da1c43682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1422744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1c236468861)) (.fork (leaf 0x14622c42883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1422744c895)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625c4a893) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa34c49853)) (.fork (leaf 0x10a175) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x42004)) (.fork (leaf 0x16e29c51887) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xd259d244))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17626c4981b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x19a32c2684b)) (.fork (leaf 0x1722d4598a5) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023045f841)) (.fork (leaf 0xde1a433863) (leaf 0xc458123c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ae2644b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb21240c809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1c43782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da394718c5)) (.fork (leaf 0x11e22443883) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023fc608bf)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1be1842f84f) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a464869)) (.fork (leaf 0x19a2b446885) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1f43c875) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16a2b452885) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231442845)) (.fork (leaf 0xf21a424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1111f5)) (.fork (leaf 0x1762744d893) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c23746689d)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xd219431845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1aa2d44a885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f21e43a859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c145) (leaf 0x3205404805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46c879)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca38c51863)) (.fork (leaf 0x18a2944a885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c21842c851) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a62cc4d893) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1422744d81d) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6c861)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf21d434865)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1822c450841)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b474871)) (.fork (leaf 0x1b22644b895) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19e23c2780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc36851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1822844c891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c718c7)) (.fork (leaf 0x19226444885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf216424819) (leaf 0x119882)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a458871)) (.fork (leaf 0x1422644a819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6989b)) (.fork (leaf 0x10817b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3045f8af)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da394668ad)) (.fork (leaf 0x16a25449885) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x105177) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x7e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1da1f43886d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1422744a88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x2023846e861)) (.fork (leaf 0x10e21441803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x10615f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1ae35469853)) (.fork (leaf 0xea1942a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023e4708c1)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe218428849) (leaf 0xc216428849)) (.fork (leaf 0x1141b3) (leaf 0x173ee05be)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xea19431825) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x9a11406805)) (.fork (leaf 0x1da2b45582d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1c437867) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1d2394718a5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x105603404))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1be1842f857) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19a27446885) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1e43a855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29451885) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1aa32462885)) (.fork (leaf 0x1d21c434849) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a2ac1682b)) (.fork (leaf 0x16e2d459833) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1121bf)) (.fork (leaf 0xda1a432863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a25442815) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d434859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1201c02803)) (.fork (leaf 0x1622b4558a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x19e3346584b)) (.fork (leaf 0x1da1f43682d) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47a879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x1ce39471863)) (.fork (leaf 0x14a25442883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23b4588ad)) (.fork (leaf 0x17e2dc598a7) (leaf 0x188f0a612)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c21842f821) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x10312b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x60040)) (.fork (leaf 0x1111a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b2324638c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6e861)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045c841)) (.fork (leaf 0xee19c31827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f236464859)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1da2b45282d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10a16f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19226444887) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x2023fc7c8f7)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 20 0 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1be1842f85b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21c434849) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22844c819) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e2304588ad) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c619431823) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1aa2644a885) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc3a859) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1d62ec5582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43282d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1422744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x20238468861)) (.fork (leaf 0x14624c42883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1722dc4c897)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2c821) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc53887) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ae32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2cc52895) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c236464899)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd212414809)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1c43784f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ea394718c5)) (.fork (leaf 0x18e23c44887) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1be1fc3085f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1101e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234464891)) (.fork (leaf 0xfa1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2b452825) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca33462885)) (.fork (leaf 0xde1b435863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d95b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1822fc5c841)) (.fork (leaf 0xea1b432863) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x111195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x9211404805)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1c43786b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e474879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ce38c51863)) (.fork (leaf 0x3105209411821441004) (leaf 0x131832))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c711620)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610b816028020) (leaf 0xbc571238))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225449885) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x129822))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x6604c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43284d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c50861)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2e45a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x20230450841)) (.fork (leaf 0xe21a433829) (leaf 0x120890))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b468871)) (.fork (leaf 0x1b22844c897) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3a06c0a813)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e21c437851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1822844c821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb0d5a2b2)) (leaf 0x1f23045c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55e64f8157992a055e642815798ea055e631815798b6055e62e815782ae0d7635e8b2c81d7006c075c32f01d70ae4075c34301d70d5c075c34101d70d4c075c02701d703ac1aec32706bb32ac1aecc3b06bb33141aecc5106bb337c1aecc6506bb33041aecc7706bb329c1aecc87192d006e00d835d86a6326200dc01b06bb0d04644401b86ae006e00d8c7886af0d0c1abc35718d10d0e1a1835d8572314a1a1c32f06870d0c620432f856e0cbe1978c26856f307c15bc2b718410c9e1938ccc802b00541aec35306bb0d041aec01b06bb0d5c1aec2b906bb0d0c1aecce106bb338c1aecccd06bb009c1aeccc506bb03ac1aeccab06bb32641aecc8906bb31e41aecc6906bb314c1aecc3f064f30cc193cb6d186903ae66680eb993a03ae5c28c9e804f3334013ccb3004f2e2465a4015804e00561ab8015803600561a980158682005615c8015865e00566648015999600566598015996a0056075801598a60056634801598f200566448015993200566558015995a005664e8015992e0056643801598ee0056632801598a2005600a8327984e0c9e61d8327820e30ca00acc1f002b005461040eb868603ae19780eb987e03ae62080eb986a03ae61380eb81d63082013c327004f0d4c013c341004f006c013c357004f0ae4013c343004f0cbc013c31b004f32bc013ccb1004f3274013cc99004f3224013cc79004f319c013cc69004f316c013cc53004f30fc013cc41004f30cc013cc29004f009c1aecc0b18210d5e15c835786ae315215ccc4905730ae4625432786a60c9e1938c9a86a732341a9c003191d0c9e1a08327864e322a1a0cc7d06830aec63f432780360c9e1938c7a80370d7c00dc357003731ac00dcc6d0037316c00dcc550037312400dc01b18950c9e193834186be31ba193c341064f0c9c62c434186a60d061a08c4686a70d741a9c35318610d761b0835d86ba30721b0cff306c33fc4604435f864e0d7e1ab8c56864f0d04193c32718890d061a98341868230ba1a9c35d06a70d4c60d435d9fe20d767f78c0686af0c9c1abc34318850c9e1a08327864e30b21a0c35306830d0460c43539fde0d4e7f68c0486870c9c1a1c32f18550c9e1a08327864e305a1a0cfed06833fac601432f864e0cbe18d8c14864f3fac193cfe918010c6e7f4831b9fce2ffa18ccfad06332d047d4400b80163a5217fc00b1d250bf60058e9085db002c74742eb80163a32172ce8b00172ce474440098012002e5dc800a85c70024171cbb70015001e0048007976a002a002c005000f2ecc00342df800a0b7e5d8800685b7001416dcbaf000d0b5e00482d7972a002a001c00500072e0400340018002000e5bd800285830004160cb7900050afe00082bf96ee000a15dc00105772dd400142b980020ae65b88002856f000415bcb6900050ac65a182b196762d52157cb41055f2ce45a942ad96760ab65a18b5085572ce4155cb41169d0a9e519800a850f28c40054283945e002a13eca2d0015099e515800a84cb28a40054263944e002a130ca250015097e511800a84bb28840054255940a002a128ca0300150936500800a849727fc005424993f6002a123c9f9001509164fb800a848327b4005423f93d6002a11ec9e9001508de4f3800a846b2794005422f93c6002a116c00b045b277c00442278016089e4ee8008844b002c112c9db0011088e005822393b2002210ac00b042b275c004420f931a001a0f9c98b000d07664c3800683af261400341d39306001a0dcc981000d06b64bf8006835725ec00341a992a6001a0d3c94f000d06964a580068347252400341a1928e001a0cfc943000d067649e8006833724ec00341899272001a0bdc937000d05e6499800682ef001c0bbc92f000905d60038175924e00120b9c909000505c6483800282df1c4c005416d8e22002a0b5c70f0015059e386800a82cb1c2c005415f8e12002a0adc70700150566382800a82a31b94001414f8dc6000a0a5c63d000d051631d8006828318e400341378c66001a091c62f000d04863168006821f189c001410d8c16000a084c607000503f6301800281f717cc00140f18be2000a077c5ef000503ae2f6800281af12ac00440d389520022065c4a7001103262528008818f11dc00440c588e60022061c471001103062378008817f11b400440bd88d6002205dc467001102e622e8008816f116400440b5801202d622a800a81670024059c453001502c600480b188a2002a057c009015f113c00540ad801202b6226800a81570024055c44b001502a62028004814f100400240a587fe0012051c3d9000902761ea8004811b0f4c0024089879e0012042c3cd000902061e4800480ff0f04002407b800a01ee1dd800680f3001403cc3b9000d01de0028077876e001a03ac00500eb0ed4003407387220002038c38b000101be1c4800080c3098c000405f84c2000202dc25f000101560d6800880a706a40044051834e0022027c1a5001101360d1800880970674004404983360022023c177000101160b98000808705c4000403b82de000201bc16d000100d606480048067031c0024031818a0012017c0c1000900ae05f8004805302e4002402581660002010c07b0001007603c8000803701d4000401980e6000200bc0710001005602880008027013c0004011808e0002006c0430001) (ReplayFast.packedGroup 6 0x1112251c4a31e8513be2518f4489db128c7a3441f9ea2107e20f8f5289cf3e5c273c4ed1f31138e5a384e39636138e5a484dd8ad6164a26dcb4709b715ac2cc44698d3a11a60a6846988ea11a616f82aa832f001c234412d832e04b6377812c89af02a415544d589c2135626c82ae89a720bc59a44d18c8a134632c82ac899f286c10242cd859a2cca266cb2f099b1de4266c783099b098c23844cb8a320a52242cb49090b16dc242c4850997138415744c9968e164a0a6c6a5029b053459a44c7966e131e3778880897f12fc5a344c5952a130e2c78b4689832c6c260cb4709832d2425fc56d0b2512f61cf844289772cdc25dc6f509772c9c44044b98d5612de35782ac896b2cbc25ac779096b1e0c25ac263096b291c15843e387da0f8e1f182aa896720dc44444b187e62cf2257c3d1095f2b9c257c247095f284415844ad87d612b61f082aa89572cdc255cb1b0957210c44444a98b2a2d1a253c591168d12963be8b2e89473cfc251c0051e810f6e3a683da89430c2419b449f966e127e0c9832c891f2cbc247c0d304ad121e597848781ae095a242c5b7090b03242dd447d84d60a8223dc26b166911e65768b4488ef2cac23bc0e108ef073401c4475932a11d64ce82ac836b06d423ac1dd041111ce5878b4888e31cf4158446f92e21192236c0df08db1934236c64b08db0574235c08f1655119e575846797ee2b9a232c97508cb25e4232cb3d08c70e9c21f4461810e118603e8b4a88b3001c22cca3f08b1075e5a481d79616075e0eb8b10809307fc024c2010093012422fc0c5055d117630b88f688b7259c22dc95b0559116644f89f488af01ac0ff445581a6143a229c9a30559114617d8451862e0dca227cb37089f064c196444d8bca2caa225caad08972a94225cb330897150c5a444378ada165221ac911167d10c606d8294885f1c74217c715056110a6031842981c20492213c519168d109637a8425965a1096048842581b20572211c56f08472be45a44407965e101e12b84058426101610d82ae88070704201c71f165d10064b9840192e210064b68401824a0ffe0358b3c87df16f45a443db8e9e0f6e10b83db85620f6617182ae87af0fa41ebc3df05550f562dd8b4887a7220459b43d1968a0f4657683d197e62baa1e7cfe51fe90d0e1a18f0a879b0d0c78443cb86863c1a1e4c3431e0903ae0758dce878b03ac6e643c381d6372a1e0c0eb1b910efe0758dc6877b03ac6e24015802a3582082c1051a950eee0828d48877304146a343b7820a35121dac1051a850afe15f8d2487670afc69143b1857e34821d5c2bf1a3d0e8615f8d1c8037006c6894395803634420abc15719e90e4e0ab8cf282ab055465f439182aa32f2072c0e519450e3e0728ca086a70d4c649438d86a632421a0c34119050e2e1a08c808137026c6394097812e31821c4c09718bd0ae615c8c4e870f0ae462642b7856e30921c0c2b718450c6e18d8c1286fb0c6c608437b9fce2ff21bccb410afd0d5659c835486e7222459b404180822caa1b8c2cb16650dae1d3850886d32d141b4c80106cb2a8c5744081887e0206040844286c7137c1b1c4e7055d0d5e06d829a86873c041a1c0011e0503ae6e080eb8582370a00dc157003733e400dc01b01d50cbe16d82ac82af05540abc32f02ad006e197801b8036331a0aac0e502ab0554652432f82aa0cbe1a18ca881cb3274072cc9f01bf037c072cb2d01cb195c072c0e51655055e661815799b2055e66d8157804e32f20aac15502af0d4c64a415582aa055e1a08c8482ab026c0aac32f18e9026e04b809b82ae318a04bcc5b012f3174049c093012f2cb404bc619012f188404bcb2b012f025c59740938126026e04d81559656055630e8b2e802b041400ac0151a99041669f810585ae350200ac015020b006c082c343020b34ec082cd29020b0d84082c155020b3374082ccc5020b331c082ccb3020b329c082c1051939055615f8155802a05560ab8155865e05561a08155868605561a981559a7605561b081559a7a0556692815586be0556688815599ee05560aa835798c60d5e63a835786ae0d8e6428363992a32a21b0cd2b06c334a41b0cb8d19990d7e695835f9a520d7e67f835f972234021abc15706af0cbc1abc34106af0d4c1abcd2b06af34a41abccf706af33e41abcce506af339c1abccd906af330c1abc15506af318c1abcc7506af32141abcc9506af32941abcc9d06af327c1abc15306af1ad4596415599ce055667281559a560556694815598b6055662e815582aa0d5e35b8b2c802b0afc00ac0151a4d0afe68c82bf857e346a00ac01506af0d0c1abc01b06af34541abcd1706af33fc1abcd0106af0d5c1afcca706bf331c1afc0eb06bf33dc1aecce506bb2e3c67340eb81d633721abcd0106af33fc1abcc9d06af2e1c64f401b8686006e00d8cac86870d0c1abc353192d0d0e1a183578682321a1a1c32f06870d5c63b401582ae0052197c157065f0d0c632415782ae0cbe15c8c5082af0cbc0abc2b702af0c6c0abcc3b02af30f40abcc3302af30d40abcc2502af30440abcc0b02af2d846064015802a055e1a1815786ae055e00d815786a6055e1a0815799fa055e075815799ba055e67d815799ce055e672815798ca055e63b8157990e055e64b8157995a055e6638157994e055e6548157993a)) (q (ReplayFast.packedGroup 6 0xaaa0efc0db0d75076e0ef81db83b62d2a367c6cf16891b860f78b328b8f06ec2e3c52103df188c10341e183c207be0f782ae87470e8c2e346df965e1b7e1d786df874e1b7e12986df892e2cf21fac3f107eb0fd42ea46d3881e1b4e36e86d381da1b4a36ec2950dbb0a7c36ec5230dbb09bc15546d381aa1b4e32f86d385561b4e207865c852f035414bc163052f00d414b46d1965e1b460dd82568d9f14642ae46b3965e095a33cc6b3169102f628680bd817a1422320cb2f0c83190412b4497813219e2249c493092f125c367cb450d9f286c59e46c796c60582361cb3f0d8723ec361cbed11f11af61f986bb80d604922eec5dd16551ad618086b585f61ad618186b596921ad659986b395461a0a358cb490d630b2c341449d9432127624e8b448d0f0ae404b4561968a15861fb85608c072cb4301c08f0c051a0e5888b4887e30fc421f468184d6181233fc1bb053919f65a5867d80ba081233dce970cf7228474c4679967e19e60498679811e19d647e867391262caa338c26b053d198e59686638c5e198a335cb2d0cd70f9c335c4990cc70aac331c0d502c519865a385928cbf035432fc0ed0c7510962128b468c0703a42ca449987ba12661f3862e884b2e4c212c9bf084b274c212c263084b09f4212c2a7084b0a1c212c009084b19ac212c663084b2cbc212c65f084b1d14212cb35084b109424cc661166d10965968425965e10964e4842593a2109633284259726109621284999656126624c86038ce21de224cc9cd0933274c24cc86d09330e7c24cc60309331264339c4910ce711fc339c4890ce72d14339c2af0ce72b9c339c5250ce71314339c0db0ce709cc339c1b3052d19c659686718e4619c638d867181b619c60b18671853e19c617385928cc70a9c331c2630cc72724331c9d10cc719ac331c6650cc72e4c331c6630ce32cb4338c0990ce3057406d46638dea198a335c66b0ce32cbc338c66f0ce3024c129466f8e9e19be10e8b348cd7024c335cb930cd71d94335c65f0cd72cb4335c59501b5199e5a4866795462c4a32fc6f50cbf2cdc32fcb930cbf26fc32fc9d30cbf09f432fc2870cbf2cbc32fc7450cbf2cd432fc65f0ccf0cc459b466591f62cfa331cb370cc72e4c19646618662197e180865f860619765868b488cb3165432cc0e91655195e50d850889732cb425cc2db097301fc25cc4b902c51946596865181aa194609e81628c272d1c309c5930c2716a4221460f8c26183a323c58f168d191628686458a1219160648645817a0aba1c2cb3f070b0e0c1c2cb6707091906597864196ca094a31ec83d0c7b210c31ecb350c7b09ac599463b881618ee20982aa8c732ccc31cc7f30c732f3c3f546378e9a18de39e863784ae2cba0c6c889031b22340c6c18d066d18d629286358ab2119a2bec57d0c6b03fc093463381a20a6a318c18702c518be09d862f82860aaa316cb450c5b25c4316c44b15d918ae489862b941a2a32313cb330c4f20dc313c7f90fe5189659a862585e2189601a82f48c4707a4311c1dd055d18863be86218ef2188613e842e8b83164c5a3457d8b8215f6092857d96fa15f230ec26b0539186646a861991be2d32309c3170c2720fc59a41d3967e074e0d581d383a62402190c6ef0b290c3e18783218642184e59b860f908a2cca306cb490c1b206c306c7450c1b202c306cb110c1b2a7c158460b968a182e58b860b95422bc2304c8a50c1322b42bf4607966e181e0c5832c829b05240a6c14d055518160dd829e8c071e3c284460183c618060f38b4a8bff20f4443453b965614ee2f3853b977a177a067c063019f033c09442cb8a760b2e55a8b3284ff2ccc13fc27f059517ce51c82b08be31b7c59645ef8dde17be59685ef811e05722bec0e3055515de2bb857d8afa2d222bbcaf90aef2d1c2bbc577166917b637a84448bd72bbc5a2453b889614ee29d8b448bd31bd459645e59666179616485e58f3a179613f8b348baf2d142ebc9770b3117565738b448b8f246c59f45c1824e17065ad812a85930b24599455f8abe2d12015cb33005700ac2e0c02905910bce1798b348b7b2cbc2dec1bd049d16c60de824e8b5f024c2d7c0910b5f14fc59f45ad8f1e22322d1cb490b472c6c2d1caa30b47210c588437f867a0dfa2d0cb2d0b431b742d0cbbf0db516665a28599942e2b9a2cac15d16590376597824e819b0374066c0cd0555164638c85918f321f521b3c36716791636596858d8dba16365e386de8b130c0419b458594a2161652682b0858f0b1c599458194b6160652e82b08aff1a542bfc69f169915e65a385798a3216522b7c91d0adf24842844563966e158e59485638f1e22022abc4910401154e3c585538f1a2d322a8cb2b0aa3185c2a7c8930bb9153618083328a970e742844549943208022a3cb330a8f0c8416245458e8a20c22a1c4d50a1d14fe597853f948614fe3c787788a6b1264100452f965e14be51d852f8e8a1dea05cc201017302e4297c47f055d0ff64bb83fd87fa2cf2162c2c516650d965a2836596320d92295cb2b0a572d9c295452d8b322d1a295c03d165514a65968529933614a637a86d68a03140479744fb89f63dea28fc5011e61146e2808f328a0b13ec7be4503965a140e4c985038d461b6a280cf2b0a030b7c79644fb9eee13ee1718f7888e31d1423844f98816) (ReplayFast.packedGroup 6 0x1d0415847a583661e960e282ae8a670e7c224408581460216042812a889714cc225c44b16891e8e5a287a392e21e8e4008aec8b9722642e5ca4113e917162e585c58b8a2d323cec06b0f3b01b44634797965e1e5e04c824e8f0f042c3c34795825e1e1e15482088eff14943bfc51915cd050e59681438286058a3bcc2950ef3132c3bcc52515cd1dce1fc877397de1dce24987528ecb037c3b2c6530ecb04943afc06316551d66076829a833f2d240cfc19f0eb30684587475586ae1d5606d8755854a04aa3a9c55d16891d4655185ea8e9f20141964659965a196604986598c3619623a6c5eb0e932a8c5a446ab81261aae04c86d68bc3039c155425384a62cba2ddc145055905fe0ff817f838a0122022c17f008b04ac022c045066d0c0e17d8303860616ee5a485bb966616ee5518b0e82cb0594158449d832610fa231c18b08c50e565a483958ada2cd21bec0d505550dd634d83758d460ab21b6c5e116550c2e185836d90a62cca1b0c36d06c30dd45a5435f8ad616ea197c779165d0c9e48c8327922e142218dc49d03fd0afe59682bf8ca20afe0b18147828e0aaa15ccb2d057303fc15cc0f30573058c15cc14705731aac15cc32f0555041631d8b48812f0afc66a4015802a006e082801b8636006e0aa801b81ca006e1a9801b8682006e04d801b812e006e15c801b856e006e61c801b9866006e00d83279a6e0c9e694832787220c9e0858cb286370c6c193c157064f006c193cd37064f0d8466a431b80360c6e69c831b87660c6e69b831b86be343215fc2bf0637009c18dc39119ad0afe19382bf856e0afe61c82bf85720afe04b82bf81360afe1a082bf86a60afe07282bf804e32e215bc2b7057f0c6c15fc37b057f2fec15fcbf9057f0df415fcc0b057f2d64606401b857e006e00d839587260e56673839599ca0e561ca874999fe1d265c78d008e7f1cfc3a4cb350e931d243a6cb370e9b398c3a6c3031cc11cfe39f874d96921d36731874d90a239823a4ce630e93183c730473f9cc61cfe1878e608e773c8439dc2db1e451cde7b78737800e3dc239acf810e6b124c7bf472f9f0e1cbe0048f888e071c0c397cb350e5f2d1c397cfc90e5f108c7e347039f921c0e2bb8fc68dc71b8c5a346e59f6e1b967dc86e58dca0b2e1658b488dcb1b94381c70316891cae135829a8dbf0abc36fc4d50dbf11fc285463f95d218fe0d388ca8873202430344278c7e0ab2143c4d507dd0576292858e80ff2cb403fc16100ff057403fcb7f00ff10fc03fc44300ff020403fc07f0333029c155403f84c600fe153803f875e00fe1cf803f874e00fe59e803f807e066659581998e0a06663848424807f109c01fc439007f2cbc01fc745007f2cd401fc199007f2d1c01fc27d007f2d1401fc287007f1b7c01fcb33007f168c01fc56d0b2500f601f803d96c600f236fc0090dbf070c36f471388961c4e55183d48333109c0cccb45033309f40ccc28703332cdc0ccc6b503311c3e0f6870f83ca2d2a33ace970ceb225474c418f884e063e5a2818f874e063e59e818f831e19d64bb86758cea1662373cea90dcf3aac373c8b50dcf22a45a646df80c61906104864183fe113e244862288730a1c21ccb470873109c21ccb4508730e9c21ccb3d0873063c21cc977087310e4227c27d089f0024227c641089f19d4227c745089f2cd4227c58f089f164c227c56d089f19e4227cb33089f113c36fc1cd0dbf09ac36fc0e1053d113e5a2844f889e1b7e57386df8926171a33ac5250b1d0cc603181fe831f0cc40c7c2a7031f098c0c7c3af031f0e7c0c7c3a7031f2cf40c7c18f0ceb1c1433acb2b0c81199e07b866781f22d2a198c2a70663098c198c3af06630e7c198c3a706632cf4198c18f06631c14198cb2b06631b9c198c42706632d14198c74506632cd4198c3310ccf1bbc2144497955611e2212c6df1659063e596818f831e10963878425884e10965a28425874e109659e8425873e10961d78425884a125e131849784fa125e1538497850e125e5a38497892e199e33a86678a46199e12c8667888a199e05386678c76199e15586679656199e20b8667813a199e04686678c06199e32e86678cce1c4e597871396661c4e3a28713966a1c4e1358713862e0b2212ccb3d04b32cfc12cc26304b30a9c12cc89304b31c2412cc8fd04b32cbc12cc09304b319bc12cc1bb04b1125e1318497854e125e5968497831e125e06a84978e26125e59a84978e8a125e5978497892e0572389c07b0e2701e4389c0750cc51c4631182008e1f2d1c2c7444f900a113a198c27d06630a1c198c70f166d0b0e59982c3813a0b0e04682c283332cdc0ccc19906611c3e35a83308dbf098c36fc2a70dbf2cbc36fc66f0dbd1c363f88b328e172cd4385c6ab0e171e6c2694709967e1c2644987098c3623f2383c2ab0e0f02342b346cd967e1b3648086cd8d9a23f2376cb350ddb20dc3764641965e19063378640884f2d1c213c4270b1d1c1659f87058c2e1c1644988fc8e073edc381c5331f7119d65968675967e19d60b0867582c619d6049867596c619d2380cfdb1fb91be645686f9914a154a378c13d0de3051c1eb46ed8f22134a373c1990dcf1bdc59b46e59f6e1b962258fb88dc73ebc371c5251f6119e65a486798b4619e633c86e3966e1b8e429833085eb0bd459a46bb806a))) (q (q (ReplayFast.packedGroup 6 0x13b627687e68fbb1f743f3480d8fba3d6a1a1ceeb06851f6e77587da8fdf3ba43ed47eb9d7e3b4a3f4cebd1da51f3e75f8ed48017002c75347bf8f9e3a9a1e1c7bf07851f1e3df87c68f7b1ef43e3473b9bde382228fcdef1c1503ae6d280ea8767369439d4015802a362a1c9c3930765055e0ab851e8a0b1414668409b8136334228dc09b0a351f8e7ec8fdc86f7302c1bd450198161402277c4ef1f25128e25187e28fcf128c7ae47e589463d5a1e2c3c51ea91f8e1e28f588137026c65c40978136025a282c09b0a091c0e7e2870286333e9c18c47e19f4a0c6227dcf6909f51f7e7b384fa89db3c6427647dd9e2e13b21a1ceff06851f6e77e8342879b3bec1e647d99df20f321e5cef707951f5e77a83ca87933bcc1e447d39de20f223e8c7d11d5d03960728e9e8fa3039474d400b9d0e002a3e7ce8500150bfe74182fe8f9b3a0417f42fd9cfe0bf23e5ce7d05f90bb673d82ec8f9339e417642eb8f920baa172ce7505d5039607282e48f93039473b43c39c9e0f0a3e3ce4d07850f0672583c08f8b39241e043bf9c8e0efa3e0ce45077d0ef672083bc876b1f041da43a19c7a0ed2072c0e507411f060728e3e8f7f38943e547bd9c461f2a3ddce210f991ede70f87cc8f6b38743e747af9c361f3a3d6ce190fc91eae70b87e48f531ea43f3438f9c261f9a072c0e5071d1ea670a80e581ca37da3d3cdfb01cb03946f1473f81ca379a075cdbd01d51cee6df80ea871b36ec1c647379b720e321c5cdb707151cd66da838a871336cc1c4472f9b620e221c3c72f070d0e066d6838681cb03941c0472f9b5e03960728d908dcb3654072c0e51af51b8e6bf80e581ca359a369cd6b01cb03946a9468781ca355a1ddcd3507750ee669983b8876f1a1c1db43539a5e0eda072c0e506a51a1e0728d308767343c1d9451f9a1a0eca1d8cd0907610eae28f83aa868334141d540e58682039228fcd0706830d046744155868233b204bc155012d0e461c8809686830d04667451b99a60d061a08cb68a0b0d0465d42b7856e1a1a1e7cfe1079d0dee5fc837a8a032fec1bd43198dca0c6618c86e289f713ec3d544ef89de1cba27dc4fb0f5913be277873489f7140428244ef89de13ea280cf6d0f5d13be7b5873689db13b43da44a389461eda1e2c3c50fad13b628d84ec8947140427743c5878a128a28dc51b1e7914062808f3a878b0f1479c451b8e76146a280c6d30a3d0f161e285008e773c7c3dd46d39e3a1ef21e2cf1b0e750b9673982e487871f143d343c18f8e1efa1dfc7c90f810ef63ef87da876b1f8439f43a18fb20e8671d87dc871f38443f140eb81d61ea21c6c3c50fa10e2e1e187d287130f043f44387877e1faa1c0c7ef070336ac1de43539a5a0ed2072cd030741026e04d80e486830d041c7409b81360d4a1a0c3810719026e04d834087030e2c1c0cc7107030e241c0cc37070d0dee1c0837b86f6303a335c525168d0cd620b86d2831b063419a43dd87ba19aa306c73d0c19172e39085ca8bdf1bfc2f743218dfe0c82318c631165918863108b2e817302e410444af895e2d123b2c80d165d196630f86588c97192c3b2430386020c0a42bc58f168d195e50b86568b5f023c2d745ff8bfe2cda31ac4930c6912ce2598b36878f0b6c1e348558926287204fc093013d00f601e8b2a90a3222459b424f849e2cba295c52b00810bde17b8b3485e30bc459a41af85ae06ba2dbc5b7169120ce4198b348f13221c59b42c185821e223c0c781165d1dee3bd8b2e8efb1df4597484f91162cda425c885166d20ae4158b34905b20b459a455d8aba2d12422cb0b16911fb63f68b3290832ba45a2483f95e22d12418c83116691fd63fa8b328fe71fcc59946d98db22cb2000c001121920d647f8b3e905f23e459f482991962cf22dcc5b916910bbe1778b348b7f16fc5a4482791fa2cfa411c8d11679208600389f48bbf177c595481f84ae2cba40ec24f165d0cd619a8b368acb15945a2446788ce2d1240dcaeb16890cb61968b3686670ccc59b45978b2e2d1a3c1c783165d1b6e36d8b2c8daf1b5c59645e78bce2caa2f1c5e3165505860b08b2c82c7058c596438387062cfa314c2db078d00e601c8b2a85770aec3144819919e2cf240ac8c9167920464668b3c901f231c59e416584fa05921edc22107b51e8613887a18f422cca406c1cd049d202e1cf8508900f03d4403c0d102551ff647b8b3e8aef247454644238aee108e2118b348b7703cc2ddc0ff0555112e16d894082cb09440b242cb88960b2a0bcc6d702f317c40bcc1790b7706e42dd47fb892207fa134c2c104d11fde1cf843e8fe31d143f8ca3b0f090ade15b8c388fdf37446e947eb9ba237523f4cdd11bad1f9e7138e2c8fcb389c71747e39c4e38aa3f0ce511cad1f7e7288e588fbb394472a473f8e7e399a3edc73f1cd11f6639f8e648e771cec79247d79e923d2a39bc7371ee51cd639a8f828e5f1cbc7c547d39ba237623e8cdd11bb51f3e7138e308f9b389c71947cb9c4e38d23e4ce511cb51f1e7288e5c8f8b394472f47c18e7e39aa3dfc73f1cd91ef639d8f268f771cec79447b79e923d323dacf491e9d1ebe39b8f748f5b1cd47c247ab8e5e3e323d4cdd11bb91e9e39f8e6e8e071c0c7e6401b80363572371c6e31f691b963728fbc802b00546bb474b8f1e14223a0c74b0e83) (ReplayFast.packedGroup 6 0xb9c00fc2e9003f04d400fc01f0a1d079604381e583b6079615781e583da07960f28460803f021c00fc8b7003f081400fc057003f007c465c461119706bc465c4e5055d12e63ab84b990c212e643c84b9968a12e605484b98dde12e659684b997a212e637f84b98dfa12e621f84b9810212e646584b9966a12e641884b9905a12e63d884b9827a12e623c84b9855612e655084b891971bbc465cb2d119702a4465c13b0959230e5a288c3898a230e3a588c389261752192cb49064b1bfc192c6ef064b2cb4192cb45064b11bc192c163064b1654192c017064b02a4192c403064b2f44192c423064b2cbc192c487064b17bc192c46b064b2cac192c4c5064b0ba4192c719064b1c94192c5d5064b2cd4192c379064b124c192c3db064b161c192c509064b143c192c325118708e4461c39911871604461c05f118708cc461c0b309e1230645e88c190c2230643c88c18dfe23065a288c188de230620188c197a2230621188c18ad223062b688c19182230e3ab88c39186232e41888cb8f62232e2ea88cb8926081a45ec6ff117b1bbc45ecb2d117b2d1445ec46f117b036445ec595117b024c45ec403117b2f4445ec8bd11972c6c465c8cb119f1c6c467c715119f1c74467cb2b119f17bc467c091119f2cfc467cb45119f1314467c479119f1754467ca9f119f124c467c2b1119f1424467ca3b119f00fc25248cd953e2336507884091972d14465cb1b11971314465c4871197207c465c5d5119721a4465c493040d22f637f88bd8dfa22f637788bd965a22f65a288bd88de22f606c88bd8b2a22f604988bd969222f62b688bd966a22f646088bd8e3622f659588bd8bde22f604888bd967e22f646488bd885e22f645e88cb874e232e1d788cb968a232e59e88cb941e232e5e888cb898a232e40d88cb84aa232e3468814919328ec464c7450949231e59a88c7968a231e43588c78e8a231e21788c5941e2316554881a91872cd4461c62311870784461cb3311871e44461c86b118718e4461c74511872aa421748c18ad2230637f88c18dfa230637788c1965a23065a288c188de230606c88c18806230659788c18bde230659588c1910e230640f88c190d2230643988c1874e23061d788c1967a23062fd88c1901e23062498206917f169428648bd888622f62d2850c91731d14158486b966a21ae211886b910a21aa08ec9ad0559036637780d9965a036608e80d9965e036638d80d981b22caa45bc1db08bd22be064850e915b2d14456c635098522965a288a59476229626288a5885e229650785d491470e9c03f489f966a227e1ed88308ccb029415544218356199220dc41b084310845a5488b8c761112443c81d110f1e5c443c08f110f2cfc443cb2b110f224c443cb3d110f0e9c443c4950a11047637f811d823a221e443888b87f2222e237888b89221b3a443c11d110f1bfc443c46f1689047608e8887968a221e24888869113100c444c46b1113035c3f348878806217229cc5390abd221641b888590860e52441c009110710bc243488184962102106c20d055d211e2b488478ae61ea65a487a9907a2cd208ec403023b1bf408ec6ef023b2cb408ecbd1023b1bfc08ec4c5023b11ac08ec0d7023b04743d4c4910f530fc43d4cb3d0f53211c3d4cb250f53285c3d4caf30f531f9c3d4c6ef0f532cb43d4c6ff0f531bf43d4cb330f532a8c3d4cb490f5315b43d4cb350f531e443d4c8370f531ea4440c1e1040d211e248884790d2081a08ec6fd023b131408ecbd1023b1bfc08ec847023b2c9408ec599023b2cf408ec3a7023b047421f48478dde211e59688478806211e235884781ae211e434884690e71434439c5a50885211e08d82088eeb1dd440e4839908e20e641c839490d71e444184869809a21a6157886988fe21a6062850e88d7207c235c25b08d71c6c23543f1874e0fc242ec11b03fd1f9e31182068fa3244c40747a996661ea631c87a995461ea606a87a981da1ea65a487a98ad61ea23d6c2090f5b2dbc10347a98c761ca61eb84448dcb01ac372c49503fd042607881098212154a130c83504c309843fe46e388aa207a369cec51dbd1a1e7628eda876b3a7475640e581ca3aca1d0ce9d1d650bb61d082ec85cb0ed4172463187420b922e5cdf90f590e3e6fc838e870f0e1c6f24381870237922c5cd7d1b25160e6be8d988a3735546b443539aaa35ba1a0c34106a50bae39480e581ca0bae17583b5876a0ede37283b78dc60ede3698387870e0ede34383b78b1605562c181558a3605560aa83b688cb284c2e543ab8dde18c215bc97108c905560aa83aa81370adc04d47a7856e1f9a04bc2b7012d1cfe15b88688e530adc3e840e5856e0392175c2b705d50ed615b83b48dcb0adc3d446e3856e1e9a369c2b70e7d0e1e15b83868d0f0adc372458b856e1b8a2c1c2b70da5146e15b8686876f0adc1db43ab856e0eaa282c2b70a0913d615b851a82ab0adc0aa44f3856e21721c8c2b7072110ae57e872886530ca42c5435b86520d6a1acc42b06b108e627a8238864b13d427941578b060c9204bc09702ad21a604b8cee90bb025c4344391872221723f3c3910fcd14162828cea8a37146c675409b813633aa434c50519e1217628d8cf08fcf026c678415581360552381c7031fa90c667cf83188fc33e743f044fb89f63e523efc7df1f29)) (q (ReplayFast.packedGroup 6 0x4015cb4500572c94015cb2f0057100c015c46b00571314015c81d00570064015c08f00572cac015c71900571e5c015cb3f00570c94015c48d00570364015c02b02670294099cb45026702bc099c0ad0267108c099c46f02670e9c099c4af0267144c099c66f02671694099c05f02670de4099c233026708e42c3402b8dfa00ae37f802b8dde00ae596802b968a00ae000802b880600ae3cb802b967e00ae597802b80ae00ae40e802b811e00ae595802b864a00ae06c802b814a00ae38c802b88d600ae262802b964a00ae003802b97a200ae211802b8ada00ae174802b85b200ae5a4802b875600ae2c2802b8b4600aa06cc44501b32e9c221402b968a00ae237802b874e00ae23c802b887e00ae040802b859600ae1f3802b80560aaa043c3a7087d01ce3778073965a01ce37f80738d8e0eaa000cb450003015c000c0070003100c000c6ef00032cb4000cbd100031bfc000c42300031224000c46f00031314000c07300031424000c39900030eb4000c3a700032cf4000c08700030364000c8c700032ccc000c1330003063c000c5950003024c000c017000300040f6c86103db1d5c0f6c82d03db04e40f6c601040d063e02b818f8912063e201818f823607fa099c71b02672cac099c6ef02671bfc30140d98dfa036602b80d98912036628480d9874e036659e80d9875e03661d680d98732036628780d98152036637780d9965a036637f80d988de036605780d9815a036600380d98806036621180d9965e036640e80d9910e036640f80d9811e036604180d980be036659580d98e3203662fd80d9901e036650780d98562036621280d990d6036611980d99666036611d80d9865203661bc80d98b4a036622280d9840e036630080d9826612b2043c3ad010f0e64043c6ef010f2cb4043cb45010f1314043c6ff010f11bc043c403010f2f44043c56d010f04fc043c2e9010f04d4043c4c1010f2d24043c81f010f11e4043c71b010f2a8c043cb2b010f2ccc043c601010f018c1024001874e000659e8001873e000659f8001875e00065978001968a000626280018dfe000623780018df600065e880018dd600062118001810e000659a8001919200062178001941e00062ea8001903600064338001954e0006125800184aa00063858001902a000641180018bee00064478001855a00063578001905a00063b080018e86000639c8001969a0006469800188420002043c3a7010f2cf4043c39f010f2cfc043cb2f010f1c54043cb45010f1314043c56d010f1304043cb49010f11e4043c8a5010f2a7c043c4a5010f00fc158407380ae01ce2448073880601ce42e83aa80af100c02bc6fd00af1bbc02bcb2d00af1bfc02bc0d900af058c02bc59500af02a402bc07300af18e402bc18f00af07b402bc71b00af2cac02bc08700af124402bc3e900af0e6402bc4ff00af015c134c511040d015e0438057802e015e2b9805785d2015e16e805783b6015e104805784d2015e02b846087d312441f4c42307d310fc1f4c08107d30fa42f7c6f10bdf18bc2f7c6ed0bdf2ccc2f7c7e70bdf0324289418f8dfa063e37f818f8dde063e596818f81b2063e0b1818f8152063e039818f8c72063e2ca818f8806063e248818f831e17be1cc85ef875a17be0f685ef8e3617be59585ef803e17be10385118806144621185118a2217be44185ef802e17be21185ef8a2217be30085ef8ad217be42385ef966617be2f78b488c73010c31cc1330e5117be59a85ef8dda17be3c885ef8e6617be55885ef827217be30086388a23005c288c1e50a23188c288c1390a231bb4599427d8ad209f6423827d969209f658d837283db01cc0f6c49103db1bbc0f6cb2d03db1bfc0f6c0d903db058c0f6c40303db2cbc0f6c5ef03db22240f6cb2b03db207c0f6cb3303db1c940f6c2e903db21ac0f6c3db1669063e248818f8806063e211818f887e063e040818f87d2063e378818f8c5e063e376818f9666063e3f3818f81921442039c6ff00e71bbc039c6fd00e72cb4039c0d900e71654039c09300e7058c039cbd100e72d14039c1ed00e72c94039c073031f1c6c0c7c78f031f2cac0c7c5ef031f02440c7cb3f031f290c0c7c4a5031f09f40c7c43f031f0e9c0c7c18f0cfb2cf433ec42f0c57285c315c9750c572204315427d8e2a09f65a2827d87f209f613e867d895e131213eca4304fb129413ec8c904fb09f433ecb350cfb126425ccb3d0973285c25cc913151901ce0f6807381b201ce3778073965a01ce37f807382c601ce2ca8073802e01ce2018073965e01ce2f78073811601ce59580738e3201ca192cb3d064b25d4192cb3d064b224c192ca17064b17ec3e841db83b60c9638782ae80e72cbc039cb4500e72c94039c6fd00e72f44039c6ff00e711bc039c4c500e7207c039c48700e71664039c5d500e712bc039c2e900e72cf4039c49300e719bc039c86b00e70e9c039cb3300e7110c039c51300e7188c039c04300e701cc192c05f0cf907b606c81ed968a07b637781ed965a07b637f81ed82c607b62ca81ed802e07b620181ed97a207b621181ed88de07b645e81ed90f207b643081ed918207b65a481ed864a07b638d81ed8eae07b659581ed810e07b625c81ed873207b645681ed803e07b643581ed905a07b659981ed827207b63008206803f005c00fc573003f) (q (ReplayFast.packedGroup 6 0x3e59e800f81d2003e2ca800f8126003e048800f8f06003e59f800f8e7a003e3a3800f896a003e171800f831a003e507800f90fe003e58d800f9036003e13e800f9692003e165800f9552003e599800f8986003e290800f8522003e145800f855e003e311800f858e003e0d7800f86e2003e01b800f801e0ba618e82e98c260ba61cc8460834b008c0d2cb2b034b01cc0d2c0a9034b1bbc0d2c6ff034b2f440d2c6fd034b2cb40d2c001034b2d140d2c4c5034b019c0d2cb35034b180c0d2c46f034b021c0d2c423034b03640d2c8a3034b0e9c0d2c093034b02440d2c43f034b02040d2c783034b2cfc0d2c3e7034b0aac0d2c73d034b12d40d2c13d034b00bc0d2c6ed034b06340d2c867034b2c6c0d2c4d3034b2d240d2c5a9034b167c2f2418d8baa0636123847880471bfc011c6fd00471bbc011cb45004711bc011c08700471314011c06700472cd4011c00100472f44011c64d00471644011c7d500471e84011c79100472ccc011c18d00472cf4011c5fb00470694011c87f00472c6c011c27d00472d24011c4c300470a44011c29300471484011c5950047188c011c093004709fc011c78300471d1c011c2e900472cfc011c893004712d4011c5dd00470b8c011c023065306bc15742e9873e0ba622182e98b4a143213fc09304ff17ec13fc64d04ff2cb413fc60304ff0264134c5dd04d3224c59f41a597a206965a281a58dde069626281a58c9a06962c881a58dfe069623781a58baa069623c81a5848e069650a81a58562069600481a58926069632b81a5873e069628781a5805a2cfa0c6c0d9031b0e9c0c6c50d031b16940c6cb49031b119c0c6c4930a11021e37e80878dde021e5968087968a021e262808780ce021e59a80878002021e5e880878dfe021e2118087965e021e23680878c06021e3ea80879656021e3d080878f32021e3cd80878f22021e1348087964a021e20180878376021e59e808781b2021e13f80879692021e41e80878f2e021e40e8087903e021e0c68087967e021e04580878106021e02d8087810e06962c281a58cba069634181a5834a0ba64d682e988360ba615682e980ba0ba64b582e98636175213fcb3304ff15a413fc65f04ff16a413fc59f04ff0d9c0c7426997a209a65a282698dfa09a63778269965a09a637f826988de09a611d8269967a09a606c8269874e09a61b582698a1a09a624982698b4a09a62338b4884772cac11dcb2f047717ec11dc1bb0477221c11dc421103904fe158813f8b0a09a209acb2d026b1e3c09acb2f026b11b409ac403026b180c09ac7d5026b2cf409ac1bb026b1e4409ac81d026b121c09acb33026b024c09ac7ad026b188c09ac48d026b065c09ac1ff026b0d1c09ac06d0bb9019e5a280678002019e3778067965a019e5e880678dfe019e2b980678ada019e26080679692019e262806784fe019e03381358f1e04d623781358baa04d623c8135918604d62498135859604d65518135874e04d61cc8135875a04d61cf81358a1e04d65998135967a04d659f8135805a04d6595813580e604d61738135827e04d616e8135826a08ee3008370805b2cb4016c64d005b17ec016c61b005b224c016c5dd005b03a4016c595005b00b40bf40678dfa019e3778067965a019e5a28067898a019e26080678aea019e2b680678002019e5e880678dfe019e2118067965e019e23680678c06019e3ea80679656019e13b8067884a019e2018067967a019e033823b837608ee06c823b87ba08ee045823b810608ee04c823b903e08ee21f823b967e08ee174823b85b208ee1cb823b810e08ee1d5823b84760ca607683298652198a212cb2b084b15d4212cb45084b11bc212c345084b1754212cb3d084b124c212c5fb084b202c212cb3f084b019c212c8930843024c2ee43e996560fa62d783e888072d14201c9750b3109fe377827f968a09fe262827f8ada09fe5a4827f898209fe2b9827f800209fe5e8827f8dfe09fe237827f88f209fe165827f954609fe599827f88a209fe13f84039656100e039840385ce0de21f4c32101d10de6599837989860d9e29083598c460dc213fcb3304ff2cb413fc64d04ff1f5413fc26b04ff09fc1acc62306b307141acc52106b3036c1504345874e0d161ee843e86532ccc194c415065318041614269953e1a0a11dcb490477168c11dc7930b0908e62fd854e8467186c29f411d935e0472102c0a30599063e0dd82a082671234099c483055d021e548808794221162033c16100cf0ba41294057903e015e4348206807b0d3c0cb4033888a00ce046856480030004019c05700671454261402b89e200ae1aa802b86b213da000c0570003001c000c40300031bf4000c6ef00032cb4000cbd100031bfc000cb4500030004015cb25005700ac019c71b00671c54019c78f00672cac019c073006702a4019c1330067024c019c09100672cfc019ca430067021c019c08f00671294019cb3500671d14019c42f0067063c019cb3d0067019c019c48d00670d14019c3a7006700f4019c36700670204019c03303db0f9c155418f8c562d12043c56d010f2d24043c585010f12e4043c499010d04ce5a28133964a04ce37e81338dde04ce5e881338dfe04ce03f813388de04ce1d38133898a04ce2cc8b3c80571bfc015cbd100571bf4015c6ef00572cb4015c0570057) (ReplayFast.packedGroup 6 0x7c13ec87f04fb130413ec27d063b2cd418ec4cd063b0b8c18eca0f063b0abc18ec81b063b2aa416ecb33047709b414f401f8122007e59f801f965e007e049801f865e007e261801f8a42007e292801f948e007e0e1801f8efe007e0c6801f8926007e266801f803e2cd20f6c15703db2cf40f6c44303db02040f6c50d03db198c0f6c5a503db2cd40f6cb4903db13340f6cb1b04d1055e1d383de81432854158409f81b2027e1d3809f814a027e21f809f810207b201dcb2d0077035401dc163007700d414d402d8dfe00b637e802d8dde00b6596802d88de00b6000802d97a200b611d802d90f600b643c802d90c200b61b4802d875e00b61d6802d873e00b61d3802d967e00b659e802d912600b62fd802d901e00b618e802d892600b650a802d8a1e00b6064802d898600b6292802d8a4200b623c802d859600b6016803b965e00ee30d803b883600ee0b1803b8b2a00ee00b803b884200ee5a4803b954600ee599803b8c4600ee119803b840e00ee04f803b850a00ee3d2803b814200ee1b8803b89ca00ee0ab803b85ba00ee01d8322884315b4210c4d508432cd4210c2d7084314bc158441b81be106e07485dc805b0e9c016c6ff005b1bbc016cb2d005b11bc016c3af005b2cf4016c5fb005b0e7c016cb3f005b224c016c819005b069c016c4c3005b1484016c0c9005b203c016ca15005b124c016c861005b21e4016c603005b06ec016c41b005b00b4210c0df08430d9c210c1630843109c210c423084315b4210c4d508432cd4210c2d708431abc210c2b1084300fc416441b8642106e40e841b81be106e3b885dc86d311bc1b4c50d06d314241b4c0bd06d321cc1b4c0c906d3124c1b4c48906d31e941b4c2af06d32d241b4c77f06d30da420dcb3306f309b414e423b8dfe08ee377823b965a08ee237823b884608ee20d823b875e08ee1cf823b874e08ee59f823b967a08ee449823b84760de62fd8379901e0de60b183798b2a0de62498379941e0de650a837981260de61bc842190ce108626084219636108659a8421969210862618421899a108629084218a46108601684218a1e108626a842185ae1086158842184b2108641684218d5e108615f842185be0d9a1bcc6ff06f31bbc1bccb2d06f32f441bcc00106f3106c1bcc3a706f32cf41bcc39f06f32cfc1bcc23b06f316541bcc09306f311bc1bcc5fb06f30ebc1bcc89306f3203c1bcca1506f3283c1bcc16306f310841bcc52506f311e41bcc2cb06f310941bcc4cd06f32cd41bcc57306f315b41bcc2dd06f30b9c1bccb4906f32a8c1bc4425874e109637f84258dde1096596842588de10961d78425967a10962fd8425873e109659f8425912610960008425847610960b18425901e10965078425942a10962ca84258126109621084258a42109624984258376109628784258192109621284279692109e55184278b8e2cca212c0c9084b0e7c212cb3f084b15b4212c4d5084b2cd4212c2d7084b0ac4212c7f100ad108614d842185ce108659a8421899a10860dd829488371bfc20dc6fd083711bc20dcbd10837143420dc4430837169420dcb4908372c6c20dc3df08372cf420dc4c308371dfc32b43e9899a2cd21efc4950a110dae5518b3286cf193c213423b912608ee2fd823b81be08ee074823b8bba08ee30d823a868f22141b9432981da1c1a019c3df00650c7659e831d968a0c76507831d90820c7612a881485d32a44174ca1504ff22444104269919a2d1211cc90f169908ce024823396ba081a0d2cb33034b18041634135910a2cca043ca3705610006000808789861462033cf5100cf04747a9402d812600b604c802d811e09a2007c23916550006000800f8dde003e596800f97a2003e37f800f968a003e033800f966a003e262800f801e00b643c802d805a021e3c780878806021e09a8087965e021e59e808788da021e3ea80878522021e29080878f22021e24380878f5a021e3118b32805b003c016c861005b21e4016c6ef005b2cb4016cb45005b1314016c067005b2cd4016c001005b2f44016c6ff005b108c016c46f005b1754016c18d005b00b4043cb2b010f180c043c0e9010f2cbc043c595010f230c043c093010f0244043c3a7010f2cfc043cb3d010f14bc043ca15006f0ac401bc799006f1cf4418402d97a200b6377802d968a00b6262802d801e00b643c802d8dfe00b6237802d8baa00b6249802d800200b601b802d918600b6405802d8a1e00b61d3802d967e00b6064802d805a2cf201bc493006f2cbc01bc509006f0e9c01bcb3d006f09fc01bc1bb1039003e377800f965a003e000800f801e00de1f4803797a200de5a28037801e00de59280378dfa00de3778037898a00de2018037967a00de043803780ce00de59a8037800200de37f8037806e069611981a5967e06961cd81a5887e069603f81a587f206961fa81a5812606960c681a59422133201bc067006f2cd401bc6fd006f1bbc01bcb45006f131401bc001006f2f4401bc64d006f003c01bc591006f1bfc01bcb25006f021c011c40300472cf4011cb4500472cb4011c46f0047228c011c4af0047024c011c09900471fc459f400f810e003e37e800f8dde003e596800f968a003e262800f80ce003e59a800f8002003e5e8800f8dfe003e237800f8046003e595800f80e6003e301800f834a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a8c0d2402d8dfa00b65e8802d801a00b65a2802d964a00b60f6802d8a4a00b6201802d967a00b6377802d8dfe00b6000802d965e00b6301802d965600b6173802d875200b61cb802d85ba00b659f802d81b200b6052802d8a4600b60dd802d884600b60b1802d8b2a00b600b802d808600b618e802d969200b6124802d8efe00b62f5802d88b200b6345802d8d0a00b6551802d805a0a5e59982978d020a5e14f82978dba0a5e59a82978c7a0a5e3d08297882e0a5e41882978cba0a5e0b6858484932d24124cbd104932d14124cb2b04931bec124c6eb04932844124c249052f2ccc14bcaa3052f168c14bc3d1052f295c14bca55052f0a5c2c2431d82c60c76597831d83760c7631d831d806a0a7a173c40305cf2cf4173c3f3087d0b7659682dd81320b761cd807e852f1a2c14bc685052f17140164249892609260dd82498c02081a120c163048306ec120c60304832cac120cb450483057c120c035053d07b659781618dde05865968161800205860dd816181b60a520afcb2d02bf10fc0afc44302bf02040afc07f02bf02940afc2ab02bf02640afc3e702bf0c9459f40338c460b12016cb2b005b0db4016cbc30bcd007e551870c801b0004006c6fd001b1bbc006cb2d001b1bfc006c423001b007c006c00d005b2d14016c519005b0fc4016cb3d005b1244016c1c7005b00ec016c033005b1b3c016c1ed005b0a54016c29d005b00b40afc16102bf0fe40afc3d702bf2cd40afc0df02bf03a40afc3af02bf0e7c0afc09302bf15ac0afc7a102bf2cac0afcb3f02bf2d240afc5fb02bf0b9c0afc89302bf18f40afc23702bf20640afc44d02bf09240afc15f04830ac4120c8550483287c120c42b048315143934139852e2cb2006c01f001b0004006c6ef001b2cb4006c00d0273146409cc1c70273036c14a4073875e01ce1cf807385ce2cfa006c6ff001b1bf4006c6ef001b2cb4006c46f001b007c006c001001b2f44006c1c7001b01cc006c00d027321e409cc36902730ebc09cc39f02732cfc09cc13904830b9c120cb2b048303a43bc4139800204e600f8139838e04e624981398a1e04e60648139898604e6290813990ba06ba006c6ef001b1bfc006cbd1001b0004006c073001b007c006c1c7001b2cb4006c46f001b1bec006c6eb001b108c006c31d001b0ebc006c39f001b2cfc006c00d02732cbc09cc6590273130c09cc5250273148409cc1390483119c120c77f04830b9c120c81b04832d24120c86704831304120cb2b048315a4120c0e90483090416ec2e305bb2aa416ec2dd055d090659f8241966a090612c8241965e090619082418efa0906418824184820c8e0ad82b086432cfc190cb3d06430564190c76106431d0c190c73906430ac4190c8910643203c190c8230643209c190c5f7058305c45a64259965e096651d82598e8a1df2121c15904871d1405041398dfe04e63778139965a04e60008139803e04e60398139863a04e61d78139873e04e60068139967e04e659781398cb204e609c82439656090e07482438926090e26182438a42090e0e382438a1e090e06481af853e06be10381af809e117a09ccb2f02732cfc09ccb3d02731c5c09cc0a10273096409cca3b0ef9003618e800d873e003659f800d873200361d6800d875e0036377800d8dfe00365e8800d80e6003659e800d803e00360e3800d88de003637d800d8dd60036211800d8c060036595800d8bf60036449800d85ce003640c800d89260036287800d81920036190800d89860036292800d8a420036191800d8ec600363bb800d8e2e0036384800d81420036160800d90ce0036260800d9636003659a800d90620036416800d969200363d0800d89aa0036275800d90ba0036596800d82c600362ca800d802e0036121800d827200365a5800d83b600360d7800d801a133a160c26705832364160cb2b058311e4160c1a705830d9c160c44d058303c4160c619058320e4160c2c10653078410343238a420c8e00f8323838e0c8e28783238192015a190c0930ee90c7637e831d80020c765e8831d8dfe0c76221831d8a1a0c762d2831d96920c7658d836880e70e9c039c4950a11007e00f80738dfa01ce37f80738dde01ce5968073968a01ce1f88073967a01ce00080738a3201ce2488073807601ce01980738d9e01ce016807382c201ce1eb8073873e01ce0498073815201ce59f8073875601ce039831d96560c762fd831d9126106a0b0c6ef02c32cb40b0c6ff02c30c840b0c161063b035418ec0ed09ad0b9e59e82e78bf609f6449880e83db2cb40f6c51903db00ec0f6c57503db0f5c0f6c44503db0ca40f6c16303db0b9c14d401f803e07b628c84c2805b10fc016c443005b02941eb401f8dde007e596801f805a007e595801f8dfe007e37e801f8002007e074801f8b2a007e048801f967e007e049801f8c06007e039801f88de007e5e8801f8386007e00f81ed90f207b61b481ed874e07b659e81ed898607b629281ed8a4207b63bf81ed88f207b60c681ed892607b650a81ed8a1e07b606481ed884207b65a481ed95461b820abcaab0559028650780a0803f070c00fcb2d003f03a400fc595003f024400fcb3f003f024c00fc603003f2cbc00fc0a9003f0cbc00fca47003f130c00fc525003f148400fc523003f055c00fcb3d003f07b400fc399003f) (ReplayFast.packedGroup 6 0x1652025cb3500970a7c025c2ef0097012c2f2c23107b30f643a045cf81a60aba2dbc5950b6f2e3c0b445af8c5e0bba2c8c5bb0255161e59985878b76161e16485878a820aaa0a6c6a70299159659f8565922210aa2a7c2a30a9f1e542a7c2070a9f124c3ce454b84de18ca2a2cb2f0a8b023c3b2453f8e362caa0a6c14d0a7f1a7429fc2df055914be0e3852f838614be25c832e88cb001c2324511955217aa27fc5d509ff2f8c41f44f7892a152a198c1c3066113c644b844a89cb01ac272c3e30249135e7a884d793563d4a267c741099f2cd4267c26b05e9040e08182aa898b2cb4262c0df098b0384262c6d70973185459544af88e212be3cf8830894b05341794499873e2cfa21aca9f107d0c2e1858b4887ff1ccc21a401380b2004e09380138026082218dc1bb0637285c18dc3ff063511de249820688db190c236c655055911ae2e7853a88c30234164416b969205ae269816b905a05ae0b5813e81d32d24074c69b01d303a41ba44599aca11660f08d6288a73d44229cf5308a7103c229c4170555113e035844f826607fa21ac72d056110ae44987fc884f0fcc0ef442591261e72074c0e9084b2a842394421968a10864ad860a833f2d240cfc19f0c15106e4ac841b92ca0dd21fac27107eb09ac269436181f20d8607b836186c216ea1f8cb4907e32d141f8caa107e3067c23c43e9965a0fa615683e986ea0fa632185f087cf04ac1f3c3d707bf175c59e43dd812603721ebc12b07af2dac09743d181c20f460e6829e87570dd41d5cb3507570ab41d5c26b07571a74179433d8d4e0cf634e82ac80cb2cac032c065067b0cf41d5c09508ed0e5659a839584e6084e10982f486d31a4c1b4437f8e5e37a21b6c69706db1a845a6433f9d2e0cfe19f8e98843b363c10ec21d1b190da634c8b4c868b037c36b433b83b20ab20b2cb3302cb2cd40b2c86b02cb1e440b2c1650c4d0ce641e83398c7a0ce659a8339862e0dc219ac4d5066b0d8c2d143298676065a11ec23d0ba90c8e19c86288643192436b431d886a2cf2173cb4905cf0c3c2db42dd861e2d22161cb5d05870724388429784120a5e22781fe84932ccc124c575049309ac124c61d04930a7c124c5210493148c124c62304930b34124c371049300a4124c0a30555090624a8b3c83db2cb40f6c3750be107ae59681eb86ea16320e8c6491655069624a81a5874e14220afcc3302bf01b461a415b9f32056e1b18f96827320ec09cc849072903b66b280ed83d6358a074c9a508a5027e29284c280e70b5c2c0403581860aba016c3a700e5008e1648023818e0b32006c37f167d0006000800d8a32130a000c00d00030004011c6fd00471bbc011cb2d00472f44011c6ff00472d14011cb250047008c016c02d006b1e3c01ac1c7006b027c01ac525006b148401ac523006b100c01acb3d006b036401ac03501d32d24074c0ed01d304e4074ca4d01d300ec074cb2b01d303a40adc59502b7024c0adc09102b72cfc0adca4302b71df40adc15902b711bc2574139969204e65968139884604e62d18139966604e609c815b866a197209ccb330273029409cc847027320f409cc63d0273188c09ccb350273198c09cc451058503b620180ed967a03b65a280ed965a03b630180ed965603b61d380ed82be03b606a8240806b2cb401ac63b006b197c01ac163006b00d414f409f8002027e011809f838e027e006809f805a027e5a2809f964a027e37e809f8dde027e596809f8dfe027e211809f8272027e14a809f81d2027e076809f9656027e38b809f8e42027e04f815b9692056e2c2815b8b46056e599815b8c3a056e59a815b853a056e41e815b8f42056e341815b9062056e54f88b8813f2d1404fc63b013f036404fc32502b500b6006802d968a00b6592802d800200b637e802d8dde00b65e8802d8dfe00b6016809f813e069629281a5880606961d38b3c813f1bbc04fc6fd013f1bfc04fc001013f003404fcb45013f2cbc04fcb2d013f180c04fcb2b013f008c04fc1d1013f04e404fcb2f013f074404fc797013f2cfc04fc09f0649056e25e8b3e80ff056c03fc159106100ee38b803b8e421612016cb2f005b180c016cb2b005b2d14016c15f005b00ec016c52505cd008e0068023968a008e59280238dfa008e377802397a2008e37f8023805a008e3c78023804601fe0d2807f967e01fe261807f8a4a01fe201807f967a01fe06c807f873601fe052807f887e01fe03f81ed87f207b61fa81ed87ba07b604981ed831a07b650883e8834b196429f41618c460b1a011c00d004700b4011c78f00472d14011cb2500471bf4011c6ef00472f44011c6ff00470584011c5250047100c011cb3d00470b74011cb3f00471964011ca4300470694011cb3500471e14011c73d0045069600681a58dde069637e81a58dfe06960b081a597a206965a281a5964a069629281a58806069659e81a581b20696052834482cf285c59e404382ce1fb2016c00d005b2d14016cb25005b1bf4016c6ef005b2cb4016cbd1005b1bfc016c423005b2cbc016c603005b06ec016c1ed005b1494016c523005b100c016cb3d005b0364016c0a5005b0b74016cb3f005b0b9c016c397005b0ea4016c02d00870354021c2890087197c021c2ab00872d24021c09d00871054021c08d00872074021c08300870924021c5eb0087)) (q (ReplayFast.packedGroup 6 0x6cc0b7c1c302df13540b7c33502df0d8c0b7c3f102df2ccc0b7c6b502df19740b7cb3502df18340b7c47102df07640b7c83102df05bc0c7c80b167d05be0a2816f855a05be595816f947605be5e4816f913a05be158816f889605be0b7818f88da063e2f1818f8572063e036812e82cb2d140b2c33702cb036c0b2c3fd02cb10040b2c12b02cb077c0b2cb3d02cb215c0b2cbef02cb17040b2c6eb02cb11140b2c52502cb148c0b2c5eb02cb2d240b2c0a502cb16ec1b54045968e011601d804582ca0116022818f8a32130a022c337008b2cbc022c1bb008b207c022c05b008b2074022c083008b022c022c0db008b2d14022c18f008b0ff4022c401008b011431ac1250c6b016431acb4b0c6b111431ac06f0939063e597818f968a063e18d818f8efe215a0b2cb4702cb00ec0b2c32d02cb05940c7c5190985059619b8165965e05960dd8165903e059602d8165903a059604181658116059606d8165968a05960c78165966605961838165847a05960b28635884618d612f86358b2e18d629286358a4218d63bf863588f218d60c68635892618d65518635856218d62878635969218d616b84d482cb2ccc0b2cb2f02cb06ec0b2c81f02cb0c2c0b2c1650c6b0c0431acb350c6b1c6431ac8310c6b0f6c31ac5210c6b122431ac5970c6b169c2874165966605965a28165837605965a481658b460596551816588f2059629281658bee059615081658b2e05961688164860f0ff4183c401060f0114183c125060f0164183c7111695063e5a2818f866e063e597818f8376063e40f818f80b6063e40e818f8116063e06d818f8e2a063e11e818f831e0c1e2118660831f0cdc0c7c2fb031f2cd40c7c4a1031f2d240c7c0db031f2cbc0c7c1bb031f20740c7c08b031f207c0c7c05b031f2d140c7c715031f0c1c0c7c30b031f18d40c7c5f7031f063c370cb9b0dc30a8c370c8310dc3081c370c48907b518d659a8635968a18d65978635837618d640e8635811618d640f863581b618d629286358a4218d631a86e188f21b861ed86e18a121b8628786e188aa1b8616586e195461b8641886e180e21b8631186e184e21b8637082c68e331e8438cc791053d1c5619b8715860e1c561fe871588021c5609587158dc21c461cc849c8e1f024c0b44707966a1bfe23888308dab0ff436ac4010dab0e7c24e430587fa0492048c5eb01232fbc23c403b968e00ee01d8091968a024628c8091968a0246248809187ee1d4a01dc33700772d1c01dc32d0077201401dc7ff00772ccc01dc03b01231464048c3f70ea900ee182803b866e00ee196803b8ffe00ee599803b85f600ee59a803b894200ee5a4803b900a00ee5a3803b90be00ee438803b81b600ee37f803b8daa00ee521803b947200ee520803b967e00ee261803b8b8200ee292803b8a4600ee211803b82d600ee37d803b8b6e00ee049803b812200ee353803b965600ee14f803b80761c1e13887078d061c1e4188707953e11c237fc0db0dff0cb437fc8050dff1ffc37fcb330dff08ec37fcb470dff1bfc383cb3f0e0f1324383c4c30e0f1484383c39f0c8908ee0d9823a8dff036c37fc32d0dff21c437fc85f0dff2d1c37fc7ff0dff2ccc37fc3050dff0cdc37fc2fb0dff2cd437fc4a10dff2d2437fc8050dff291c37fcbc90dff109c37fc8570dff170437fcb3d0dff149437fc5210dff148c37fc4230dff1bec37fc6ff0e0f071c383c6a70e0f283c26646ff853e1bfe15186ff854a1bfe13686ff84de1bfe10386ff82561bfe25686ff88fe1bfe2b882ae8d4f071c353c4cd0d4f0b8c353ca9f0d4f1e94353c83f0d4f15c435346fb8ece1bee0dd86fb90621bee138829e8a8b1d9c2a2c0990a8b16dc4164305866e0c1619683058ffe0c165998305860a15161838545900a151606d8545965e151637885458376151659f8545903a151614f85458a8a1bee04586fb81061bee3ca86fb85461bee15286fb84de1bee59586fb80d61bee02c86fb840e1bee09586fb967a1bee5a586fb89261bee1fe86fb91261bee25686fb8f3a1bee20486fb92221bee48a84428de32cbc378c1bb0f2d1bae2e086eb8b521bae2d386eb888a1bae28686eb8a1e1bae4b686eb97522cf2370cb2f0dc303e4370cb4b0dc3020c370c2530dc300840b4430b861e0c2a11ec22f047900ee528803b8076133236ac4930dab285c36acb3d0dab0f5c36ac06b0d9f0acc10046c787fa1b1e22286c782561b1e05285ba8d4f0ff42c846a58a6e0dc2350c26d05311a5e55488408c1b2d24306cb350c1b20b4306c4d30c1b11c4306ca5d0c19122e30a848b8e360cba240c48b09011a160a0844c82431b5c090c1210db50de659683798c2a0de62d083798dae0de60ec846c84f72cb413dc61504f7194c36b41b7836e0de2109cb35042709ec109467d965a19f630b867c8d033c3c340c3af1e1905b60b685e28cfb11b436b407380e60d8a337c21b05e9198e7558663974a3aa232fce970cbf0d4474c463981a218e614f8639806204aa319c3750db118ae17d83328c4f339c313c6a519c90dfe1de837f9b2e0dfe3d5837f86fe37f2080ccb30203040465a46139db2184e5d58ed68ba314042e8c5d106f5182e0e182948c073a5c301c89b1d31180644c88208903120415745f783760a5201bc037166917be1848b328bcf09c441845e58daa) (q (ReplayFast.packedGroup 6 0x169c1d2cb49074b01cc341423f847e0e960ed82d9968a0b6631a82d9968e0b660ae82d9856e175211fc23f05b3020c5a3423f968e08fe0ae823f8bce08fe196823f968a08fe5a3823f80ba08fe01d823f81b608fe2e0823f866e08fe16c823f861608fe211823f898608fe291823f8a4208fe0ae823f8e9e08fe3ff823f90e208fe599823f894208fe363823f85f608fe11d823f969208fe41f823f8c8a08fe54f823f8df608fe59f823f89ee08fe1d2823f967a08fe138823f847e1c563ce8715825e1c5615986a78b761a9e2b880b884e32cd4138c42304e32d14138c0db04e311c4138c83104e320b4138c2710d4f16dc353c29f0d4f024c35346fb966a1bee47986fb948e1bee51d86fb899a1bee03f82b085b32d1c16cc5c105b3108c16cc15d05b32d1416cc0db05b3017416cc2d90bcf05942ea42d983760b6619b82d986160b6619682d98e9e0b663ff82d9853e0b6659982d984d61bea0edcb4701071464261405d85b20176041805d80ba076e26181db968e076e28c81db968a076e31a81db83b61dfa1edc20707b72dbc10442d981060b6659782d981b60b660dd82d9865a0b6619b82d9903a0b6640f82d9968e0b6618582d981320b660ae82d9967e0b6626182d98b820b6651f82d98a320b6629082d988460b6616c83db968a0f6e59a83db86360f6e1ed85e782de179e40285e78ffe179e14f85e78bce2cca0b7c51902df2d140b7c52302df05bc3bf4679815216ea2a7c83d11190c1e550884081172a8c3d14083965e020e041808b866e022e5a3808b82ba022e261808b8b82022e28c808b968a022e31a808b856e022e3bf808b88f2022e249808b8a1e022e064808b8b4e022e5a4808b9546022e2e38b3281072cbc041c33701072d1c041c4c301071704041c51901071484041c42301072d14041c0830117124c045c22f0117143c045c0c90117169c045cb49011701cc045c6790117171c59940838106022e3788b3e810700ec041cb2f0107036c041cb470107130c041c51901072d14041c33701070cb4041c8f1010723bc041c1bb01071b44041c81d0107016c041c08b0107020c183c3070a9f1dfc2a7c74f0a9f1ffc2a7c29f0a9f2ccc2a7c6e50a9f153c59e44f384de13ca387cb470e1f108c2e046c788021b1a327c06b0c9f0fcc09843918722193e054870e8b9b2d1c2e6c4230b2d091612282b086933a5c1a4c3491d31032e06582ae899f2cbc267c4cd099f133c3c140178b2a005e00b816289e703cc164422b84562cd221cc83711190ea62ad85d4872f04941cbc12f072f02241cbc03105550a1e1438b48872315d41c8c4cd16690cee280833b8b9a0dea194c1c506531234194420b8722082e01384f2838f23ac0e3c8e70bc5048e2f181238246177201dcb47007700ec0e3c519098500ee01d81c7968a071e31a81c7838e082e5a3820b80ba082e196820b866e082e185820b8986082e3bf820b94f2082e2e0820b800222320edcb4503b70c6c597405d8e2201765a2805d92e201764bc805d92ea017659e805d8676017659f805d9486017651b805d947e01765a3805d90ae0176290805d8b82017621f805d888a0176211805d872e01761d4805d965e017619b805d86160176023805d8b52017609f805d85ae01760dd805d903a017640f805d890e0176041805d8266017602d805d83b601765a5805d80ba082a19dc39b087d071e38881c7968e071e21c81c78076071e5a281c78c6a071e15b81c7847a071e19681c78986071e29281c78a42071e3bf81c788f2071e24981c78a12071e28781c7873e071e1d381c7967e071e59e81c78cb2071e2e081c79476071e05081c78846071e06481c785ae071e0bf81c7866a071e15781c780da071e59981c783d2071e10381c78466071e0e3833b96560cee449833b8676193e32785dc86770cdc19dc30b06772d1419dc4a106770bec19dcb4906772cd419dc60d067709a419dcaa1067701cc19dc4710677197419dc14b0675173e1fc87f688731c4421c446f817a11be2e7850c887311bc21ccb2f087300ec21ccb45087310e438acb470e2b215c38ac6610e2b148438ac77f0e2b124c38ac50f0e2b032438ac1bb00ad11be2378711968e1c4628c88568dff0e9c284446f807611be2378b448dc31434370cba90a1d18d6404832c86d7299c15ccacb0d0504fe09f8b48829720b40a5c145106101160a080458296134a01dcb47007700ec022c519098500ee19b803b968e00ee01d8045808a0ae626182b98b820ae629282b98a460ae60b782b98b320ae62138b3c82df2d140b7c0db02df0ff40b7c40102df04ac0b7c1df02df11140b7cb3d02df16a40b7c0a502df285c0b7cb4902df16ec0b7c36b0bd501162618045968e0116022816f88461702022c03b008b2d1c022c0db008b01140b7c16502df14940b7c18d02df11e40b7cb4502df1dfc0b7c52102df08f40b7c33702df0c2c0b7c16f0573063c15ccb490573128415cc30105732ccc15ccb3505731c6437f418f8926063e287818f8616063e551818f80e6063e599818f8d6a063e59a818f88e2063e418818f84e2063e14f818f806e063e004818f8c46081a0b7cb4702df00ec0b7c0db02df01140b7c16502df2d140b7c77f02df124c0b7c50f02df14940b7c18d02df14840b7c23d02df0cdc0b7c30b02df0cb40b7c1c702df) (ReplayFast.packedGroup 6 0x21ce035887383d221ce241820290cf06ec22b43d583860f5242ec3b71655215659b88558dfa20ee59b883b906e1e2241cc3c51ec92036163880d859620fa3fec4930ffb285c28443d5853e0f560318794861f2d24187c30f07a91fd642187888117022c5a247f19bbe1fc60c78de08a4f0714293c5270fe30d2c0cb4089824a0226044812e8eab2ccc3aac26b0ea91fb631e87ed8eaa2cca019c0331665155616585558aaa11e23f2c4930fcb12442ea47df891214223eec4d90a191f460e287d183661f4626a850c8f3f3b043cfc66307691a067718681879a1a063cf8680883310645a547ad90521eb65f688148f4f2cfc3d3c61b0d851ce624481968d031c54340c6810e733c4c39c40439666010e55180438086007a0a3c493028f1244420413d827a051a3d1c4d902fd1e861e687a18e721e86789879f8fae1e7e1e5879f83963b723cdc26f05311e66550879992be11e22e4c40f08e5170e422840f882e103a00fc01f1665103e20785c3823a170e00182aa8aa717242a9c5c30aa5118604e84608f2f2d143cbc3f70ab9117659f845d91261172393c72716891e4e01782aa8f0b0e9c3c2c3f3087d0956126825584aa1a0a3bacb2f0eeb1c7c3bd47718fe61dc60d487f481df203c077c0ef104504fe5a4813f962e04fa0b5c16b0ee32c5c5a443e38b760f8e1f181268ecf0ebc21f476580da049a276c7ef09db3b94276c7d909db3c54276cee109db1f5c276cf1309db13b43b2cedd0ecb1f4c3b2cf110ecb06743b2c4fb0ec33d943b0c41f0789179e2778f9a81eb32cc07ac0f519690ee61dc85e6895f12bc59a47558b760b221a8c35116551d4e6c787538e8e363239ccf150e7313b439cc5ef0e711d3e3a78eaa8e8709d414f473f8e861cfa257c4af05611d3e4598ea88cbf2ccc32fc4d90cbd1d0e20584428e7f12b421f465f89aa197e311865f84da0dc2319cb2d0c6711b43194165830605920c4c65f0313062459547399ec6180a38fc71f0e731c6c39cc75f03fd1cce1fc873392da157a396ca0f08691ca66c787299b1a08c63a3823184622cd227fc4ff16891c9e248855c8e2b3e8438ac4e70fc11c3e17d83368b6716cc28546fb8c76110236ac5790dab16a419b46b584f20aaa343c9c5087d18d63e1829e8ab3192459645038dae140e2ca85f0894711d436d40d3809a034a1dbc503076f2cb41dbc46d076f0fa41dbc9990dad0bae29183c68357124c0d5c5590ba906760d584a282bf06740afc15f05d505560ce815582be0eda075c19d01d7057c0aa4015802a03aa1d9c0150765026e0af809a8a0b057c3d344f582be14121ddc15f09e9082e0af820a86a706741a94097812e0eea309c15f0e7d18360d587dc81cb0674072c15f01c913b60d584ec89f73e3c27d451b833a146a301cf8f0fbd13be7c784ee8bfb06ac40645ef83561f921e2c1ab07890b960af82e5833a0b921c3c15f070f06741c345e7833a35622dec19d1ab5006e00d8d748b2b04dc2cac1b90559147628e85958596165656185608acb17f43fd4545967e151630b856488bf037c22fc6530529112e187844b9692112e421844b907a112e599844b88a22cd201ac0c900690fc60c783f185aa1c1a1d2c525074b108c2544393903a0e4e40f839380320e4e02d8b4a86bb244c1aec9150a110cfe597833f812a16f20edc39f03b5020e0418b4686531d0c194c73916990c9e049859485b30b2c16ccaa307dd09de5a4827795462112069c0d308bd09c628c829c84832444120c241064d0846270821188fe143a106c211041906fe59b81bf83060cb20d8c1b1037f06fc157423f911e112a119c1cb0d0d076e2488508831f09dc0c7c7a11669005600d80159af2005204bc15f012f025c0c7cd01031f33fc0c7c35d031d072e77681cb8c263bba0d5cf3503570fe479b401b803606760ce81ab965606ae6a881ab8396353a0cec19d03572cbc0d5cd5103571c8c6a7419d9a9e06760e08d50831f1cfc1c94189867e06263018b3c82df1484194405d861601765a2805d80ba05be0b2816f968e05be521816f967e05be520816f97ae05be53d816f94d605be264816f85b205be0ae816f898605be387816f8a4605be35a816f81b605be2a2816f82de06263a781898daa06261968189907e06263ff81899666062618481899692062654f827082cb076c0b2c33702cb2d1c0b2c03b02cb17040b2c42302cb130c0b2c52102cb05940c4cb45031318d40c4c15d03130adc0c4c18d031311e40c4c23f031308bc0c4c493031301740c4c30b0313063c0c4c32d0313143c0c4c001031303240c4c5a703132d240c4caa3031301cc0c4cb3303131ad40c4c65d0313188c0c4cb35031306ac0c4c471031322340c4c14b03131dbc0c4c76b031314d40c4c2ad031308cc0c4c06d031306740c4c1890bb9063e185818f968a063e555818f8bde0fc20b2c23f02cb08bc0b2c49302cb01740b2c03b02cb036c0b2cb4702cb05740b2c4c302cb17040b2c51902cb14840b2c52302cb108c0b2cb4502cb0e940b2c33702cb05940c7c50f031f0c2c0c7c479031f06340c7c0c9031f169c0c7c2cb031f2d240c7caa3031f063c2f3c0730bcf2ccc2f3c2850bcf1ad42f3c6230bcf18342f3c2c70bcf1b142f3c0ff057d179604985e4874b108c1d2c493074b2b2c1d2c337074b143c1d2c30b074b)))) (q (q (ReplayFast.packedGroup 6 0x148418bc525062f2ccc18bc3df062f188c18b43df830e0f7e42383df83261e2218bc371062f081c18bc2cb062f124c2f542dd900a0b7646d82dd862e0b7215fc2bf07bf2cf41efc2910dc90d6631183da857f0d6415fc519057f2d1415fc805057f0afc1efc29107bf14841efc52507bf112c1efc97507bf0fe41ef444b968a112e0d5844b8a1e112e103844b8b4e112e064844b9692112e311885287bf0d641efc51907bf2d141efc80507bf0afc1efc29107bf148c1efc29307bf14941efc12b07bf0f7c225cb33089716ec225c2b30897228c225c96d089706ac10343df968a0f7e1ef844b8356112e359844b8a1e112e2d38b4887bf2d141efcbef07bf1bac3a643598a320d665a28359900a0d66291835985260d66292835986b20f7e59e83df8bae0f7e20183df8b320f7e4b683df87ce0f7e45183df8b760f7e1ef8b3286b314641accb4506b320141acc2bf06b30a441acc29306b30d64225c4b708970004225c06b089717fc225c44b111917fe3c785ff890e17fe40f85ff841217fe0ff85ff809a04ca1fec4870b8d0d6628c8359968a0d66402835985220d665a2835987fa0d665b58359835607fa15fc519057f2d1415fc805057f148c15fc293057f149415fc5ff057f0afc1acc3590e170f9c385c5bb0e172ccc385c3df0e172cf4385c3f3096f01ac09243df88460f7e5a283df900a0f7e2eb83df8b320f7e4b683df942e0f7e22283df8bd60f7e04e83df95460f7e15583df96920f7e00183df805e0f7e2b683df88b60f7e0b183df966a0f7e35186ec86b322b41acc0a506b302a41acc8e306b3058c1acc6f506b3228c1acc0d907bd0afe2ff82bf8a320afe5a282bf900a0afe14582bf8a460afe14982bf8a420afe29282bf857e0d66599835991d20d6636383598b760d6623c83598ae20d661658358857f149415fc519057f0a4c15fc523057f0a4415fcb45057f201415fc521057f221415fc8e3057f0afc25bc5d5096f06ac25bc18d096f1acc25bc50f096f1b9425bcb49096f136425bcb3d096f15b425bc057096f285425bcb35096f11c443542bf910a0afe21182bf968a0afe40282bf91d60afe2b682bf966a0afe37682bf857e12de37a84b792ca12de4ac84b782c612de38584b6857f0ff415fc785057f238415fcb3d057f0afc476c96711db256c1ba48eb968a23ae5a488eb954623ae2f588eb88e623ae5f788eb937223ae3c28b3c91d304ac474c2c911d30ff42aa45ff8a3217fe5a285ff900a17fe14585ff8a4617fe29285ff800217fe47185ff910a17fe45685ff856e17fa473c39b087d238e19b87888bff11e42ffc2cb0bfd2386209844490a72ccc359cb450d672a8c359cb1b08f117fe59985ff8b760b22069c6b301a7034c287432b80c6049218bc32b062f061c18bc805062f2c6c18bc5ff062f236c18bcb35062f214c18bc3171665237e32988df80c62caa46ec95b11bb258446ec95f11bb077c59e48db830e236e19587888ab3024c2acc0990ab3156436b48d98ffe2366555884091af0fe446bc185087d1eb63d68b3c91ab18ec22244b38ffe12ca469c44311a710fc469c3eb0c7520a61018239855204ba087cb3d021f224c087c829021f208c087c10f047317d411c48d187fa04aa467c61f0dad037659780dd8132037224dcb450937126c2af475980d604a2046c4d5011b0a1c046c08d0b710df6135837d8e560df63ac837c8ccb023433248cd910e2cfa465c623119707843f948c9892207fa463c4750dad230e2b487a4918320dc59942f785ea0bde05482f6917b031c10348b99d8622e63318ec0881b12441984409881a10262048b4a916f186c2ee402980da00a63b28029916e00a601481248cb32cbc32cc659065d22de03688b78eca22de09288b7814617822eec06b0bbb177459e48b3819205fa33bc6771167039c459c0d1116716ec459c4ad024d22b62b588ad8aea1ea2357c2a10d5f0824357c1ff0d5f0304357c04f055d19de0928677825e19de07984ac8bbb01b42eec0630bbb19cc2ee465196661946596865181b619460b18651966a194637686518e16194635786518ca219de1568677895a19de5558677825619de33b870c84cb099423948a580c62296339879c87db0fb4452c0e706451c8e59a872388e21c8e1ba872390661c8e5f4882a8def053437bc2fb05ed0c9e30a83268c7f082431fc3db0c7f081c31fcb3d0c7f124c31fc96d084916f65a385bd874a16f625484ef8ada1c1a18cc66b10ad0226097808981121e4a0eac4ef0631006e00d8d88812f025c2de41958e46065659581d4830f061c0cacb2d032b1bdc0cac195166d09264ad863e83cb15cc124407d80fa07921b5cadd06d514be0dd852e8673210c19c417982f22cb2443c063110d22064408b2c89ef1e3c27b454d8a9a2cda3ccc7991689131606d84c48917122c59743dd8c2a0f72084c171021106ae33581aa91471704451c0a50889227659a889d860222762b682f491332cac44cc6170bb9021e51f80868f3f3b1c3cfcec90f3f1e7c761488987ee22261fc8466910f01b4443c06b110f154459e41a1834217aa3b8cb330ee320dc3b848838b72220e5cf85be8ee31e443b846819d6a1a0675886819d961a0676386819dce1a02440c6531103185c36b4675831219d633a8b3e90f70dd443dc1eb10f71b6c43dc99509a1) (ReplayFast.packedGroup 6 0xd94292cb350a4b2134292c4730a4b0cb4292c3a50d650d965a283658a4a0d9617d83658ffe0d9642188e2848b2d14122cb49048b272c122c193048b0d94122c7ff0659010e24980438086091659e856e80872d14021cb4900872a8c021c6ed008726f4021c9cf0087064c021c6bd0087193c021c08b00872004021c669008708d4021cb4700871c94021cb3500872134021c47300872114021c043048b2bd41224725937a1c964e78725874a1c965a4872595461c96181872588e61c9642183328ddb036c376c0df0ddb2744376c9c50ddb1314376c6d70ddb024c376c4c30ddb0a3440e46cf965e1b3e0dd881c8d672d14359c7ff0d65070659981c18b7600ca0cac1c1032b0654597468b80d61a2e03687ac8c9b2cb4326c6d70c9b1d342c64427830a109a315cb2f0c571da4315c7570c571dac3ba460b942e182e0358b3c8a7f1e3c19643ed8a460fb2234c0e10c1508a641e85ac829316340a4c6d70293052423440718a1e01c6284807180e208a60618229969608a611482ae8a4b18ac59b449b915e17021fdcb4507f70fec24d44ef82221b3a1bfcb3506ff38dc1bfc75306fd0e76596839d9336233a006c39d001910ce2ba85c085df15d417940f785de03de07b832c863f108c18fc56d09a50c1621184ee85df03dc177c193166d0ba62b885c0857f2c5c3a8429385f60a4e18082938e922cca127c093049f187c127428b830e0a2e345828b80da0c120becb2d02fb1dc443d4169966a05a60a682ee81ef170407bc51901ef2d1407bc2bf01ef2c6c07bcb4901ef1e4c07bc0f702d32cb40b4cb2502d30a2c0b4c29102d3148c0b4c29302d314840b4c52502d305a40becb3d02fb0e9c0bec4950a1105a62b68169966a05a62b48169884605a6402816982d205f6442817d8dda05f63c8817d8d3605f6351817d88b605f60be82e984120ba60f082e98c460ba63b882e986ea0ba626882e9847e0ba63ea82e9967e0ba639282e9873e0ba629582e98a1a0ba602884d4847f11d411f417d884605f646f817d8faa05f6392817d80c62caa0b4c56902d32ccc0b4c62302d316ec3d940f78a3203de5a280f7857e03de59380f7963603de5a480f7851603de29180f7852603de29080f78a4a03de21980f7900e03de29f80f782d203de0be80f7883a03de06c80f7897a03de59e80f7967e03de2e080f7898203de17480f7966603de18f80f78c4603de07b82cc85d32cd4174cb4505d32014174c64d05d3196c174c86b05d31d14174c47105d310bc174ca4705d114fe28c853f968a14fe15f853f963614fe5a4853f964a14fe1cc853f89d214320b4c51902d32d140b4c2bf02d305a426042dd80da0b7603182dd91be0b7659582dd8e3615420b4c29102d314640b4cb4502d30afc0b4c16905bb082416ec52305bb0a2c16ecb1b05bb2d2416ecb2705bb0b7429fcb330a7f1ecc29fc1850a7f044429f47b396661ece16687b3973e0b1a16ec29105bb146416ecb4505bb0afc16ec16905bb082416ec52105bb193416ec2dd0f6701ac59e464d963619365a4864d964a1936403864d965e1936330864d8da21936435864d8422085e10b82ae85bb149416ec51905bb2d1416ec80505bb0a4c16ec52305bb0a4416ec2bf05bb10cc16ec65b05bb2c9416ec16905bb082416ecb3505bb1e4416ec83705bb2c9c16ecb1b05bb2d2416ec64d05bb0b743d9ca470f6717043d9c4230e0d196e4628b448c9b2cfc326c39f0c9b1704326c50d0c9b1694326c4430c9b047c22342dd966a0b7629282dd8a320b7616e864d8c9a196e43586608c9b1d1432642dd8f220b765a282dd900a0b763e182dc8c9b1494326c2930c9b148c326c2910c9b1464326cb450c9b0afc326c4330c9b2014326c2e90c9b1ecc59e42e98e7a0ba65a282e981420ba6174864d90361936554847082d314640b4cb4502d30afc0b4c52102d30a4c0b4c52302d319340b4cb1b02d32d240b4cb2702d3201c0b4c62302d32ccc0b4c18502d305a432dc5b70cb7194432dc62f0cb71bb432dc4230b81193628c864d968a193615f864d963619365a4864d900e1936290864d8c461936292864d80fa1936595864c8ca30f84470464d9666193658d864d96921936402864d8f2619362e0864d89821936211864d910a193659a864d8f221936392864d8faa1936329864d8c9a194632d8651830a1942392c71b0e4b1c94429cb2f10a7227c36848078ad217023d9c4950f6701ac0ff4017802e2d2a219cb2708672c6c219cb4908672b1c219c3f908672344219c40b086718ec219c4330f672cf43d9c3a70f67061421f443391a210ce1fc8433900a10ce4ba843391ae10ce2258433873e10ce21987b3967e1ece09287b382561ece40387b38c961ece2dd87b3910e1ece59987b38f66214e429870c91a30fe4468c1850889112e0c2844b889604aa017c02f05e5214e44285c08f2715ac2e0474d933a0dd2385ca4705d1098e197826384c61e0a375c1870dd7064c1e946e388fe081a15fc2bf0b2517fe34788d08a7f13e42dd44b78dc6015a048c0911689112e0b1844b862e11121efc3a707bf0fcc21f4317814e0c5e04e879285bb1f5416ec0630a7d0afe28c82bf968a0afe40282bf857e0b760c382dd85ba0c5e442831783261e2216ec51905bb2d1416ec80505bb0afc16ec2dd062f0a2c18bc291062f)) (q (ReplayFast.packedGroup 6 0x20141e9485390a618c2047c08f037919be2b9866e837b2cbc0dec1bd10391a1e0318686915f061c457c1830f1114fe29f8b4489cb0f5c272c0f309c90b1616288af973a0b1a44fcaa301210b0e03182c281f3016407cc0f9025d18ae3b6862a90f72d1c43dc4c301ed21ae13787b290a70e041c7484d8c460822194c329165d206e286881b8b4a14b23ebc7d70dd91fc61a0851a8fc72d143f1c4910f2d1f860c387e18dfa0cb22b1c563166d153e37e854e8ac71bf42b1434f869e00e2194c47106510b0e0da82c3852e0b0e05c82c383f20b0a2a7cb210a9d0bc617887e180a60bca3e9cb010e0d1e7e3cf87808e3b108c29645b1965e16c604785b08e171c7438547c387421f0e76687c383120d26773834986860d223dfcbeb109d1e7e5e487828b6316c4597472f8fa61dc21b2c3650e0114963e58724883b2cf420ecec1083b1b9c20ececb0a49106620e84188bcf1cbc3d045318a62157a2abc7c90ee913b65d085be89cf081c273cb5d0aad0fb6047881c83ab07541f6c4e70bcd0dfe3f8837e831306243cf43b987da0ee2032c06509d9057e3f8815f87da057e0c4815e82ab1fc40aac3ed02a903ae1f680ea86830fb41a0400b8312002a1dac18907691836032860c81cb1fc4072c3ed01c90e860c483a08bfb01942fe42e58fe20b961f682e48e7706243df438787da0e1e3f8838687031fc41c04015802a1cee3f8873a8a3f1fc428fc0150a3d1e863f88de88eeb0624750477180ca3c4200dc01b1b3d025e04b8d728ea3006c6d0474d8fe237aa3a4c7f11bd91c960c48ea28e2b062475246ed80ca3c4a36ac0651e291b3e04b8d708d0f06f40ff4347868e2cda2f0c0d10bc119ee390867b8e2e0ac233ac39f0fb919a659786698376101a331c4910a1d17fe32285c08be7061c2ff45b384d615e606d829e8a93182c2a4435784d60d5a2b7ca410be515864b6883e840b08141b8453f92da166219dc0150677025c19dc01b0677062419dc3ed06771fc419dcd9f06771cdc19dcded0677381419dc61306770ec419dc3b9067735cc19dcd850677366c19dc735067737ac19dce0106771eec19dc7c506771f3419dcea5067735b419dcd810677365c19dc72f067737a419dcdfd06771ed419dc7c106771f2c19dcea306770ccc19dc73b06771f1c19dc00b06771fac19dcb2b0677026c19dc3410677146c19dc58b06770e0419dc5cb06770ef419dc7c906773a8419dceb706773b2c19dcee706770d0c19dc34906773b1c19dceb106770e8419dc6e7067718c419dc33b02a9149675885259d8e0d26032834881332cbc04cc09904a50ece1d7868686933b8c3d0413b966a04ee13a813b966a04ee09d82f286532cbc194c4cd06532f243c0421d88e208764588328802b006c00ac3b3002b087400acb35002b00541a4c7531b51087600d821d8766087600a821d843a369a00dc097003735e400d41898cea062659e818983120d261a48b3e8767367c1d9451d8c76036204bc09707db34ac1f6c1871a510d2633d834986922caa1d1c3af101d0d9638a870286a30a0c1a8c2670d050cce75d83339d9e0cce76883339d820cce3318eb4862f226c1a8415b890e165a0acc61502b31c841974131816a04c605681318fc604c6381813182b61f8204fc32f013f05643be40659e1e01961d78f0c8087064c021c04300cb027c032c06502630fcc098cb3d02632d14098c9cb0263273c098c3650263130c098c1ab0add019604f8065968a01960218065939601964e78065832601961b2806580ca04c61d78131832604c65a28131889204c6098831789520c5e0d583178b660cda098c19302631124098c5a9066d01960c980658dda01960218065813e01965a28065968e01961b28065939601964e7806593a201964e28065923a01961d18065922e019659e8065967e01961f680658892019631d8065866601960328131966604c6184813181e604c6137813080cb2d1c032c3ed00cb18ec032c19300cb1af4032c64f00cb0c5c032c03100cb019428ec53f0a3b16b428ec4390a3b0c2c28ec88505e5019659780658d9e01962ac80648667064c199c3a306671124199c04306670ccc28ec5a90b810d9619683658ffe0d962508b32863b070c10442a185420bbe07b829e813f027c177c3a305df0fdc177c04305df064c177c6d50891027e1d7809f89221422021c043013f2d1c04fc09f05df108c2bc409f8086027e4e7809f937a027e04f82ef968e0bbe28c82ef87ee0bbe4e582ef88e60bbe16582ef8a3a0bbe2b382ef8ac20bbe56887e4813f064c04fc30b066d010e5a380438086027e599809f8326027e387809e82630b24098c13105df0b2c177c60b108109162dd8245862e0bba04fcb35013f127c04fc245013f010c04fcb33013f2d1404fc6ed013f272c04fc9cf013f064c04fc31d013f175404f431d90120c76402831d84760c7635e831d967a0c761d7831d92220c7648e831d967e0c76405831d89120c7632284c8848b2d14122cb49048b1bb4122c9bd048b273c122c193048b124c122c49f048b20f4122c245063b202418ecacb063b211418ec6bd063b29b418ec80b063909162498245939e09164e88245911a09165428245875e1422021cb4500872d24021c9bd0087272c021c9cf00872744021c19300872a8c021c2450087010c1b2cb4706cb) (q (ReplayFast.packedGroup 6 0x58c0b0c5c102c3148c0b0c28502c322bc0b0c0a902c303240b0c03502c316ec0b044e5811e13960dd84e5965e13960e184e59656139606d84e5830e139619384e58dea13960ca84e5896613963c184e584c6139639e84e58ade1396272867982c619e605485c08adf2d1c2b7c0db0adf130c2b7c0830adf19ac2b7c5230adf0a142b744dd968e137604784dd830e137637a84dd884a137606d84dd838a137611d84dd89aa137626e867990da18fe287863f8356130a26ecb4709bb023c26ec1bb09bb2cbc26ec1c309bb2cac26ec0db09bb061c26ec32709bb065426ec4b309bb1e0c26ec26309bb1cf426ec4c309bb19ac26ec51909bb148c26ec28509bb15bc26ec4dd09c915be0c3856f8dea15be59e856f814215be467856f82c615be33c85c0884b06ec212cb2f084b070c212cb2b084b036c212c327084b0654212c78f084b12cc212c783084b0cbc212c73d084b130c212c163084b15bc212c5c1084b19ac212c519084b148c212c285084b02a4212ca0b084b16ec467408f830a023e0478425884a18fe5a3863f81b618fe14f863f831e18fe218863f8a4218fe335863f8ce218fe265863f847618fe11c863f8d5a18fe595863f967a18fe31f874d907a1d3612f874d90961d363a68751884617023a6c8310e9b1c1c3a6c75b0e9b1d5c300463f969218fe403863f855e18fe311863f88fe081a212cb47084b061c212c6f5084b036c212c29f084b09bc212c431084b148c212c0db084b058c212c5c1084b02a43ed41c18ad207062b581c0811f2d1c047c431011f1484047c0db011f08ec047c08f084b0734212c81f084b1bc4212cb2b084b11bc212cb3f084b0ebc212c5c1084b121c212c6230c7d03765a380dc811f2d1c047c431011f1484047c6f1011f023c212cb3f084b2cac212c917084b18fc212c623084b121c2e0427d80c609f206ec0db01bb2cbc06ec1bb01bb0a7c06ec1cf01bb08ec06ec5b101bb1b4406ec6e501bb0374212cb2b084b11bc212c4b7084b1e54212cb3d084b2cfc212c3af084b124c21243a196660e86079886a83130e840c446a183661a823a4c6fd0e9320243c4473796661cde26c873789aa1cde27087378f4a1cd63118735909a1cd6136873582161eca392c18f0e0d087610e8725914e11c238ac0db053d15de59e8577941a15da376c75d1065180e0d98603853e180e027820686cb0d945a444ed83060cda242cb49090b1354242c4ed09090f261e583c98c060f267b183c9833a08ce397823384660f22306c301066d17f641c85fc89f7183427d45fd8bfa13ea301c60d0c050f261e48770871b1d441c6401b80361cd236ac7510e69025e04b8d868d9f025c6c243538d9e36121a0c34106a50bb61768774879b0f3436a43cb87961bb217fc2ff0e290bf617e8724871b0e343a447358e6e1d221c5c38b0e99115639a874c827b2cb409ec13d02c501c622a80708b7b19ac2de4245848a2cd2225c44b1659235e3c7881c82930524596424984922d12047c08f165d14f629e8b32847f05d411f408d811a2d22114cb1f04510eee05783ba896712cc59b483b90762cda298c53116891e4e3c98b46913f23645a242c5858a2cca441c8831691214e30788da8fb712b42c842219b1e08861108d8c8fb32d1c3ecc521094d1e867a887a1881e3d4a199cecf06670ccc76143898eba0e26110881e84ef0e243d0426596920996551826584ca09da3e6c40f08891f263ec86d48edf1f3438a46a5835a11ca1a4cec7069117462e88b2a89eb2ccc27ac62309eb1a9415743bb816a1dba013c4f5004f009c1dd476f83660d62396c5730c45153e3c7854e8bcb180459e403b965e00ee01d85e597ae179652085e58bca133221acb45086b282c21a434383660d0e139829e83971f6c0e5c3430397072c77245a38ede168e3b585a39656168e2a9853a88d711ac595425f8e5a2d1212ec25d04bf097c2d1423981b608e60e1823980c608e61048239847215e23c0cb2f0f031df43c0cbc10f011aa633d84cc863b018c18e45778aee2cf2183cb45060f257c183451b837610c20e7c1cf0a37148414a43ed86820fb63e483ed8a360fb63ba83ed8b160fb675b86a8839b2cbc0e6c1cd07d9029e053816289e713cc5994829892620a63058828877306ec1dcc20107730aa414f43b187620ee234bcb450d2f283c34b4577923a15de2bb8853849a20564118815977a2052300ca150c011f2e5a287cb8ffe227a29ec1c50a7b1e9429ec6230a7b14f41b846ad8af21ab624a86ad80d620a2354c8530f85107659e841d9c6e1076367841d9b0a10763a8841d966a10763a9841d9b3610761c6841d8e921076702841d8f6e10763e2841d8f9a107638a841d8a0a10761d8841d877210766b6841d9b0210766cb841d871610763a6841d9c0210763d7841d8f8210763e5841d8e4a1076199841d802a10763de841d8e761076760841d8fd610761bf841d8f9210763ba841d9d6e10763e1841d9d961076318841d9dce10761c7841d868610761c0841d8b16107628d841d8682107604d841d99ce1076672841d8d5a1076354841c915f210c457cb45115f1ffc457c29b115f19ac457c6b3115f22bc20048cf8256233e09788cf87f2233e0fb880c918b0014236427d84fa2caa41dc7ff107509f6035827d80da09f6305827d84fa2cf2458cb371163) (ReplayFast.packedGroup 6 0x1c603885ae82672d1c099c01702672cd4099c35702671464099c66b026709ac099c0db02670d0c099c7ff026722bc099c7e501bb150c5a440a9802e02a659a80a9968e02a605480dd8a3203761ab80dd966603763ff80dd868e165a054c03b01532d1c054c0db0153005c054cb3501531004054c04901530714054c3430153012c054cb3301531ffc054c4ab01530dcc054c4bb01530d1c054c60f0153050c054c08d015304ec054c2ab0153148c2cb404b8376012e597804b81b6012e0e1804b9656012e193804b832a012e197804b8f06012e0e2804b966a012e1a1804b84d6012e1ab804b8cd6012e291804b811e012e097804b83fa012e0fb804b8a1e012e26a804b9692012e359804b919e012e162804b845e012e042804b806a012e317804a811f10cc2dd404981b601260e28049898601262e080498106012633580498a46012614280498ada01262ba80498ae601265a480498d66012659980498b76012631180498a92233a01dc0db0077100401dcb470077005c01dcb3500770d0c01dc4cb007710c401dc29f007719c401dc66b0077148401dcb3300771ffc01dc6b3007711e401dcb4900770b2c01dc56d00770a1c01dc60f00770b4c01dc78900771bd40b14017802e00ee59b803b83060cb200bc0db002f2d1c00bc0170077060c01dc4010077012401dc1950077070c01dc1bb007706cc01dc1c500772cac01dcb2f00770c9c01dc08f00772ccc01dc03b01530594054c32f0111023e5a3808f8092023e0dd808f965e023e00b808f8306023e06d808f8386023e595808f864e023e0ca808f8802023e01d808f82ca023e19b808f865e023e3bd808f90e2023e39e808f8e8a023e42b808f8cd6023e28c808f81b6023e2ea808f8fca023e050808f967a023e0ef808f89de0f5a01dc1bb00772cbc01dc1830077036c01dc1c300772cac01dc3270077065401dc78f00770cbc01dc4c3007700ec047c083011f19ac047c435011f0634047c05d011f2d24047c7ff09b901265a3804981b6012614f8049831e012621880498a42012633580498996012600b80498306012620080498152012659980498ffe012641b80498d66012627f8049835601260c6804996920126024808f811e0376301856e8153005c054c0dd015302a4099cb47026710c4099c66b0267036c099c29f0267132c099c18302671004099c16502670cdc099c4a10267183c099c2a502672d24099c12f02670f5c099c06302672cf4099cb2b0267097c099c5c10267108c099c3f102671c8430040dd802e037605480dd968e037606d80dd8ce2037614f80dd831e037621880dd8cd6037626580dd8306037620080dd905203763bc80dd8b82037642f80dd8846037641880dd8c6e03763a280dd89da037625080dd8f2a03761ea80dd80ba037609f80dd80d6037659580dd8e421792054c0db01530a7c054c18301531004054c0dd01531bc4054c79501532cfc054c24104f9023e508808f860a1702024cb2f00930c6c024c81f0093014c030401781b6005e5a38017802e01261fc8049880201264b68049830e012659e8049907601263ac80499666012611d80498092023e0e2808f80d6023e261808f8b82023e291808f8b76023e2b8808f8c46023e09982008093036c024c83b00932ccc024c06b00930a7c024c2a90411005e5a380178092005e59980178ffe005e41d8017906e005e1b98017830e005e37a8017802e023e0dd808f8366023e0e2808f965e02263c780898ffe02260308089969202265518089828e02262878089866a02262e680898cd6022628c847880c31354030c21100c3143c030c2af00c306ac030c5690b2d005e41b80178ffe005e06d80178996005e21880178e32005e3bc80178cd6005e29080178356005e23c8017831a005e3598017840e005e0ff80178c06005e16580179692005e008801780d6005e03480178c16005e59e8017896e005e50a801789aa005e18280178a16005e16c80178b7e005e0308017808e005e03780168093023c024c1bb00932cbc024c425009320ec024c4e500931e3c024c1c500932d1c024c0db009308ec024c56f00932d24024c83d00931e24024c185009306ec024cb2f00931e3c024c1c500930224024cb3d009301ac024c49500931b84024c49b009102265a3808983760226597808983860226595808981b602261938089847602260e280898f1e02262b780899692022641e8089832a02262618089810602262e080898cd602262918089850a022621180898c8a022612f8089811202a60b080a98a1e02a61b180a98cba02a60fc80a9935202a20fccb2f03f31dec0fcc60108e10586249816183fa05860fc81618d4e233a054c3af01532d24054cb2b01530d8c054c0c9015313f4054c68301531974054c04901532b2c054caa10153268c054c9a701531e74054c46d0153225c054c5a3055902265a380898986022629180898b8202260dd8089965e02263c7808981b602260b0808982c602262878089815202260fe80888adf08442b7c807055d139642584e5907a139630784e59692139226ec4dd098513965a384e5898613762e084dd850a13762b4853c884b023c212cb47084b061c212c6f5084b109426ec4dd09cb2d24272c4e50adf21b42b7c63f02c307140b0cb4702c3036c0b0c23b02c3130c0b0c08302c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cac0c5c471031701dc0c5c18b045f2d24117c63d045f2a84117c833045f04f4117c6c1045f0dd4117c6c509e1062e5a3818b8ad619820b3cb250b31058e59f8163967a058e38481639126058e13381639046058e126867a81ab03540b1cb3702c7062c19640d5968e035629180d58a42035640480d58ffe035659980d581b603560c280d58af2035613780d58fb603560a980d58ae21702047c185011f130c047c32d011f2cbc047c1bb011f005c047c08f01ab10fc06ac44301ab03540b1c16302cf195c0b3c3f31679058e5a381638a32058e3358163811e058e3bf816388ce058e59281638cc2058e5a488be81ab005c06acb4701ab023c06ac08101ab110c06ac7ff01ab2ccc06ac0db01ab1b7406ac0a50b81023e04780d5966e03560c5832c811f2d1c047c08f01ab2c9406ac22f01ab2d1c06acb2f01ab023c06ac4c301ab148c06ac52101ab0e9c06acb3d01ab0e7c06acb3f01ab138c06ac3af01ab059c06ac0db01ab061406ac1bb01ab229406ac397053d023e04780d5966e03560c5832c811f130c047c185011f2cbc047c017011f2d1c047c163011f2024047c1bb011f1464047c66b011f06ac047c521011f12dc047c403011f2cf4047c27f011f0354047c241011f1704047cb33011f2cbc047c1bb011f2024047c1ab011f023c5a3427f968e09fe404827f8a3209fe335827f880609fe59e827f835609fe3bf827f968e09fe0dd827f853e09fe00b827f8c1609fe327827f877209fe018827f84822cca0b1cb4702c714840b1c16302cf2cbc0b3c49302cf06ec0b3c42702cf059c25b416381b6058e5a381638a32058e3358163875e058e597816389fe058e59981638376058e2138163853e058e59e8163965e058e0dd816381b6058e37881638f2a058e4528b3e814f0a7c053c163014f029c35d42418a460906024824084fb123c2dc42418a3a2d22117cb2f045f06ec117c5b1045f2cac117c02d045f124c117c4b7045f07fc117c11b039d077e1b283ce826304c41e741d58e020f3a0e6c4fd0f4502e636980b9879602e62f780b99ec602e605c81d4837f237424b41658c7612120a9c23b02a7188c0a9c6e3055d050e39e81438eae050e2388143814209fa072c15f01cb03940a1cec902873b8c081413b9b360e3204bcd6d012d04ce2b584a8802f130c00bcb47002f005c099c51902672d14099cb27037d044e26c81ae82071b4c1e440f98d6a0a7a07ac1a31031005e5a38017802e03d65a280f58a321f8a054c56b0b7d028e65980a3996a028e07a810281170274045c0a3061d005e261801781f2005e59a8017802e022e054808b9002022e5a3808b8cd6022e28c808b8a42022e316808b8116044e5a481138ada044e0898133860204ce19b8133850e04ce178813382a60d0a089cb470227005c089c0a902272004089c0f9022719ac089c519022718b4089c08b02272cd4089cb490227044c099c56d0267148c099cb3702671e24099cb490267183c099c30f026704ec31d4113830e044e37e854c81f3215c07cc01701f302a407cc80101f3215407cc18301f302a407ccb4701f3005c07cc80101f325c407cc1ab01f303e4089c7e102270cb4089c0dd0227044c099c1b30267180c099c11b03fd044e290808481f32cbc07cc51b01f32cbc07cc1cd01f32cac07cc01701f302a407cc80101f31bc407cc97101f306ac07cc0f90227044c099c43d0a11044e59f811390ce0c9207cc01701f302a407cc97101f32d1c07cc52101f32cbc07cc1bb01f3207c07cc32d01f303e4089c0850227014c38a40f98a3203e659780f9900203e633580f9880603e659e80f992e203e60d5886681bb1e3c21c40b99ec202e611983c4815302a405ccb370173060c19640a9966602a600b80a9968e02a640480a98b8202a605480b9966a02e62ba80b98ae602e605c80dd836603760e280dd81ba03e630780f985f61d2206ecb3301bb188c06ec26b01bb13d406ec37101bb081406ec62d01bb19ac1be40b98b662cca054cb470153005c054c0a90173130c05cc1c50173202405ccb33017325c405cc66b0173146405cc285017306ac05cc77f017318b405cc0b901bb126c06ec62301bb0b1c06ec1130a6902e60dd80b9965e02e637e80b98f1e02e62b180b98a9e02e644680b9969202e618584dc815310c4054c5c10153005c054c80901532ccc054c97101532d1c054c521015306ac054c0a90173126c05cc623040d02a640480a98a3202a633580a992e202a60d580a98a4202a659980a98a7e02a659e80a9811e02a63c780a9901202a637e80a9966602a644680a9908e0d62047c3fd165d005e0c280168113188c05c407180461e9201dc60b03fd005e196801781b6005e2008017802e00ee59a803b968e00ee01d8071866e01c630680718e1e01c65a48071966601c60248071853601c616a84a8809319ac024c5190d6500ee5a3803b802e00ee59a803b81b600ee200803b807601260248071837601c65978071838a01c61a18071815201c6038808981122cca042c7ff010b19ac042c519010b06ac042c6b301b901c60e2807181b601c62008071968e01c600b8071966a01c61a1807181f201c6135807186ae01c62918071826601c60478071825e01c60fe807180d201c60fb80718a1e01c61668071858a01c61888071862601c60428071806a) (ReplayFast.packedGroup 6 0xd9c000c4230003000402ec50f00bb126c02ec06100bb0d7402ec36300bb188c02ec33900bb0dc402ec78900bb197402ec05d03a5029e00b83de80fb1e3c03ecb4900fb135428740498cd601265a380498a3201260258049901201260c68049811e01260168049851a01260e18049965601261938049850a01260dd8049832a012603e80498092029e5a480a7865e029e3c180a7847a029e23880a78e82029e59a80a7913a029e2b680a786e6029e30782f480fb19ac03ecb4700fb146403ec04b00fb202403ec47900fb0b2c03ec18d00fb023c03ec02d00fb0a3403ec1c300fb2cac03ec32700fb0a1403ec1c500fb06ec03ec19500fb2ccc03ec32f00fb1e0c03ec23d00fb11c403ecb3500fb114403ec4cf00fb1cb41b8404b968e012e016804b8a32012e335804b8366012e0e2804b884e012e59e804b809601f60b3807d835601f623c807d859601f6042807d968e01f600b807d850a01f6291807d838a01f6599807d893601f6311807d86e201f6163807d8b7601f627788a2809719ac025cb4700971464025c0170097109c025cb3d009700b4025c28500970a34025c523009706cc025c1c50097023c025c7ff00972ccc025c04b00fb1e3c03ec85900fb01f4053c0a701ab170406ac42301ab191406ac16101ab0ebc06ac39f01ab143c06ac49b01ab2cfc06ac36301ab05fc06ac2b91149029e59980a78366029e0e280a7900e029e29e80a78c46029e04480a78b6a029e3d980a78222111203ecb3300fb0a1403ec52300fb06cc03ec1c500fb2d2403ec80700fb188c03ec08900fb1ecc03ec3a100fb044446a404b9666012e00b804b968e012e047804b805a012e2e0804b814e012e28c804b884e012e59e804b8cd6012e03e804b84be012e146804b8386012e595804b864e012e142804b8a46012e0dd804b832a012e131804b8f06012e02580d58e7a035625a80d58142035659f80d5919e03561cf80d58b7603560528442814f2d1c053c519014f109c053cb3d014f19ac053c07d014f097c053cb33014f023c053c02d014f0a34053c1c3014f2cac053c285014f148c053c1bb014f0654053ca17014f1194053c8cf014f16ec053c3910b8101f6599807d805a01f6142807d968e01f6291807d836601f60e2807d969201f6403807d89aa01f6311807d8f6601f61d0807d8b7601f631d807d8ad6220a016c431005b036c016c185005b0cb4016c017005b00b403ec3df167900b65a3802d811e00b606a802d8a3200b6335802d805a01f65a4807d963601f6024807d88ce01f612f807d966601f650a807d8ce201f614f807d831e01f631e807d8e0e01f621185c0805b2d1c016c523005b1484016c29f005b0364016cb1b005b201c016c02d00fb09d403ec34300fb18ec03ec2af00fb121403ec47f117900b65a3802d802e00b6047802d81aa00b60b2802d814e00b6403802d853e00b6290802d805a01f613c807d855e01f623f807d89aa143a016cb35005b2d1c016c521005b0354016c0d9005b201c016c153005b2ccc016c837005b0a7c016c18f005b00b403ec49300fb2b1403ec8cb040d00b600b802d968e00b6047802d81aa00b60b2802d8a4600b631d802d897a00b659f802d888600b61cc802d875e00b628e802d966a00b6290802d900e00b60a9802d966600b641b802d8a3200b6335802d8cb600b614f802d831e00b6016807d965601f62e0807d884601f6182807d863e01f6000807d906201f6111807d948e01f6448807d8b6e01f60a1807d901e01f6427807d80da01f619b807d861a01f603e820881b32d1c06cc29f01b3035406cc51901b3148c06cc52101b319ac06cc47901b30b2c06cc0d901bb09d406ec67101bb0d0c06ec63b01bb2ccc06ec0490909036633580d9968e036628c80d981aa036623c80d9859603663bf80d9942a03660c680d98356036614f80d9831e036600b80d9811e03660b280d9814e036629180d98a42036659a80d981ba036606c81139666044e0df8113827a044e41b81138826044e1828113822616fa06cc18f01b3148c06cc52101b308ec06cc26f01b3135406cc63b01b1037658387d281b30b9c06cc3051105029e28c80a78a46029e33580a7964a029e0b380a7967a029e06c80a781ba029e5a480a78092029e59980a78ce2029e59a80a78452029e37780a7814e062e1d3808081bb147406ec41301bb102c06ec29f01bb029c06ec6dd01bb09d406ec6ef01bb2ccc06ec0dd166905965a381658a32059606a8165884e059659e81658cd605960b3816582ca062e58d818b968e062e5a4818b900e062e3c9818b968e062e290818b8a46062e00b818b9692062e328818b853e062e155818b84f2062e26a818b855e062e23f850e82cb19ac0b2cb4702cb14640b2c0d502cb005c0b2c42702cb2cf40b2c16702cb0a7c0b2c18f02cb148c0b2c52102cb023c0b2c1ab02cb1dfc0b2c47902cb06340b2ca1502cb0b2c0b2c18b02cb2ccc0b2c04902cb06fc0b2cb4902cb19440b2c13d02cb09d40b2c34302c904f659a813d88e204f641b813d906604f609e822f8d8208be34d822f86ea08be11f822f90162cfa0c5c42703172cf40c5c0d503172d1c0c5c77f031728540c5c519031719ac0c5c18d031711e40c5c29f0317063c0c5c5230317023c0c5c5b3031709bc0c5c23903172cd40c5c7db0317)) (q (ReplayFast.packedGroup 6 0xf241e7c4230b810f265a483c985960f2623983c9936e0f2622283c9881e0f264ce83c98fee2cfa1e2c805078b0fdc5a243b9861207021d2c515074b126c09e439b968e0e6e07b84c2872f0fcc1cbc39b087d0e4659a83918c4e0e463a9834686bf102c1af4357873e0d5a1b2c67b06c90df60c3837d8326213a1b3c67b06cf10bc1b3c46916550d961978365948e13321abc81b064d0d3e1d3834f87e610fa1a3ce37068f184c1a3c3b1068f1b3c1a3c13b068f366c1a3c455068f381c1a3cd6d068f36041a3cd97068f179c1a3ce03068f1eec1a3c7c5068f1dbc1a3c51f068f1f1c1a3c73b068f37f41a3c7b5068f1f041a3c525068f3aec1a3c7cf068f08b41a3cb33068f383c1a3c101068f0dfc1a3c09b07d90c7e0c3831f81a20c7a199c2110f490b0619482c1844a12d2077cb3d01df2cb4077cb3f01df259c077c99d01df223c077c6db01df20d4077c0ef0583208c160c69505831a7c1604327888e0c9e5c58442864b18ec3894321873e1cfa18fc4ad0df50c4e5a383138a460c42072c50501cb0ec4072c6cf01cb366c072c45501cb3804072c7af01cb1f04072c52501cb35b4072cd8101cb365c072c5e701cb37f4072c7ab01cb0ef4072c55701cb3adc072cecb01cb006c072ce0501cb1edc072c7c501cb1dbc072c01501cb1ef4072c73b01cb3aec072c7cf01cb08b4072c1cb01cb1744072c69d01cb339c0724311886e2d1a118cb4704632214254422b845608c2186c4d90a1d0c061808b2c860b19bc59a430186ea128a178cb4705e315b425441038fae040e369810382060bc639782f19ebe0bc60ce82f189ae17f2173ca47093105660ac8b2e85b3029429642d5965a0b5636c82d589e20dd2169c4910f2d095e2028256859b1a142f842bb8a322d1a15cc4910a110ade0ca82b781be18d2152cb2b054b0f7436b428b894a2cd2140c193066d066630781998c7606665a481999086066631e8199907a0666230819983320bca13fc39f0a25099e28c8b4684af095c597424d96560936596824d88da0936156824d8d0a1b620c0c191030306045a54247965a091e30b832084832cf4120c60900f908c611883d884571d1c115423f909608fe5f083d2845b3aec19942278922081a065cb3701971ba4065c849109502f605e80cb8196143210ac22d042b0854113c227047f04fc11fcb49047f2c7411fca51047f1ac411fc3fb047f2cf411fc683047f091c11fcb45047f095411fc23f04831244399423f967a08fe48e807c847b183c11ec843047b20f411ec213166508e65a2823987ca14e2117c73d045f2cf4117c21d045f028403e4229800221ea0dfc805037f1c6c0dfc0dd037f2cac0dfc04b037f02440dfcb33037f2a7c0dfc2c3037f002421740f3966603ce07981be841b2d1c10641bf966606fe15781bf8c4606fa106c5690a59074e03681d38d1a049209ec537027907263c881c986321f520dfc2810f6506c63df83d283171e7c59741678bf2059e3088167923e0aea0b2cb2b02cb07241a74161814222920a1c1e10287001c1ff413d83621f9a089c33102270374089c7fb022722dc595403d839200f206ec19501bb1c6c06ec75f0ff503661ae881881ab069c03e40cd819a1642053c06d0ced023e222808f887e023e037808f808e2d2a042c6f513a901f640a8b3c80bf2cbc02fc6d100bf017c03ec50f00fb11fc03ec4890419018659f80618c3610aa024cb490093107c024c56d00931f0c0244001800201865a2806189220186030807d80021e5a030c00100c32d14030c519168d01761cf805d897a01762d2850c80933f3c0ef40178162101a000c4c300030614000cb4700031464000c523000319ac000c001002f005c024c8d100931704024c0a50093127c024c04900bb0fe402ec43f00bb0adc02ec3a700bb2cf402ec0db00bb164402ecb3300bb012c02ecb4900bb15a402ec5a500bb222c02ec05d00c3143c030c47f00c31e9431c405d8f1e0176597805d837618e2024c1850093036c024c32d00931704024c04900bb005c02ec00100bb0fe402ecb4700bb111402ec46300bb0adc02ec33700bb2cf402ec5a900bb2d2402ec4c300bb2c6c02ec66b00bb148c02ec51900bb1f2c02ec6c71665012e58d87ca8093036c024cb3700932d1c024c04900972ccc025c7ff009712ac025cb490097012c02ecb3500bb15b42e0404b966e012e3ff804b8956012e5a4804b802e012e000804b87f2012e5a3804b888a012e21f804b906e012e427804b8b9e012e15b804b874e012e59f804b967a012e145804b8852012e595804b8986012e449804b8a46012e31d804b8896012e31c804b8d96012e0ca889880932d1c024c0490097148c2614049800201262e08049856e1b1a000c001098500b61d28472801f135428640018c0e00060c28001805a00065a38001836600060e280018002003e58d800f964a003e5a4800f89aa003e403800f8f4a003e23f850e80032d1c000c08f000300b4000c1b300030714000c04900031e3c000c0850003012c000c809000306ac000cb470003023c000c04900031e3c000c80b00032cfc000c66b00031464000c47900030b2c000c02d00030a34000c1c300032cac000c32700030a14000c1b300030714000c19500032ccc000c07d00031e64000c0a700032cf4000c00f0003224c000c5c10003) (ReplayFast.packedGroup 6 0x21e0218087838a021e0dd8087965e021e4388087965a021e29780878386021e59580878c2a021e0ca80878f06021e0438099968e02663ff80999666026652080998456026606780998dae02662d080998caa026604c80cd8e56033659a80cd899a033641280cd81ae165a04ccb2f01332cb404cc6150133065404ccb45013319ac04cc2850133148c04cc099019b106c066c0cd076d033e02180cf90e2033e01b80cf8002033e59680cf8376033e59780cf8a5e033e43b80cf90be033e43a80cf8e22033e5a280cf8386033e59580cf8c2a033e04380cf968e033e3ff80cf9666033e4c980cf819e034e35f80d388da034e06981338cd604ce1428133826604f621185c082670714099c195026706ec099c78302672cbc099ca41026708ac099cb47026704cc09ec89d027b170409ec0d7099904ce5a2813386d6067a06bc1c301af2cac06bc2e301af230c10a40d3968e034e25380d38536034e21183f4819f0004067cb2d019f2664067c1c5019f0654067c1bb019f2cbc067c1c3019f2cac067c615019f1e0c067c52f019f2904067c22b019f2d1c067c0d3019f0a6c067c523019d034e14284c2819f0004067c5f1019f2d14067cb2d019f0a6c067c66b019f0264067c41b019f07b4066c4cd019b2a9c066ca0b107d026637b8b34810f0a3426140438e22010e5a280438ffe010e01b804390ea010e42f804390ee010e04380438086026606f80998002026604c80cd8dae0336049881c81332d1c04cc0e70133037c04ccb450133000404ccb2d0133266404cc81d013304cc04cc093013317c404cc0cd0133035c04cc09901d1010e01b8043810e010e59780438e22010e5a280439012010e3ff80439666010e0008043965a010e43a804390ee010e14f8043852a010e11d80438ce2010e09e80438cd6010e59a8043968e010e0e780438a46010e0698043907e010e02180cf903a033e4cd80cf819e0536049814d967e05365a4814d867e0536550885c81a72cbc069c49301a70c6c069c0d3040d010e5998043968a010e41f80438596010e021814d96920536184814d83820a1a021c81d0087024c021c00100871b5c021c0df008719c4021cb350087010c0a6cb2b029b064c1ea4133966604ce26181338b8204ce29181338a4204ce24381338ad604ce1dc81338c4604ce2a0813387420aaa043c711010f2d14043c809010f1ffc043c037010f21d4043c85f010f21dc04340d79666035e00080d7965a035e59a80d785f6035e0a680d783ca0bca066c2890985021e5a280879666021e04380cd968e033629080cd8a46033606680d781ae04ce1848132827b25b409ec3f9027b100409ecb3d027b1e1c3ac413383260cda06bc00101af131406bcb2d01af0a7c06bc13301af185406bcb2b01af018c06b4133969204ce00081338ce204ce59a8133853e04ce0218133965604ce03180d783261e52021cb2d00871b6c021c41b00870edc021c04301af269404240cd9666033600080cd965a03364cc80cd819e033606680d7966a035e33880d785f6035e13580d781be035e07080d783ca035e59580d785e6035e30a80d7829a17c2066c001019b2cb4066c999019b2ccc066cb45019b033406bc0e901af0fd406bc29f01af037c06bc0e101af12e42f840cf9666033e26480cf8772033e2b580cf8a82033e2f086dc819b108c264409988461322043c001010f2cb4043c61d010f2cd4043cb47010f11a4043c295010f152c043cb2b010f037c043c4c5010f039c043c615010f2664043c993010f17c4043c3e9010f0b7c043c2ab010f021c04cc0e90133108c253408782662d1a01bc805006f2d1401bc491006f200c01bc7f9006f2ccc01bc805006f2d1401bc875006f217c01bc877006f0f1401bc55d006f157c01bc531006f19ac01bcb49006f2d1c01bc515006f0f2401bc5c1006f108c01bc6b1006f021c01bcb3f006f033401bcb3d006f076c01bcb33006f294401bca4d006f00dc04cc2b5050100de2118037966600de100803780c600de5958037806e02665978099827a026606b80998132033e12980cf965a033e1e786aa806f119401bc27b006f00dc067c1830e1d033603580cd8402033603580cd857a03360c98126810f2014043c3c5010f157c043c85f010f21dc043c7f9010f2ccc043c531010f21d4043c803010f2d14043c55d010f2d24043cb47010f08e4043c66b010f145c043c515010f0f24043c5c1010f108c043c6b1010f14dc043c0cd010f15c4043c623010f0abc043c2d7010f033c043c087074b2cf41d2c06b0401033e43b80cf90e2033e42f80cf90ea033e40180cf900a033e5a280cf8ff2033e59980cf878a033e11c80cf8abe033e29880cf8aba033e5a480cf968e033e28b80cf8a2a033e1e480cf8b82033e06680cf8aea033e59a80cf8ae2033e31180cf8846033e35880cf874a033e33180cf89ce033e59780cf94ba033e52d80cf9656033e30d8364810f2944043c585010f021c067ca13019f2244067c821019f065410340cd8b76033615580cd819e033659580cd910203360c180cc879f064c32543c98aba0f265a283c98a2e0f2659983c98a620f262af83c987920f3e2e083cf84720f3e2ae83cf968a0f3e28b83cf965a0f3e0c183cf819a0f3e29883cf8abe0f3e16583cf88460f3e23983cf936e228a1e4c1930793))) (q (q (ReplayFast.packedGroup 6 0x7a4021c0430f49031e11480c7965a031e0c380c7887e031e1cf80c7967e031e5a380c7933a031e09f80c78766031e37780c7869e031e5a480c790f2031e43080c7818e033644380cd824a033607380cd819a1722063c331018f2cac063c2bd018f2cfc063c893018f08a4063cb2d018f1854063c267018f1ba4063c879018f2184063c195018f1c5c063c76b018f07fc063c827018f01b4063c351018f0374226402984ce00a61148029965a00a637780298dd200a615e802990f200a64308029830e00a61a78029866200a615d8029965600a62b380298c2a00a616580298fee00a659f8029912600a606380298052043e0ca810f8e2e043e3b5810f8aca043e226810f81b2043e1d9810f904e043e1a880dd82120376050881081b32cfc06cc89301b32cb406cc61501b31ba406cc87901b3218406cc78b01b31b6406cc82f01b3043406cc1f301b3050406cc35101b3042406cc45b01b3028408740c781ba031e19880c79656031e15e80c78f1e031e0c380c78576031e3fb80c7967e031e44980c78ace031e16580c78452031e59680c7869e031e13380c790f2031e43080c781be031e32180c7844e031e0e980c7852a031e0e280c78a1e031e1b180c783ae031e42280c788da031e22d80c783460362014c2bb0053159c014c33100532cfc014c88700531544014c8c900530804014c029018f0714063c1b3018f031c089c043055d03763c780dd8452037659680dd8dde03760c380dd81ba044e325811383b6044e08982d38fee2cfa0edc64b03b70a3c0edc1db05a723340924267968a099e24882678f2e099a15ecb3d057b1e3c15ec495057b0e9c28442b5968a0ad615d814c854b25b4152c401054b2cf4152c43d054b125428442278366089e14c8227809e089a151c80501ad0a6e052844481f71fcc07dc0fb003d0a2e049828b8c2a2072110c72904430884597428799ce0a1e19e8ce4850303443a1427b8a1a09ee3ef873684c7259c278425388fe19a211cc0e10473018c11cc1c304731e5414f421581c208560e18215825e0856154829e83832ccc0e0c07b038303440e0c3a1038309bc0e0c677038307dc14f415f9656057e38b846a82073ae4081ceb102073b3c1a440e586a6039628280e5876203966b680e59b0203966ce80e5871a039670280e58f6e03966cb80e58716039670080e58f5e03961e080e58ede03962f380e59bfa03963d580e5877e039629280e5845a039675b80e58306039677380e58f92039600a80e58786039639d80e58fd603960e580e58ba20396072810399ca040e172810382be040e0c481039dc6040a0cfc0e30c51060e76681839d96060e45c8eb0829b0b4c5a2413f830e17b209ec195110d04ce20f81338f422d22074caf709a5035e3888b4481331e3c28440878c1e021e07380878bc2021e456828a80872d1c021c5710b2d00de01b80438002010e596804390ea010e42f804390e2010e43b80438e22010e5a280438ffe010e40480439666010e0218087810e026606b809881a72cb4069c0df01a7038415240998326026619b80998e1e026659a80998dca026659e809980020266596809981a6026604c80e9967e03a61d780e9849e03a636b80e98db603a609080e981be03a635180e988b604ca06bc04301af1c4406bcb4501af202406bc19301af1ffc06bcb3301af128406bcb4901af0cdc06bc03701af1c3c06bcb3501af21dc06bc87101af217c06bc87501af000406bcb2d01af021c06bc6e501af2cf406bcb4701af034c06bcb3f01af2f1c06bc99501af267406bc09901af0ebc06bc0d701d31114074c3f901d303a4099c29f02671e54099c2a3026711dc45240e9965a03a65e380e9968a03a606f80e9823203a632680e983fe03a655080e9892603a60ae883e81af026406bc19301af1c3c06bcb3501af000406bc42d01af10a406bcb2b01af0fa406bc2df01af035c074c5e1114502660c9809981020266221809981ae026606880998132170206bcb4701af1b7406bc0a50b81034e5a380d38326034e1cf80d38992034e04080d38886034e04c80d3814a033e06886dc819b108c25440998326026624e80998886026605284ac810f064c043cb33010f2d14043c195010f06ec043c1c3010f0714043cb2f010f2cac043c52f010f1854043c263010f1e0c043cb47010f021c04cca430133290404cc4c301332cfc04cc66b01330a3404cc2850133148c04cc3970133170404ccb3d0133108c04cc6c70133285c04cc83f0133233c04cc2cb013316ec04cc3b9013315d404cc13f01331cf459a40878376021e5a38087832a021e59780878386021e59580878c2a021e2978087838a021e0d980878326021e5a28087869e021e38780878942021e59e8087966a021e5a480878986021e2e080878cd6021e14680878a46021e32280878d8e021e173808784be1332021c71100872d14021c7ff00872ccc021c03700870004021cb2d008721d4021c85f008721c4021c8770087010c043c195010f06ec043c1b3010f070c043c1c5010f2cbc043cb2b010f1854043c783010f021c04cc099019b266c066c5c1019b2cfc066c39f0c89026659680998dae02662d080998caa026604c80cd966a03360c9870e8133209404cc0e90133064c250408790ee021e42f808790ea021e01b80878002021e3888087968a) (ReplayFast.packedGroup 6 0x654021c00700871244021c6ef0087061c021c043019b0a5c066c3f9019b0024066c269085d031e0ec80c7841e11ca014c3190053001c014c4930053099c014c22900532cb4014c6ef00530af4014cb49005321b4014c18700532224014c42900532cac014c029018f1804063ca47018f1fdc59f4029845200a659680298dde00a60c38029969200a60038029892600a64368029911200a61338029857a00a62488029809600a65998029968e00a601480c783fa031e33b80c7824a031e14d80c7851a166a014c18700530af4014c22900532cb4014c6ef0053099c014cb490053001c014c493005321b4014c88900531244014c87900531754014c04b00532ccc014c09100532a7c014c42900532cac014c615005300ac014c7f7005300a459f402b885200ae33b802b852e00ae092802b800a00ae004802b81be00ae22d802b82be0ac2014c42900532cac014c2dd0053221c014c0df0053036414a400784ce001e1148007965a001e15e80079692001e436800790f2001e014800787ee001e1fc800787d6001e1f0800787e6001e134800781ba001e19880079656001e0878007967e001e4498007800e00ae025802b812200ae444802b968e00ae599802b954200ae50a802b8056031e06380cd83fe033608c80cd910e033646286dc818f0af4063c229018f099c063c029018f0fdc063c331018f001c063cb47018f0334063c521018f0fac063c3f3018f21b4063cb49018f21e4063c3f9018f09a4063c10f018f2cac063cb3f018f224c063c04b018f2ccc063c889018f2854063c02b018f2cb4063c091018f2a84063c555018f1e3c063c1b3018f031c088c49b0111033601480cd87d603361f980cd857a033643680cd9692033643c80cd87ee03361fc80cd84d2033606e80cd8662033608780cd9656033659f80cd9126033611480cd84ce033600380cd968e033602580cd9666033644480cd942a033601580cd965a033604880cd954203362aa80cd8dde03360c380cd819a04460e281118366044606381118cee044604481118ae214b2063c111018f221c063c1f7018f0b14063c0c7058d033619880cd965603360ff80cd8c3a033608c80cd910e033614c80c78caa031e0c7872280572cac015cb4900571e3c015c195005719ec015c7170057081c015c009005707a4015c1e3005707bc015c52100570264015c50f0057065c015c39900571604015400781ba001e01480078cd6001e00380c7832a031e0ff80c782320a52003c86d000f08a4003cb2d000f0af4003c267000f00a4003c3f7000f0fe4003c331000f043c003c66b000f2cac003cb3f000f1bbc003cb49000f21e4003c0c7000f001c066c235019b291c066c841019b2a8c066cb33019b033409ec45d06b903365a380cd830e033636480cd910e0336066813d8cee04f62b8852c818f08a4063cb2d018f043c063c66b018f2cfc063c78f018f031c09ec6c9027b221c09ec50f022705fc089c0c90a59031e11480c7965a031e15e80c78662031e08780c78cd6031e59580c7967e031e44980c78c2a031e3c780c78a1e031e06381138bc6044e036811382fe044e064852c818f1e3c063c2bd018f08a4063cb2d018f043c063c331018f2cac063c86d018f2184063c267018f00a4063c3f7018f0fe4063c50f018f2cfc063c893018f1854063cb49018f21e4063c269018f0fcc063c6e9018f1e2c063c78d018f031c089c113027b0ac409ec5c5027b243c09ec835027b042409ec173027b208c09ecabd1089044e19881139656044e59f81139126044e30a811384c2044e1d78508821f1e3c40540dd8f1e037606e810f967e202a06ec2bd01bb08a406ecb2d01bb0b7406ec1ff01bb0a442614029857a00a61148029965a00a601480dd8f1e037640580dd967e037616e80dd8dde03760c380dd83fe0376092828e808715f4021c29b0a5900a60c38029808600a61148029965a00a63778029866200a659580298052037613380dd857a03765a480dd90da037643c80dd968e037626180d981be036633580d98a46036602580d98122036659980d995420366462859080870cc4021cb2b008700a4021c267008708a4021cb2d00871bbc021c2bd00872d24021c86d008721e4021c18700871e3c021c04301b319ac06cc04b01b3024406ccb3301b32a7c06ccb4701b3202c06cc52101b32cfc06cc0cd01b3002406cc67b01b3228c06cc8870ced033631180cd83de033609e8200818f1604063ca5f0b89010e3c780438086031e40580c7830e031e11480c7965a031e3c780c7869e031e59f80c78a1e031e06380cd910e03360bf80cd8192165a063c331018f2cac063c2bd018f2cfc063c893018f08a4063cb2d018f1854063c6d9018f099c063c6e9018f2d24063c195018f1c5c063c76b018f07fc063c45d018f20bc063c06d018f243c063c1f3018f1134063c0d9018f154c063c109018f2a84063c45b018f1a2c063c2ad018f2af413140438452010e59680438662010e59580438c2a010e13380438dde010e15e80439692010e4308043830e010e1d98043887e010e1cf8043967e010e4498043933a010e4ca8043818e010e5508043953e010e5518043855a010e5998043808603360ca80cd8ed603363ab80cd8cf6033630e80cd904e0336141814a8087221c021c201008707fc021c6770087)) (q (ReplayFast.packedGroup 6 0xe6094803988fe00e62448039832600e60c88039841200e60a18039812600e630f80398c2a00e601c8051967e0146028814b869a052e1cf814b855e052e33a814b9692052e58d814b8f12052e421814b9666052e0f1814b86c20e120a1c10902870fe40a1c4290287064c0a1c22902872cb40a1c10f0287001c0a1c6d7028717c40a1c1ed028706e40a1cb350287130409ecb35027b2d1c09ec007027b214c09ec789027b04f40a1cb33028722142e0413d858604f62b983aa825b0aec26141119656044659681118c2a044629d81118dae04462f88111828204460dc845a821f043c5a241098212044659e811192ea04465a2810f829a0aea084c78f02130e9c084c4950a11038e3c780e3874e038e24a8508819b202406b4061965a018630f88c680a314ac028c0510411010e3ee80438fbe1b7a015c78f0057044400740298816110a003c187000f00ac003c043000f0fe4003c767000f010c003c02b000f099c003c187000f08a4003cb2d000f1bbc003c00700530d3c014cb3d00532fbc014c3f900531fdc014cb3f005310a4014cb2b0053224c014c61f00531ba4014c0cd0053074c014c811005300a4030c76b00c30184071c70901c71b240844029808600a6015802984ce00a60c38029845200a659680298dde00a60038029869e00a659e802997de00a61fc80298fee00a659f8029885200a65958029912600a6066802983a600a64088029824a00a630f80298dd200a644380298bc600a63648028819b0fe4066c4f9019b19442f0404390f2010e43680438086033613380cd8356130a055c7a5052d010e3a58043968e010e01580438f1e010e1cf8043967e010e1d78043808602ae05580cd866203360c380cd8452033659680cd800e03361a780cd967a033637480cd84ce033643080cd861a033609e80cd89c203360e680cd8f4a033603680cd914a03360f780cd942a033650780cd8a42033630e80cd966a033623880cd8176033635c80cd905a0336211852c81772cac05dcb3d01772cfc05dc8930177185405dc45d0177038c41a40ab830e02ae01580ab8f1e02ae11480ab965a02ae00380ab869e02ae59e80ab8e9602ae1cf80ab967e02ae16e80ab861a02ae10080ab83fe02ae31180ab8176130a021c043168d02a607380a981a202a608c86fa80872ccc021c02b008708a4021cb2d00871ba4021c0070087099c021c1870087010c054c34f01532cf4054c10f01530ebc054c39f01532cfc054c61f015302ac054c2d7015306cc054c0a9019b0cc4066c1ff019b2cac066c06d019b2294066c893019b0284066c0cd025b28ec096c6c9025b04b438240a9836602a601580a9830e02a600380a9821e02a61cf80a9967e02a61d780a98ca202a61a780a9967a02a613380a990da02a643c80a9892602a60a380a9835602a627e80a9914a02a616580a9954602a610480a9809e02a614c80a981ce02a606880a98bc202a631d80a8815700ac055c78f0157061c055c0070157010c055c10f01570e7c055c3af015708a4055cb2d01570d3c055c6e90157099c055c86d015721e4055c78b01571e34055c0ab028713540a1c13d028711fc0a1c1ab02870834157413d8f1e143a096c8190213042422640ab967a02ae59980ab815604b6056812d8a4204b6244812d838a04b6198812d840e04b6287812d832e04b60ff812d965604b6275812d913604b602c812d825a04f60f8813d83ea04f61ad813d86aa04f60738294825b2cfc096c143025b1cc4096ca3b025b1864382410f8ca2043e3c7810f91a6043e03d810f821e04b613c812d801e0446244874a821f1784087c0fb021f003c087c1b3053d03ee29080fb838a0a62071c76b01c72cf4071cb2b01c7224c071c81901c704240e340cd967e0336130816080872ccc021c22900872cb4021c007008721b4021c879008703dc021c31900871f94021c331008718ac021cb2b0087194c021c1c900870c4459a402b8dea00ae596802b800200ae5a3802b81ee130a003c00700571bd4015cb2d045100a60848834800f2d24003c86d000f001c014c493005300a4015c889063100a6261802990f200a64368029969200a615e8029845200a659680298dde00a61338029800e00a62488029805200ae0ca802b808600ae066802b966600ae249802b830e00ae214802b965600ae390802b891200ae5a3802b8ed200ae23f802b8cd600ae3bf802b812200ae165802b953e00ae33d802b8056038e00480e383f6038e15780e382a6038e13680e3820e0b1a06ecaa101bb256c42040cd800e033624880cd857a033613380cd969203360258318808700a4021c76b00871da4021c00700871244021c4930087099c021c22900872cb4021c6e900870af4021cb49008721b4021c87900872184021c18700871e2c021c78d00871c6c021c1bf00871ec4021cb2b008719ac021ca930087018c021c043019b2ccc066c01f019b2a8c066c841019b1fcc066c0fb019b0fe4066c7f7019b033406ec42f01bb094406ec1d701bb211406ec45b01bb19b406ec12d01bb038c3e640cd967e03365a480cd830e033630c80cd84ca033636180cd8766033622280cd8d9a033620780cd912a067a021c86d008708a4021cb2d0087099c021c02900870af4021c87900872d24021c1bf00871c6c021cb2b0087018c021c66b0087) (q (ReplayFast.packedGroup 6 0x2cfc039cb4700e713dc039cb3d00e725b4039c95b00e7259c039c7f700e7202c039c39f00e70224039c27b00e71224039c50d00e70c9c039cb2b00e72d24039c61500e7028c039c3e900e711b4039cb3500e70444039c19500e71c84039c61d00e701cc071c5230b85028e5a480a3818e028e4d680a38d4a1682044c00301132cfc044c78f01130e7c044c01b0113035c044c7ff01132ccc044c06301130cc4044c1b501131224044c0bd0709000e00d80038546000e0008003965a000e30f800381ae000e5f38003968e000e3ff80039666000e567800397a6000e42c800387f2000e00380038f1e000e0288003967a000e4ad800392ce000e04480038006028e0ca80a38386028e0fe80a38222028e59580a381be028e23680a38c86028e09480a3800a028e18080a38b76028e59a80a38a461caa001c01b0007035c001c2a300071ffc001cb3300072f4c001c3f90007000c051c06301470384051c429014704a4051c787053d000e00d800381ae000e3c78003800e000e15180038002000e051800380a2000e59e800392ce000e596800392b6000e14380039d82000e7af80038c3e000e5a3800399fe000e3ff80039666000e080800381da000e5e98003999a000e57280039f7e000e6fa8003806e000e73880039af2000e7d080038f16000e3c680039656000e44980038212000e088800383d6000e03080038b1a000e3b680038eae000e59a80039c72000e00180e38282038e34980e39fa2038e6d380e39b1e038e30e80e3889a038e29180e380da038e22980e3852e038e19d80e3900e04c2044c00101130144044cb3d0113259c044c95b01132cb4044c61f01130cc4044cb2b0113224c044c08901c701b4071c0e3021f0424087c061021f1a142c6410980020426596810981be04263218109853e0426180847a81c72cac071c89301c7256c071cb2d01c7187c071c19501c70714071c1b301c70444071c12301c711b4071c47501c71b6c071c50f01c713540634089965602264ad8089965a02260ff8089832a02260e280898366022608880898112038e23680e3861a038e28780e389be075a028c49500a1028e1ce80a381be0a9200dc0e3003501461d3850880372cf400dc01b00a325b415a401b8036130a024c357167d006e5a3801b967a006e028801b856a006e4ad801b8002006e596801b803601260bd804981be0126084804987f2012600380498cd6012615d80498a4201260878049965601262368049800a0126051804981220126096804980922d22096c2bb025b19ac096c091025b0b2c096c523025b0364096c04b025b064c096c853025b1fb43c440498f1e012600380498002012659680498c2a012615a8049842201260998049966601265548049825a012614f8049831e012609e80498686012659a80498092052e3ab814b8eba052e3ad81f8827b201c157412d8f1e04b6403833281471e3c051cb3d01472d1c051c05101470004051c2b50147256c051c01b01472cb4051c3f901470424051c0df0147043c051cb2b014711b4051c61501470aec051cfbf01471484051c523014705ec051c87d01472c6c051cfd1014739c4051cb490147077c051c211014704cc051c0a3025b0a7c096c1b3025904ce11d812c8147063c051c78f0147001c051c00101470844051c0050147028c099c133027b33fc09ecdf5027b3d7c09ecccd027b35e409ec78b027b1e3409ece0d027b04b409ec0b5027b0d0c09ec459027b107409ec049027b1d746d3412d900e0aba087c521021f0aec087c66b021f0ad4087c063021f0cac087c331021f070c087c129021f11fc087c29f021f0824087c787021f013c087cb33021f0abc087c04b021f201c5a440eb83860a52028cb4700a303dc2614049965a012659a804986ea012636d8049835a20aa01ccb47007315cc296401b8452006e59e801b8072006e3ab801b9b1e006e3b6801b9b4e006e00d80498a3e01263b48049832a012609680499f7e0126087804992ce01264ad80499d8201260848049999a012600380499af201263c780498f1601263c68049965a012667f80498a06012636b80498be201260bc804983da01261438049996a01260dc8049867a012659a80499c72012630980498136012622d8049876201261a080498d32012634980498d9e01266c080498dce01266cd80499b2e012622a80498bce012670380499c0601263e380498f7601263e28049801601263f4804980a2012659580498ba2012638d804981d601266fa80498b1601266fe8049870201263da80498b9601263e08049877a012617f804985fa012611680499d6a012609e804982960126307804990ca012673880498aae01260a6804981da01260aa80498c620126024815f9086057e5a3815f83ca0eaa024cf5f009301241d5414d839605367af814d9d8205363c7814d96660536421814d969205360ea814d883e0536340814d9fa21c0a0a5c7890297064c0a5c70f029718340a1c01f169104f659a813d958e04f6431813d963604f65a3813d8e1a04f65a4813d84d604f62b6813d862a0bca028cb3500a3043c028c4c100a30424028c3f900a310a4028c19300a304f45964039821e00e64b3803992b600e6084803987f200e600380398f1e00e61148039965a00e6088803980c600e61988039885200e607080398386) (ReplayFast.packedGroup 6 0x3ce2d080f38f1e03ce02880f3967a03ce2fa80f3967e03ce44980f38c2a03ce3c580f38f1a03ce45d80f3818a03ce41a80f383e603ce08680f382e203ce33e80f38df203ce2bf80f3834603ce0d380f3829e03ce59a80f3897e11ca078c78f01e30ad4078c05101e3006c078c04301e30264078c49301e32d1c078c00101e32cac078cb3d01e32cfc078c89301e31854078c00301e3001c078c78b01e31e34078c80f01e31eb4078c3af01e3243c078c0c501e303cc078c4c501e31684078c12101e31b5c078c65501e3003c078c1a701e30ab4078c36d01e307cc078c0f101fb1b0c07ec76b0bc5003e3c7800f8912003e248800f8926003e001800f828e003e41f800f8ffe003e42c800f8cd6003e599800f8d42003e00780fd8d0603f61b1850c81e71e3c079c05101e72cf4079cb2b01e7006c079cb3f01e7010c079c09901e7124c079c49101e72d1c079c00301e71eb4079c0c501e7224c079c80f01e70ebc079c00101e71854079c00701e70c9c079c0f301fb0b7c07ec89f01fb092407ec1a301fb069c07ecb3301fb216407ec47301fb20fc07ec02b01fb102c07ec66b01fb178435040f3932a03ce59580f388ea03ce23682cc818b108c2e040999656026602180998132031607980c5856a031659f80c58c86031606f80c5968e03162e080c58f1e031628780c58002031600380c58846031606480c5818a03f60e280fd836603f60fb80fd866603f601a80fd866a03f61b180fd969203f659980fd867203f634180fd8cba03f655080fd88ea0de2062c0c9018b081c062c29f018b031407ec04f01fb0abc07ec521052903ce3c780ab8a1e02ae45985c08133010c04cc00101332cac04cc78f0133014404ccb3d01332cfc04cc8930133185404cc2b50133000c04cc00701331b5c04cc5f101330264055ca0f015703cc055c06d01571a2c055c0ab089903ce59580f3967a03ce44980f38a1203ce0ff80f3875e03ce0ca80f380fa03ce2ef80ab915602ae0a0847481332cfc04cc0430133000404cc00701332d1c04ccb2b0133185404cc6d70133265404cc99d013317c404cc78f0133014404ccb3d0133224c04cc2b50133000c04cc0ab0133148404cc49b01330264079c1ff01e707bc079c06d01e72ccc079c44d01e71ffc079c14101e7055c05140ab967e02ae59580ab8c2a02ae3c780ab815603ce0ca80f38bba03ce089850e81572cfc055c04301570004055c00701572cac055c61501571b5c055c99501572674055c5f101571e3c055c05101572cf4055c893015707fc055c06d0157221c055c44d01571dac055c67b01570504055c0fd01570ab4055c35d01571e3c055c05101572cf4055cb3f0157224c055c00301571e2c055c78d01572064055c7050157069c055c60901571be4055c1a301570a0c055cb350157053c055c2f108e5026659f80999656026630a8099832a02662ee809982fe143a021cb3f00871e3c021c05100872cf4021c2b500872d1c021c70b00870b74021c0f7008700e4021c1130a1d00e607b8039854600e60018039892600e6248803988fe00e62448039828e00e63f28039952600e63dc80398072010e5a48043841a010e3d28043909a010e59980438d2e010e11885bc8073000c01cc0dd007309a401ccaa300731c8c01ccb33007300e4055401b8f1e006e00d80438546010e071880a8037006c021c0430133026459940e3856a038e00180e38356130a04cc78f01330e7c04cc80b0133143404cc48901330c9c04cc0810133170404cc0a50133191404cc0c90133178404cc1b302a5010e0218099969202663c78099856a026600180998ffe02665518099828e202a021c78f00870e7c021c2b50087010c04cc67501331f7c04cc321013302cc04cc0f301331ffc04cc0991015028e33580a3857611e204cc78f0133000c04cc1ab06ad006e3c7801b873e006e15a801b8006006e00d80998fa2026602180998cea02663ef80998132028e3ff80a38146038e0d5835681471e3c40540998e6a2cca00dc2b500372d2400dc01b013305dc04cc17501332a8404ccb4901330e7c04cc3270133047404ccb4701331e3c04cc39f0133000c04cc80b01330ae404cc4930133051c04cc83f0133216404cc66b01331c74239401b800e006e3c7801b856a006e0c9801b9692006e039801b9666006e1cf801b9656006e00d809981be02663298099901602662e0809989120266322808983660226136829e8037001c00dc78f00370ad400dc19300372d2400dc0730037061400dc39f0037014400dcb3d0037006c19340738ffe1fd200dc0030037026400dc01b00e70a8c039c1ab0985006e3c7801b8132006e244801b8926006e15c801b9666006e595801b8c2a006e5a4801b803601ce1658073953e01ce039808985b602262e08089814a022632280898b7602260ee808984da0b1a039c00700e71b5c039c5f100e706e4039cb2b00e707b4039c2ad00e72cd4039c14100e709ac039c53b00e70654039c67b00e70a7c039c00900e70454426401b800e006e36b801b8be2006e0dc801b8006006e41f801b8cd6006e0cd801b83da006e156801b966a006e0a0801b8a76006e0ca861c8007001c001c78f00070fe4001c01b0007035c001c7ff00070a8c001cbe700072164001cacf00072ccc001c00100072cb4001c00300e7))))) (q (q (q (ReplayFast.packedGroup 6 0x3e15a800f9636003e5a4800f883e003e028800f9d82003e59e800f964e003e007802781ce009e06880278c760c9a007c78f001f21f4007c229001f2cb4007cb27001f2c6c007cb49001f1224007cb47001f00ac007c00f004f3834013c0b5004f1164013c1b3004f3f44013c491004f3efc013c1df004f33fc013ce71004f218c013cd79004f1e2c013c78d004f009c016c209005b013c016c29f005b03dc357402786a6009e0d980279ebe009e03180278036009e6fa8027853e009e00a8027831e009e02a802780a6009e139802786f6009e6c68027966a009e71b80278416009e6cd80278276009e31380278f7a009e1d880279c0a009e013802d8e7600b66b6802d8f6e00b63f8802d9b0200b63e2802d8b0600b62c5802d8ede00b61c5802d84ee00b63f5802d9c0200b66fe802d8f5e00b63d5802d8f8200b61de802d8a4a00b62ab802d845a00b675b802d830600b63e1802d820600b6318802d9d5600b6754802d871e00b6454802d916a00b61c0802d8afe00b63768da68037006c5a3400f8366003e05a800f968e003e136800f909a003e007802d853e006e16e801b81ee0122007c1150151002e3c7800b801e002e00d800b9666002e016800b8016010e1cf80439016010e28680438b82010e24480438c8a010e06480438366010e0ee804384da010e4268043853e010e08a80438232010e083804381ce010e0688043889200e633282c6805b1e3c016c0511679006e3c7801b80a2006e59e801b800e006e15a801b8ffe006e001801b8016006e00d802d969200b60168039835600e601c80439076010e1788b3480731e3c01cc2b500731ffc01cc0030073002c01cc39f0073006c01ccb49007300b401cc1ab0073064c01ccb470073166c01cc50d0073169c19b402d8f1e202a00dc78f00370ad400dc7ff0037000c00dcaa30037051c405400b801e002e000800b965a002e005801b8006006e59f801b9222006e4cd801b810a006e003801b8c3e006e36d801b82a2006e3c7801b80a2006e00d802d965600b604c802d817600b60798b46801f130c007cb4701ed002e005800f965a08a2005c00b001f0cc4007c00f005b0a8c071400f8016003e198800f881a003e070800f856a003e007802d805a00e656080e2805b1e3c016c00b005b006c016cb3f005b0e7c016c331005b1224016c493005b1034016c063005b000c016c4ff005b2ccc016c1b5005b02f41c2401b80c6006e198801b803600b63c7802d80a200b659e802d856a00b65a3802d8e1600e200dc0630037070c00dc20900370cc400dc4930037103400dc0e10037000c00dc01b005b1f94016c4ff005b0334016c29f005b2ccc016c795005b0aa4016cb8b0251006e070801b8cd603aa007c493001f000c007c83f001f19ac075400b8f1e002e028800b967a002e15a800b8006002e595800b8036002e59f800b8086002e000800b8132002e249800b8922002e5a3800b81e2002e2fa800b81e6002e4ca800b8016003e45d800f818a003e016800f81be003e35f800f88da003e44f800f8346003e0d3800f9666003e0078061828e018641f806190b20186335806187ea0186106806186660a7a016cb3f005b2cac016c615005b2cf4016c003005b001c016c78b005b1e34016c5f1005b00b4030c06101bb068c06ec1a701bb090406ec00f01bb20fc06ecb3501bb19ac188402d965600b630a802d86d200b60a0802d82e200b629d802d8ed61c22007cb49001f069c007c0dd001f2164239400b8036002e59f800b9656002e021800b8132002e3c7800b856a002e028800b8926002e248800b968e002e078800b81e6002e4ca800b933a002e59e800b8bf6002e666800b8bea002e000800b9dda002e30a800b9d82002e7af800b8006002e003800b8f16002e3c6800b9d56002e03e800b875e002e487800b91ca002e193800b9db2002e005800f81be003e073800f81a2003e2f8800f8c76003e1b4800f9692003e030800f9542003e06e800f823a003e41f800f90b200b2005c78f00171224005c00100172cac005c6150017001c005c78b00171e34005c0fd00172cd4005c627001715fc005c5f10017174c005c50100170fa4005c78f00171224005c0fd00172cd4005c753001738dc005cfd100171244005cfbf0017124c005c001001733fc005cdf500170054005c003001735e4005c89f00172ccc005ce0f001703b4005c10100170d4c005c50500170ec4005cd6d00173604005cd9d00170e34005ce0500171edc005c3c300171f14005cd970017026c005c00b001f0e2c007c7f1001f1fa4007ce01001f162c007c7ef001f1ebc007c277001f0e1c007c7c1001f37f4007c5cb001f0e3c007c2ff001f0ef4007c2ed001f3ae4007c2fd001f3adc007c183001f3ac4007cecf001f3b9c007cee1001f3b1c007c7c9001f1f5c007cedd001f1cbc007c19d001f3d8c007c4fb001f077c007caa1001f003c084c4230b8103f61a185fe81e71e3c079c05101e72cf4079c5f501e71224079c49101e7124c079c00101e72cfc079c61501e7000c079c00701e71e2c079c78d01e71314079c5a101e71b5c079c65501e703cc07ec07d01fb0ebc07ec90f01fb0db407ec57f01fb19f407ecb3501fb227c07ecb3301fb0d0c07ec72b01fb09ac07ec46f01fb191407ec52302d103ce00380f38002) (ReplayFast.packedGroup 6 0x130c02bc49b00af171c02bc52100af03dc02bc52300af015c0b4cb3302d306bc0b4c00d02d3012c0b4c0d102d304640b4c11502d31bd40b4c88b169100b60a6802d8d0e00b6595802d806e00b60ae802d837600b6372802d967a00b606f802d8ca600b622f802d839e00b6265802d805a05a62cc81698a1e05a624d81ae82cb2d140b2c5d500372c6c00d4161884617020afc21f105905562d48444826b06dc09ac13502a9055e0c9833682ab06dc0aac8c10729003e1fb800e82a32d140a8c5eb02a3064c0a8c14702a32ccc0a8caa302a316245a440b7966602de33880b784d602de0a880b7820e02de3d980b7858a02de5a480b7859602de05b85ea82a318140a8c1150659053e1148cfe829b2cb4114408b9086022a0a5cb370297000c1b9414785f60cda084c3f9021102be22780af815e0d620a0c1bd1655037659b80dd80060372017c02f166d04f6425813d806e2232028ca0f00a3282c028c051167902160428b348277024409dc5eb02772cf409dc49310cd04ce0dd8133885204ce1e8813380c604ce07081338f0e04a204ac095037902fe05f82c6818307fc060c0c10411008e5998023860a008e15780238c46008e011813386e204ce0838133817e080a096c0bb025b2ccc096c26b0cfd02de58d80b781062d1200bc1bb002f000c00bc1ff002f082400bc0b7002f005c31140499692012618a80498c760126024812d8af604b6099812d838a04b2000c00102772cb409dc0930277185409dcb2b0277038409dc06302c904ce59f8133969204ce25e81338e6e220a096c61d025b14845a340b9883e02e67af80b880eb01d4096c07b025b03442c8412383421752090cb450243116c2cc411d8912094a086c66b0219036e06d811d8bd21312089c3f311cd044601382aa821f0d14200410d87f20ea2084c55b08cd006e00d8b4882073adc0c140f981ce03e2079c25901e501860308b44805f000c01740fd8e8a08ba069c0db01a503e637a831e81e70d9459740f184ae2cba030cb2300c101ce0398b3681df0d7c5a440eb8b262d1a00bc0ad002d038e15f8b4481bb08fc59b403d891200f2025c04b168903164038b46817b0fe42aa40bb8ffe035a055cbe701ad02a624984568133064c325408586ea05aa03ecb2f00fb185403ec67b065d00ee249803a80c3285c2b04055891a2cf2029c18700a70fe4029c68f0249013e23f81fe80932ccc024c26b0b0d010e243827c805f0334263402d857600b65a2802d963600b600d8b48805709ac1e84027806200ba00dc5c10037130c00dcb47003715b400dcb350037006c013c569004f15ac013cb27004f2c94013cbe7004f03dc013c001004f2cb4013c02700570c9c015c39f00572cfc015c333005700ac016c29f005b037c016c0e1005b0344016c5e1005b2cac016c4ad005b0b7c016c617005b04fc326402b8ad200ae2b6802b910a00ae199802b8a4600ae290802b8ad600ae211802b831e00ae418802b805600b61be802d8ca200b6155802d84f200b610882ae8057000c015c21100572cbc015c217103d009e07b80278a46009e29080278ad2009e2b580278826009e31d80278bc2009e1998027853e009e13c802784220aba00dcb4700372ccc00dc4c30037148400dc0f70037148c00dc8070037188c00dc3a10037170400dc56b00370aac00dc5bb0037150400dc2c700370a2400dc28502a50036006801b968e006e26180f6801b2d1c006c003001b003400dc84f0037223400dc01b004f064c013c2b5004f2c6c013cb25004f2d24013c807004f1944013c4c3004f1484013c523004f0844013c793004f0ccc013c2af004f178407c401b8006006e006801b911a006e593801b968a006e15d858e801b183c006c00d0037064c19b400f8bae12c2006c4c3001b0034007c003001f06c4007cb45001f0f4c007c229001f2d24007c00f003720dc00dcb3300372cb400dcb4700372c9c00dc5210037148c00dc8070037188c00dc3a1003718ec00dc32700370e7c00dcb3f0037187c00dc64d00370b7c00dc2ab0f25003e001800f968e003e0d8800f9692003e59a800f8ada1702006c4c30575002e1b78180800f003459f40038016000e3c78003856a000e59380039636000e5a48003800e000e001800f81ce003e068800f8c76003e055800f822a003e08c84448007002c001c00700071e3c001c2b50007202c001cb3f00070144001cb3d00072d1c001cb1b00072d24001c78f00070c34001cb27000708a4001cb2d0007218c001c003001f0d74007c0ab001f0ccc007c4c1001f1704007c8a5001f006c007c29f001f108c007ca0f001f285439240078016001e3c78007856a001e02880078926001e23f80078912001e0078007875e001e1cf8007804e001e0018007967a001e59f8007914a001e1148007965a001e30f80079636001e5a48007968e001e4378007800e00ae3c5802b8f1a00ae260802b8b8200ae59a802b8ad200ae077802b8f4a00ae157802b852e00ae104802b83c200ae027802b82fa0a7a013c00b004f08a4013cb2d004f1e3c013c00f004f0e7c013cb3f004f187c013c3af004f124c013c2b5004f0144013cb3d004f000c013c007004f1e2c013c78d004f037c013c0e1004f1314013c58d004f2cac013c99d004f1304013c07d004f2cd4013c60903d9003e005800f8f1e)) (q (ReplayFast.packedGroup 6 0xbc002c005168d01560668055805a015602d8055968a0156042805580aa020e08d80838bee020e335808382ca020e0418b4680ab053402ac22900ab033402ac02d00ab023c02acb3f00ab025402acb2b00ab192402ac1bb00ab016c02acb4500ab021402ac6ef00ab07fc02ac0c100ab207402ac49300ab06ac02ac09300ab156402ac5d500ab17dc02ac5f100ab066c02ac0a300ab165402ac1ed00ab1a4402acb3500ab17ec02ac05501e1028e06680a385be028e18380a38bc2028e26d8b48811f016c047cb45011f0334047c085011f06ec047c08f014707fc051c1ab0985023e0a6808f80c6023e0e8808f8452023e0a6808f8dde023e2c6808f805a023e066808f80da023e08d808f80c6023e348808f8bee023e595808f826e023e051808f848e023e0d48474810b08a4042c14d010b06ec042c6ef010b1a24042c975010b257c042c96b010b2cf4042c867010b1234042c483010b2074042c093010b07b4042cb350cd1020e0dd80838926020e0ff80838236020e3058083839e12da02dc14d00b700b402dc0cd00b71bbc02dc2bb00b72d1c02dc05b01072cbc041c1bb01070014041c4cb01071e24041c60f010704d4041c15b01071204041c11b03fd016e0a6805b819a016e377805b8006016e017805b911a016e307805b8dd60cda016cb47005b03dc261401f800a007e07b84c2800b007c002c005005b0c2c0ab401f8926007e016801f90ce007e59e801f97de007e5a2801f85761dca002c02d000b0fe4002c005003f2d1400fc2bb0e4d00160dd8005805a0016002801f80b6007e01b801f8106007e1fc801f8dca007e59e801f92ea007e0c9801f92da007e009801f803e0cda041c0030107006c446405b829a016e002805b8376016e016805b87f2016e01b805b830e016e37a805b8dde016e43f805b866e016e1a7805b8fee016e31c805b8026016e59e805b80b6020e047808381060216451808580ae02161558085813a04fa041c14d010706ec041cb3f0107093c041c9670107256c041c3f90107061c041c4290107049c041c5f301071d94041c0df01071774041c76301070214041c6b901070574041c1610107020c063c1511059021611480859656021659f8085912602161268085810a1e9a047c3f9011f061c047c1bb003d02160f986d880b708a402dc14d00b700b402dc3f900b7061c02dc6f500b71bbc02dc02500b710a402dcb2b00b70d3c02dcb3d00b71fdc02dcb3f00b7224c02dc1bb00b7093c02dc96700b7256c02dc01300b70cdc02dc87f00b7021402dc12700b717cc02dc76500b7037c02dc5dd00b71ddc02dc6d100b7016c047c24d011f1b64047c20f011f0764047c375011f0c0c59a4085829a0216016808587f202160c380858dde021637a80858376021631c80859146021602b80858556021604e813e80af148c2614025875a10fa00fc05f003f1b4400fc81d003f006400fc08f003f009421f4005829a0016016800587f2001602b8005830e001637a8005800a007e59e801f90ce007e283843e800b0534002c229000b06ec002c02d000b0fe4002c057000b061c002c6ef000b10a4002cb2b000b0a2c002c639000b1bd4002cb25000b00dc002c95b000b259c002c10f000b0214002c005003f183400fc147003f2d2400fcb33003f2a8c00fc0d9003f1b6400fc0c7003f116c00fc145003f04dc00f40d9829a036601680d987f2036621480d9965603660dd80d9806e036606f80d988be036626580d8800b08a4002c14d000b061c002c429000b2cac002c1bb000b18e4002cb35000b0dd4002c633000b1b64002c0050287037c0a1c45f028704ac0a1c52302870aac0a1c09d088902160a68085964a0216016808592ce02164ad808587f202160c380858dde02162148085965602160dd80858026021619b80858dea021601b80858d7202160ae808582c2021609f8085893a02160238085804a02160378085810602162618085872602160a880858a460216445808588ca02164168085807e0212087c14d021f2074087c25b021f043c0a1cb3502870dd40a1c74702870584416410f866e043e306810f828e043e168810f9692043e599810f84e2043e14e810f8cd6038a02dc14d00b7016c087c187021f1ae4087c161021f023c087c21902bd015e59280578376015e01b80578b5a015e02b810f8126207202bc14d00af00b402bc1bb00af2c9402bc03700af223402bc10f00af16b402bc3f900af064c02bc15700af05a402bcb3d00af256c02bc97500af259c02bc42900af18e402bcb2b00af05ac02bc14300af117c02bc05702e303640b8c52302e32d240b8c63b0889050e1148143806e050e0bc814383da050e2818143966a050e17d81438c1a050a0b5c22902d7064c0b5c1bb02d70fe40b5c20902d7049c0b5c12502d70acc0b5c0df02d7039c0b5c17902d7140c0b5c44502d7007c0824169837605a60b485c0821f08a4087c9c1021f235c087c193021f024c087416987b605a62438169889e05a6026881e80af053402bc0df00af237c265402d82ba00b601b802d805a015e249805789220592016c037005b0574016c02d00af0594041402d805a015e02b8169968a020a02bc1bb00af1b9402bcb3d00af285c02bc14d00af143c02bc03700af057402bc1bb00af07fc02bc6e500af2cf402bc08300af) (q (ReplayFast.packedGroup 6 0x1e63358079864e01e616c8079895a01e62f0879a80d32cbc034c00300d30a8c034c17b00d32cd4034c28100d312b4034c5750b810176597805d800601760bd805d827a0176307805d907a017631e805d853a017614f805d966a0176290805d81c201760f2805d9656017617a805d829e0176115878080a30a8c028cb2f00a3000c028c17b00a302ec028cb3300a32c6c028c03700a3032c028c00500a3061c028c0d900a3216c028c42900a32cac028c11b00a3053c028c78100a30cbc028c05100bb1fdc02ec34f00bb2cfc02ec89300bb0174034c24300d30874034c76700d31704034c81100d30a6c053405d968e017659a805d8c3a01762918059968e01660c380598fee016659f80599126016659780598236016604f80598f02016603a8059888a016621f80598ece016631d8059807e01660b080599146016603e80598142016612a8059814e2042028c785167900b6073802d81a200b62f0802d814a0662014c079005301ec06740278006009e087813c804300a4010c71100432d14010c0bb004304cc010c6eb00430084013c169004f007c013c157004f009c016cb35005b0a4c016c091005b17ac016cb3d005b00b4028c113167d00b6249802d965e00b6016805180b21962013c4c9004f130c013c021004f05a4013c01f004f2cbc013c711004f02ec013c029004f0144013c157004f009c02ec6eb00bb2d1402ec13300bb06a402ec2e100bb01a402ec4af00bb11c402ec82d00bb023c02ec77d00bb096402ec25d00bb28e402ec05d167d01a65978069800a01a63888069968a01a605d8069844a01a6111806980d2022e0d8808b967e022e089808b967a022e025808b8142022e5a4808b821a0552034c72100d308dc034cb2b00d304342144021804e008605d80218e2200865a280218266008601480219086008641b8021910a0082028cb4500a301442884059832a02a2016ca430dfd00a633584c2804f02ec013c13d004f00b41e94021830e008604580219692008659a8021830e00863078021800a00863888021968a008605d80218052008607c8021887e008646980218886008605e8021804e0086312802184ea00861f78021825e00860b1802189d6008602c802180d20086010841881172d24045c60f01170014045c71101172d14045c0bb01170e9c045cb3d01170244045c2cb01171c4c045c0ef011710b4045c41301171784045c12b0117166c045c523011505a659b816981760dca0b1c60f02c720dc0b1c88505e504ce087813382d204ce016813c8247043c091c39f0247061c091c7f702470c9c091c4ad024702942e0408d8376023605d808d96660236151808d8c1e023642d808d82460236046813381c204ce2f08133965604ce16f8133829a04ce2e08133908e04ce0f281338c8204ce59a8133822a04ce08c8133907a04ce0c2813391c22d22091c8ad0b810236307808d8376023605d808d96660236151808d8dba023614f808d839e0236044808d8c7a02360a9808d908e0232088c1bb02230334088c2a3022302ec088cb33022304cc088cb2b02230534088c6e5022302ac088c00302231c44088cb45022304f4088c187022304fc088c7f7022318e4088c43f02232cfc088c3af0223228c088c5c10223015c088c67702231644088c2ab022306a4088c88b0223037c088c41702231774088c47302231974088c77702232b2c088cacf02c5042606881098e2204265a28109803604260dd8109803e042608c8109895a04260848111966a04462ba85c08213000c084c4b302132ccc084c2e90c8103fe01280ff873203fe33380ff825603fe0d6844480df183c037c26b00df205c037c06f01ff021c07fc0ff02130814084c2cf0213210c084c541169101be135806f837601be177847c8023043c008c18700231c44008cb45002321b4008c66b00230424008c43f00230eb4008c13f002301bc008c00500232cd4008c123002305cc008c5eb00232a8c008cb3300230b2c008c8610023000c008c523002301d4008c1610023228c008c3f5002319dc008c591002316ec008c2ab00230b1c008c2c900230a34008c415002300441c9408b8c1e022e2dd808b9666022e442808b811604420d9c15b04c505060498141829a05020d8c143058106b620481ad8bc206b620881ad882a2d2a0d4c423168d03a659a80e9810a03a20d1c309066d0536145814c80fb01f40a64099813205320acc4bb0299032e065814c829f05640a640e5829e0396072814c810f021c0a641a184520b520cfc14f033f0e440a6419b829e0d1a07cc0f9029904fe09f814c832f12ec0a64193829e1fc20c8c14f076105261148148830b08a41db417f8a8a05320bec627029905ee297814c82f308a41bc4177891605320bac22907d105ce1ba814c82e308a42d0416b845214a20b4c4bb0299057e268814c82b726740a6415184521b620a2c9950299050e30f814c826f266c0a641358c2e053208dc6150299043e37a814c81b31bcc0a640c78dd20532051c6ef0299025632a814c811f1adc0a640858d460532041c69b0299016e11485f080ab08a436b402f80c60822016c193005b20dc016c843005b2cd4016c60d169100160a68005800a00b6597802d8dde00b6066802d800600b6446802d8c1e00b6017802d83260cda002c14d000b00b4002c055000b) (ReplayFast.packedGroup 6 0x261fc800987e6002659e80098e22002600a800984d20026597800980060026010800980ba00260bd8009968a00263be8009813e00261978009801200ce30e8033966a00ce3a2836680130fcc004cb3d00130fac004c66b00130434004c521001302f4004c24300130284004cb3500130024019c03f006709ac019c451006700cc028c245088501265a480498382012625680498ad61702016cb2f005b000c016c02d009300845a3402d965e00b6001802d82f600b6388802d968a00b600a802d80a200b659f802d828600b63be802d813e00b6016804980da0126035804980c6012659e8049965601260458049912601260a780498dd60126024805986e601661e980598c1e0166063805981b201665a38059887e01663b38059807e016605080598b820166408805983ca016610e8b3480932d1c024c00500932cbc024c00300932cf4024c71100932d14024c15700930c2c024c13d0093015c02c402d965e00b6001802d80a200b659f802d82f600b6002802d802a00b6024802d8dd600b633b802d80d200b61b9802d80ee00b600a802d965e00b6001802d828600b606f802d82d600b6375802d805a1112034cb2f00d3000c034c17b00d301f41044051965e0146001805182f6014600a805180a201a6034807980f2023e104808f8dd601f6002807d824e01f6159833680f32cbc03cc00300f31c4403ccb4500f3005403cc3d300f3065c03cc18700f30e7c21f4069965e01a600180698e2201a65a28069802a01a608a806980d201e60cb87f680d30454034cb4700d3068c034cb4900d30174034c10f0fed01465978051800601460bd8051800a014600a80518092014602880698dd604aa028cb2f00a3000c028c71100a32d14028c01500a3042c028c05100d3065c3fb405180a201a60878069873e1272028cb2f00a3000c028c13d00a3183c19b4049800a01260928049825201263c3829e802b0054024c06900932d1c024c0ab0093035c024c0bb00930a8c024c05d0093043c028401580d200567e88015806e00567388015817600567078015854600566fa80159b4e0056599801581da00566bc801586a6005636a80159c0a00563db8015819a00566668015820200562828015832200566b680159b0200566ce801588aa005670080158f5e00561e080158ede005600a80498786012639d80498e2201267df8049965e0126001804982f60126055804981ae012603c80499656012608d8049829e01263c08049865e01260478049845601266c680499b2e01262f380499bfa01263d58049877e01262928049845a012675d80498f9e01260e58049815a012659e80499d8201260548049809201f659a807d9c6e01f61bf807d82fa01f6238807d8aae01f604d807d8e9e01f6081807d9d6201f60c9807d9dce01f6763807d8b1601f6771807d870201f61e6807d871e01f6318807c815302b4054cb3d015302ec054c2a301532ccc054c0cd01532cbc054c0030153035c054c0ab015305ec054cb47015301a4054c07901532cac054c7810153053c054c10f0153009c054c96d0153059c054c60f015302a405cc5c1017304e405cc1e501732cd405cc9c501f902b659780ad800602b60bd86e480932d24024cb4700932ccc024c26b00930c54024c56d00930be4024c313009300a4024c2b700930124056c63b015b04fc0a440a9821e02a606d80a982e202a614f80a9902611ea047cb2f011f000c047c2a3011f0334047c0d7011f02ac047c0bb011f2ccc047c17b011f2d1c047c069011f01e4047cb2b011f1e04047c14f011f3f44047c037011f39c4047ce0f011f37d4047cda7011f03b4047cd79011f0d4c047c6d5011f3814047c7b7011f3334047c101011f1414047c191011f35b4047cd81011f3674047c455011f3804047c7af011f0f04047c76f011f0054047c3c3011f1cec047c711011f3efc047c0ad011f1484047c61d011f2cd4047ce37011f0dfc047c17d011f1d4c047c471011f1f04047c557011f0bf4047c09b011f040c047c22d011f3aec047c193011f3b9c047c7cf011f162c047c1cb011f0e04047c38f011f18c4047c189011f3b8c047c3cd011f02bc03e408b967e022e09b817e80fb2d2403ecb3d00fb3b0403ec74f00fb0ed403ec6d300fb0f2c03ec23300fb067403ec07d01171d8427d407d9d8201f659e807d83aa01f6381807d969201f60ef807d817201f64b6857680f3018c03cc0e100f30a7c03cc12900f30aa41044069968e01a605d8069854601a60668069965e01a6055806981ae01a60348079821e01e6013807980ba01e65a48079968e01e65c58079838201e62568079915a1702034c3f900d32d1c034c2a300d32cbc034c00300d305ec034c0cd00d302ac034c0bb00d30fcc034cb8b00d32cf4034c07d00d32cac034c11b00d31e04034c06900f301e4045c32f0117090c045c13d01170174045c81301172d24045c05b01170704045c5db01171764045c3a311a501f6599807d80c601f610a820880f3036403cc0c700f3033403cc3f300f32e2c03cc3f900f32d1c03cc0bb00f30a8c03ccb2f00f3000c03cc14f00f31e0403cc06900f311c403cc0fd00f30ebc03cc07900fb2d2403ec1c10e7d01e61f98079967a01e61f0807987f201e60018079854601e60bd80798e2201e605d8079966601e6055807984be)))) (q (q (ReplayFast.packedGroup 6 0x2942e040018126000608d8001828600065958001967e0006070800180c600060e18001805e00061cf80018002002e020800b909a002e10a800b83ce002e0f1800b8706002e00e800a804f0054013c2a3004f2cbc013c003004f00b4013c021004f2ccc013c049004f0144013c0270067046c019c00100672cac019c6230639009e00a80278092009e5978027805a009e0138033854600ce0018033804200ce019803d966600f6135803d8c1e00f6006803d8b8200f602b803d83ca00f62dd807080670054019c05100670124019cb2f006700b4019c0270067043c019c00300670084019cb3300671c44019c00700672cd4019c83d00672d24019c033007b29ec01eca7f007b003401ec03d00b3188c02cc3a100b312b402cc05900bb0c745954059968a01660c2805985be01664ac8059855601662f08059907e016629180598646035201ecb45007b071401ec521007b05bc01ec739007b00f402ccb3d00b30c5c02ccb2b00b325b402cc06100b3208c02cc1a7030900ce00a8033806e00ce7388033965e00ce0018033805a00ce0108033966600ce0768033800a00ce6668033820200ce2828033832200ce6b680339af200ce6c08033854600ce6fa80339b4e00ce707803386fe00ce2ab80339c6e00ce59a80338ea600ce0be8033813600ce0c980338b1600ce1c08033871e00ce3188033831200ce04b80338daa00ce70280338f6e00ce6ce803388aa00ce70080338f5e00ce1e080338ede00ce28f8033878600ce39d80338f8200ce17e80339d7600ce3e78033845a00ce75b8033830600ce0138033907a00ce0288033806601667778059969201661cf80598a1a0166274805989d6016630780599666016638880599f7e01667e88059801a01662e0805983be01662ce80598b4a0166032805989e6016632f80599db2016676b8059895a016624480598a4e01661bb80598a6601662dd8059830201660f3854680670e7c019c04900672cbc019c02d0067009c019c10f0067000c019c02100672ccc019c0070067290c019c8f500671434019c4c500670224019c03300b3071402cc521052901460248051965e01460168051804e01460878051800601460108051966601460028051854601463888051968a01460038051967e01465218051826e01460068051898a0146044805180a201662868059806601660e280598a420a52028c13700a30ebc028c3a700a310f4028c43b00a31004028c0a700a310a4028c59100a30bac028c9d500a32cac028c8a100a303d40bc4049965e01260168049804e012642385c0807f067c0ef4033855e00ce26a80338c4600ce061803386722d2200acb2f002b00b400ac711002b2d1400ac003002b0054019cb3d006700cc01fc027007f065c01fc60f02ad00ce375834e802b00cc00acb3f002b005401fcb2f007f00b401fc711007f2d1401fc003007f009c01fc197007f183c0ab40338e2200ce5a28033965e00ce0168033800600ce019803f804e00fe0cb803f8c1e055a019cb2f006700cc01fc02d007f1c4401fc091007f0b2c01fc003007f008401fcb33007f001401fc6eb007f130c01fc523007f012401fcb35007f00fc028c239165501265978049805a012600180498dd601260108049966601262288049828e01263aa8049801a0dca01fc6eb007f2cbc01fc143007f024401fcb45007f03cc01fc18d007f2a7c01fc3f9007f2d2401fc075007f228c01fc651055500ce07b8646802b2cbc00ac02d002b1c4400ac003002b2d1400ac6eb002b0e7c00ac7f7002b0fe400ac7fd02c9003645685c080130c9c004c59f09e5001e00380098cd6130a003c711000f2d14003c01b000f2cbc003c003000f0054003c00700131c44004cb4500130024006c033001b00fc006c10f001b0564006c96d001b0034024c5d500930264024c493009310ec284403f965e00fe001803f802a00fe004803f800e00fe388803f806600fe01f80498092014659f805187f201462ea80518926202a024c71100930054024c03f00930fe4024c5d50093124c024cb2f0093000c024c0090093050c024c71f065d00fe00a803f965e00fe388803f968a00fe001803f8dd600fe003803f812200fe002803f801200fe0bb803f965600fe031803f809200fe59f803f828600fe385803f8efa00fe04f803f80b200fe158803f807e014655580519542014202cca9f00b32aa4028cb4900a32ccc028c4f90af900fe59f803f828600fe153803f8d8600fe0a2803f887e00fe0af803f807e0032019c6eb00670244019cb4500672cbc019ca170067003c019c53f00670124019cb3f0067050c019c913006700cc5464049873e10fa003cb2f000f000c003c009000f05dc003cb2b000f2cf4003c495000f1c7c003c32f000f024c003c143000d00ce125862080130024016c711005b006c5a24009965e00260018009801200b6599802d80422d1a004cb2f0013000c004c17b00131c44004cb4500130054004c02d00130fe4004c0090067045c019c11f006707fc019c1ab052900263888009968a002600a8009965e00260018009801200ce0878033832e00ce5a38033965e00ce0018033804200ce02e803383462d22004c02d00132cbc004c003001305ec004c00500132d1c004c02100130124004c0090067046c019cb2b0067018c019c2150411) (ReplayFast.packedGroup 6 0x660518019830e00662c88019855600665998019813a001a00ac711002b061c00ac001002b002400ac013002b028c00ac10f002b17dc00ac523002b02ec00acb33002b228c2c84013830e004e05180138d7a004e59e8013942e004e00d80138002004e0dd801387f2004e0058013801e1de2005c2a300290026388800980360026004800b87f2002e0058013801e004e00980198926005618c85d48027002c009c001002706ec009c50f00270e6c009c49b0027073c0d7400f87c2003e000800f8376003e151800f8176003e0e7800f9666003e36e800f85d2054a005c001001706ec005c11900170424005c2090017013c005c1ff00171b44005c04d00171224005c2af0017121c2e0400980ae00260878009800200260dd8009814600260c38009804a002600980098012002e05d800b811a002e599800b8222002e02f800b8da2002e40e800b9146002e00c800b8b22002e07f800b835a1102004c10f00130004004c1a500132cf4004c1870013028c004c1bb00131c44004c01300130094004c0570013006c004c01f00130024005c0d100171114005c43f001718ec005c39900172d24005c00b001f041c007c4c3001f19ac007c289001f0244007c04b001f0b2c007c2c9001f183c007c047001f052c1c9400b821e002e051800b830e002e093800b813a002e45185e08013028c004c187001304ac004c10f00130004004c057001306ec004c44500130274004c4c3001303dc004c63900130aac004c29b0b81001e00080078376001e3888007803e001e05d8007800e002609d8009801e00261658009827e00263c48009910a0c3a003cb45000f00ec07140058ca200160e080058f260aaa000cb4700030004002c66b098500067e88001965e00060168001800a000601380018e2200060048001869e000600e8001800e00060018001804200065998001802a000615180018002002e6bc800b9bea002e01b800b9ce2002e2e0800b805e002e019800b967e002e1cf800b8fee002e193800b8102002e1f5800b814a002e00580358cee00d62f080358b7600d61378035811200d607d8035853e00d6311803583fa00d61638035806a09fa019c1a900672cf4019cf5f00672ccc019c0ed00673334019cfbf00672d14019cb2f0067290c019ca47006728ec019c03f00670fe4019c03d0067097c019c2b1006700cc020c57500832cd4020c07f065100ce33b8033814e00ce03180338ce600ca01ecda7007b2cbc01ec03d169100fe0d4803f967a00fe7af803f966600fe076803f999a00fe6d3803f965e00fe214803f888a00fe3b3803f853600fe595803f814e00fe449803f806600fe507803f902200fe12a803f8b5600f620f803d8ada00fa017c03d005f0074017c027005f3d7c017c015005f35e4017c2a3005f37d4017c037005f39c4017cb2f005f000c017c02d005f0084017cb33005f03b4017c005005f3334017c711005f3efc017cda7005f3f44017403d801200f600e803d804e00f600a803d854600f6597803d800600f6016803d804200f6002803d800e00f6521803d807a010659f8041966a01061cf80418fee010641e8041864e0106005804183822d22004c01d00132cbc004c007001300b4004c0050013000c004c02100132ccc004c01500130a8c004c02700130004004c18700132e2c004c13d0013183c004c04100132cfc004c39f00130c9c004c04900131704004c50d001322b4004ca3900132904004c03d00132cd4004c83d00132d24004c00900a3104c028c63b00a31784028c52300a30f1c028c08900a30d2c028c34d00a30abc028cb2b00a30b8c3544049804e012659780498082012659f8049873e01261938049805a01260018049830e012609e8049803a012600a80498546012601080498b82012601e80498b4a1ea2020cb2f008300b4020c0030083061c020c13d00830074020c02700833d7c020c015008335e4020c2a3008337d4020c037008339c4020c02100832ccc020c0ed00830014020cccd00831c44020cfbf0083001c020cda70083290c020cfd1005f00f4017cb35005f20f4017cb49005f077c017c41f033d0076597801d805a0076001801d803a00be0c3802f827a00be42385c0803b001c00ecb2f003b0074017cb3f005f3f44017ca43005f3e84017ceed005f1c44017c02d005f0014017c003005f0084017c015005f0a8c017c027005f3d7c017cd79005f37d4017c037005f39c4017cfbf005f2d14017c34f005f2cf4017cec1005f00bc2e04033965600ce59780338cf600ce25a803382da062a017c221005f2ccc017c0ed005f3334017c101005f1414017c191005f35b4017cd81005f383c017cda7005f2cbc017c571005f15cc017c569005f19dc017cb35005f38dc017c37f005f2d24017c131005f018c017c17d005f155c017c19b005f2cac017c0e5005f019c017c09503650076013801d802a0076151801d965e0076001801d805a0076010801d96660076002801d873e0076193801d803a00be0178033830e00ce3fb8033801600ce2e0803380f600ce1378033819200ce33b8033853e00ce0fe8512805f2cbc017c02d005f000c017c13d005f211c2e0401d804e0076597801d873e0076193801d805a0076001801d81ce0076068801d801600763fb801d830e007609e801d908e0662005c4ad0017)) (q (ReplayFast.packedGroup 6 0x130c005c66b001703dc005c523001706ec005c02500172cf4005c01900170074005cb3300171c44005cb4500172c94005c52100172cd4005c00d001709ac005c00b0ce10076388801d968a0076592801d81760076025801d907600763c4801d812200765a4801d966a0076307801d910a007614083248033008400cc003003306ec00cc4c30033148400cc01f00331c4400ccb45003312dc00cc11d00332cd400cc019003b006c41d40198e2200665a2801980360066599801980320076010801d800600760dd801d8da20076261801d8a460076290801d81ee0076014801d804e00761c4801d8ad20076247801d801200760c7801d803a00b631d8882803b008400ec003003b130c00ec521003b06ec00ec711003b006400ec4b7003b047400ecb35003b124c00ec6d1003b009400ecb3d003b19ac00ecb45003b0074016c0e9005b20cc016c831005b020c016cb01005b116c41f40279666009e0a9802790d2009e32080278512009e08387b28033008400cc003003306ec00cc81d0033024c00cc6d10033009400ccb3d0033130c00cc521003303dc00cc66b00331c4400ccb4500332d2400ccb1b0033012c00cc019004f2ccc013c027005b081c016c47f005b00b4017c153005f0abc017c0df005f0a24017c0d3005f016c009c1b90027020c009402d800600b60dd802d890e03aa013c4c3004f000c013cb33004f06ec013c521004f188c013c48701d500960dd86e48043007c010c021004b0f4c012c08d0279008e3078023890e008e0cc804280431c44010c01b1689007600f801d8e2200765a2801d80e6007641e8019966a006610d800d9666003659a800d84d6003659a800d803e0036388800d968a0036150800d81c20036595800d800a003600c800d827a00363c4800d80060036151800d825a0036290800d8022003200cc71100332ccc00cc0af00332cf400cc31900330a8400cc0df00332d1400cc0e100332cac00cc0050033053400cc05b0033039c00ccb350033183c00cc087003301bc00cc0770033077400cc7550033004400cc2cb0033187400cc2a3012100260048019890e1702004c71100130a84004cb4500130384004cb2b00130014004c0030013002400cc0c51691002e058800b966a002e203800b8ae6002a00ac493002b07ec40640118a4200460dd80118542004615780118022005608380c080272ccc009c66b002706ec009c2a100272d14009c0b500270774009c3bb0027171c009c20900272cf4009c4930027041c009c45b1019002e00f800b8006002e06e800b827a002e307800a80231484008cb330023171c008c623017d003659a800d816603c2005cb330017084c01140078376001a004c71100132d14004cb1b0013007c004c073001306ec004c13d001322c4003c60f000f20f4003c63d000f2cd4003c2a1000f19fc003c1e5000f1484003c23d004500163888005803600160048005800a001e073800781a2001e00580079666001e00080078376001e01d80078176001e26180078cd6001e0718007820a001a005c00b001b2cd4006c001001b0044006c319001b028c006c005001b0344006c0e7001b1c44006c10f001b061c006c00d00272cf4009c013002b12b400ac5e1002b238400acb49002b012c00ac5c1002b16ec00ac4ad002b15cc00ac4c3002b148400ac623002b00e409f40138016004e59a80138aea1702006cb35001b06ec006c3f3001b01ac006c873001b0f8c006c127001b15d4006c7d9001b1014006c2f7001b0acc1ed400b8002002e0dd800b801600363728b3c80170014005c0d10017002c006c123167d002e009800b9692002e388800b8036002e004800b800a002e073800b81a2002e008800b801a002e50b800b81be002e000800b826a002e449800b802a002e0a8800b8106002e042800b88b6002e00580198cfe006633580198842068200acb49002b285c00ac001002b06ec00ac0a3002b061c00ac145002b057400ac15b002b058400ac5c1002b130c00ac421002b012c00ac521002b0ab400ac015003319dc00cc57110990056068801581c20056073801581be00560878015830e00560368015823200562268015827e00564518015808a0056332801585c21d52009c0050027039c009c0d1002718ec009c793002712b409f400d8c1e003641b800d907a00365a4800d801a161a008c00500230a242614005801200160c380058e2200160518005803600160008005837600160088005802a00162fb8005853e001633580058a46001600c800596920016002801390da004e1f3801380260076018801d9666007631d8006800b0004002c5f7000b148c002c187000b043c002c0a3000b006c002c021000900660c380198146006600080198e2200660dd80198036006600480198022006635e8019967a006600a8019853e00662fb80198cd600660258019966600660098019840e00661548019801e04aa009c01307cd005607b84c280270aa410340118022004e07b84c280230004008c1bb0023061c008c7110023028c008c0090023004c008c125002307ec008c12b0023043c008c6bd00232cf4008ca170023006c008c01f002318e4008c5f700230a7c008c66b00230054008c7790023259c008c019002313e4008cb490023038c008c63d002302dc008c01110a1006629180198cd6) (q (ReplayFast.packedGroup 4 0x1e595800781c2001e03180078656001e0298007801e001e0d586868007002c001c003000f021400940038022000e0dd80038042000e1c480038012000e1508003831e000e00680038986000e07b80038032000e00f80038cd6000e2918003804a000e59e8003803a000e59980038052000e00180079066001e003802280271c44009cb4500270064009cb250027130c009c66b002706ec009c02500272cf4009c02100270044009c00d0027002c009c00900270a84009c3890027063c009c08300270484009c859002705844184011837600460048011803e004626180118cd6004607b80118a4600460128011967a004600c8011803a004659980118a42054a004c00b0013007c004c4c3001319ac004c0f70013148c004c1bb00130094004cb3d00130064004c01d00131c44004c0210013000c004cb4500132c94004c1410013037c004c28900130154004c05b00130024008c01300210036005800d803e0036261800d8cd6003607b800d8a4600360dd800d804a003659e800d8032003600e800d96660036388800d80420036001800d968a0036592800d82820036290800d84d60036015800d8ce2003600b800d80120036595800d81be0036083800d83de003602a800d80b6003600a800d837200364ad800d92ce05d2005c01f0017) (ReplayFast.packedGroup 1 0x93e00060008003968e000e3888003968a000e2618003800600160c380058146001600280078036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000100001000000000100021002100000001121020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000100001000000000100021002100000001121020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000100001000000000100021002100000001121020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 53, 56, 60, 92, 97, 108, 113, 128, 168, 188, 252] 0x1000000000000000100001000000000100021002100000001121020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j2.mp hpred)
