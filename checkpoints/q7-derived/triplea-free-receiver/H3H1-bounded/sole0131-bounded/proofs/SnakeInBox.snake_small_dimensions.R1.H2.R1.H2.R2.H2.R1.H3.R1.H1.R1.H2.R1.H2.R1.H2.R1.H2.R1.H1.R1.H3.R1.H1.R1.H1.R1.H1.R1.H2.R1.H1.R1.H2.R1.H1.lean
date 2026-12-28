import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x70060)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32c4584b)) (.fork (leaf 0x10616f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d474879)) (.fork (leaf 0x16a2b452825) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x15226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x1822f4588ad)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c23746689d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc21741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1622a444829) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e22c4380f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb45612c0)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x400608be1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23bc58871)) (.fork (leaf 0x17626c4981b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11221404805)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a24446885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x2023e4788e9)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c237c4f85f)) (.fork (leaf 0x14e23c44887) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x16a2cc51893) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f21e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19216428849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d62b45588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11c808)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1822fc5e841)) (.fork (leaf 0x1c61ac31823) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1762744d893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235464899)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x790da1ac35061092)) (.fork (leaf 0x17a2b45282d) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1ca38c51863)) (.fork (leaf 0x19626c4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1131c5)) (.fork (leaf 0xe21a424829) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1161f5)) (.fork (leaf 0x1c629c528a3) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14a23444885) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x19231c24847)) (.fork (leaf 0x1e230458891) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b635469853)) (.fork (leaf 0x10a177) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xd212423845) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xb7567236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x19a32462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc958b240))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b458871)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12223c0880f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1e43b857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d22a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15a2344280d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xb1d5c2b6)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6e861)) (.fork (leaf 0x15226444885) (leaf 0x130830))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2d459835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x5a034)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e25c43817) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xbc5712e0)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13e2744d893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0x10817b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7f07e)) (.fork (leaf 0x17a2c45682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12581a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023e46c879)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xd219424829) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x14621c42883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e2304588ad) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1e238468851)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d2394648a9)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xb65652c8)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xde19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b474871)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x6a0940a805)) (.fork (leaf 0x1622bc5388f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a4538a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a27446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x119882)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xe21bc3584f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15a29451885) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x13222443885) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15229444885)) (.fork (leaf 0x17a2d4598a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x4c018)) (.fork (leaf 0x1762ac4582b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xbb56f2dc)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 3 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822f458841)) (.fork (leaf 0xea19431825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23846c899)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf35df258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2a04c02803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e2a453827) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x132834))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ee2dc59837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1ae32463887)) (.fork (leaf 0x1d21e434829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c629c51883) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3105209411021441004) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b634c49853)) (.fork (leaf 0xf21dc34859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc708c1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a454869)) (.fork (leaf 0x13e2644b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb8d6a2d2)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ca32462885)) (.fork (leaf 0xf21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c458871)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe218428849) (leaf 0x3a06c0a813)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2384688cd)) (.fork (leaf 0xf21dc33837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e18d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11a804)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1c43782f) (leaf 0x124818))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc6c879)) (.fork (leaf 0x16a2a452825) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c23746c8d1)) (.fork (leaf 0x15226448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1622b4548a5)) (.fork (leaf 0x1ea2d452835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x43)) (.fork (leaf 0x1da2b45588d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11d80a)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xc057923a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3c47786f)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x104a07) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x10714b) (leaf 0xf3)) (.fork (leaf 0x17a2c45688d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1a23346588d)) (.fork (leaf 0x108a0f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a29442825) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3103205409011221842008) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023c4608b1)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xf21a432849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x15229c14827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1c234464851)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1d22a444829) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a22444788d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xb55632c4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee1bc33863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5a09406805)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d432835) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10ea1b)) (.fork (leaf 0x1622a4538a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc7c8f7)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d232462889)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15229451885) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x14e25c47887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762dc59893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x116201)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2644b887) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbad6e238)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 3 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023045f841)) (.fork (leaf 0xd219431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc76871)) (.fork (leaf 0x1762744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15a2944682d) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16e2a453887) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1ce38c51863)) (.fork (leaf 0x15a23445885) (leaf 0x107607262))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21c434829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18a29444885) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe21a428849)) (.fork (leaf 0x16e2d4598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc3a859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424847) (leaf 0x2023fc788e1)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10415f) (leaf 0xb8569236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21a433849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a468871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x15e23c1780f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1a233464891)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1d22a453829) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744680d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x19e3346584b)) (.fork (leaf 0x1de1c437867) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16a2a452885) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023846f8d9)) (.fork (leaf 0x13222442809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2d452835) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10d197) (leaf 0x13683c))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xbd5732e4)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646a859)) (.fork (leaf 0x10c17b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ba3446684d)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x10413f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15229c51827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xf21c434829) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1e2304588a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1131d1)) (.fork (leaf 0x105177) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ca334648c5)) (.fork (leaf 0xee19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023c476871)) (.fork (leaf 0x17a2744d81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd212414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x105175) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023fc778df)) (.fork (leaf 0x1622a453889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1de39c718a7)) (.fork (leaf 0x13a2344280d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1de1c43786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15226444887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19a31446885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c69897)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x54028)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b817) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xbbd702de)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x20230458841)) (.fork (leaf 0xde1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c23644c859)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5209404805)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1f43c875) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e29c51827) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x108609264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023e4708d9)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1f21e43a869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424845) (leaf 0x2023e4788c1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xb9d6c2d6)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 2 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c24829) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214424811) (leaf 0x16e25c1b817)) (.fork (leaf 0x1822c4578a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12789e))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x15229444829) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1d239c648a9)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb3d60234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1c43782f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b452885) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x2023846c8d1)) (.fork (leaf 0x1922a448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x64048)) (.fork (leaf 0x1da2b45582d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xbe57523a)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3605009912c25044018) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c64899)) (.fork (leaf 0x10317b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x73)) (.fork (leaf 0x1622b45282d) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1da344668cb)) (.fork (leaf 0x10716f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46c879)) (.fork (leaf 0x1ca2b452885) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x400708de1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x104e02262))) (.fork (.fork (leaf 0x104159) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23744e85d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1c628c31823)) (.fork (leaf 0x1622b454891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c234464891)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xb4d622c2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 1 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x400608be1782e050040)) (.fork (leaf 0xd219c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4768e9)) (.fork (leaf 0x17626c4581b) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3a05406805)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1131a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2023fc788ef)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d2364648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x12e23c43883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x1d62b45582b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11c888)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2023045f8b1)) (.fork (leaf 0xea1a432863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13a26c4981b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1da3746688d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x15e2a453827) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1d639c71863)) (.fork (leaf 0x13a23445885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151c5)) (.fork (leaf 0x1d21c434849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x18a23444885) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc216428849)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c49853)) (.fork (leaf 0xf21dc3a869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1762bc568ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a454869)) (.fork (leaf 0x1a62cc4d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb7d68236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21c434867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x15229c44829) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xb255d2b8)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2a452825) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x19226444885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1622b45582d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x115623444))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbcd722e2)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1c619431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646a899)) (.fork (leaf 0x10a17b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1da2c45688d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1a23346288d)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23a46c879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13623c4688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17e2dc59897) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21c434849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x17e27c4b88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1151dd)) (.fork (leaf 0x14622c42883) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1822c454891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a626c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1aa334648c5)) (.fork (leaf 0xee19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e21c07807)) (.fork (leaf 0x1de2c45788f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15229c52829) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a27446885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb0559232)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16a29451885) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x15222443885) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x15a29446885)) (.fork (leaf 0x17a2d459835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b817) (leaf 0x114621440))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbbd70238)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 0 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x2023045e841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc74871)) (.fork (leaf 0x1762744d81b) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23846c859)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10a20c02803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1e43a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2a453827) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023c4708d1)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ae32463847)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c237c6785f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f21e43b859) (leaf 0x129822))) (.fork (.fork (leaf 0xb214424845) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762b45588b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49887) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xb956b2d4)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(up h 96 [94, 128, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 2 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19231442845)) (.fork (leaf 0xf21a433829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234458871)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1a624c29813)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc2b837) (leaf 0x12781e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c4380f) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11a884)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b63346584b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2a452885) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x2023846e861)) (.fork (leaf 0x19226448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc3)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11d88a)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 67, 7] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7c078)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e21c434851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e474879)) (.fork (leaf 0x1ca2d452885) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x400708de1b836050060)) (.fork (leaf 0x110189) (leaf 0x105603404))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a432829) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1e238468891)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16224447889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xb5d642c6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x17a2744d88d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x9a11406805)) (.fork (leaf 0x1622bc5588f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x119802)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x19231444849)) (.fork (leaf 0xfe1c43786b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x18e25c47887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1d638c35863)) (.fork (leaf 0x1762dc59833) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x42004)) (.fork (leaf 0x1762ac5182b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae2644b887) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xbb56f238)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023045e8b1)) (.fork (leaf 0xea19431845) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1c236464899)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1201c02803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1d638c51863)) (.fork (leaf 0x19a23445885) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1c2374688cd)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x19e32463847)) (.fork (leaf 0xf21a424829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c62cc538a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3105209411822042804) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf21a42c849)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1f21e43b875) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc788c1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23a464869)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10915f) (leaf 0xb85692d0)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa32462845)) (.fork (leaf 0xe21a433829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a458871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x19e23c2780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb355f2bc)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1c43784f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6c861)) (.fork (leaf 0x1922a444885) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x60040)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x114197) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xbdd742e6)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c619c31823) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x114a27)) (.fork (leaf 0x13a26c4988b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da374668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10613f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1d639471863)) (.fork (leaf 0x15626c4788b) (leaf 0x106605408))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023fc608bf)) (.fork (leaf 0x17e2dc59837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e438869) (leaf 0x122894))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1141f5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fe3846f8db)) (.fork (leaf 0x11a22442883) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xa213424845)) (.fork (leaf 0x1e22c454891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23c474869)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11b886)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19a32462885)) (.fork (leaf 0xce18c23827) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b468871)) (.fork (leaf 0x1ba2744d81d) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e22c0780b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1e43b867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2b446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c437867) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x15a2a452885) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x2023846f8dd)) (.fork (leaf 0x13224444885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1b23244c889)) (.fork (leaf 0x16a2cc52835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x5602c)) (.fork (leaf 0x1622b45588d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xbc571238)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23bc68871)) (.fork (leaf 0x17627c4d81b) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f236464899)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x9211404805)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d432835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1da394718c5)) (.fork (leaf 0x13a24446885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc708df)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12e23c44887) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762d459833) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f21e43a859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13225c49817) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xba56d2d8)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1aa33462885)) (.fork (leaf 0xf21c434865) (leaf 0x121892))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e2304588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc33857) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb4561234)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1d63346584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47a879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023846c861)) (.fork (leaf 0x1922a44c889) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x6604c)) (.fork (leaf 0x1622b45288d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xbed7623a)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c4190cc7919050c061808321860e3112180c30106430bfc61a430185fa0c061808c2485fb022417ec2fd182502266058089981a0216044808595d602162d6808595ce02160428aee8113022457742fb863e0bee17d8ce8863f336c18fc2cf19b90bee17d831f9996336217dc2bf05f70bec66442bf99760afe15f8cbc85f70bec18fc313063f005c18fccb7063f32e418fcca1063f328c18fcc4f063f315c18fcc73063f0c6c18fcc9b063b322418ecb3f19150c6e63c8c84802f0c4c00bc01718b90c4e189831b860e311a189c31306370bfc61b431386020c4e1898c2685f70bf417d430185fa0c061808c1485fb0bf418dc2b518010bf617e831b86320c6e17c831b97d60c6e5f6831b97c20c6e5f1831b97a60c6e5df831b97720c6e5908bba85f70bec18dc30106370c4c18dc01706370c1c18dc2ff0637327c18dcc790637321418dcc150637309c18dcc370637311c18dcc5d063731cc18dcc4f18ad005e00b831b860e312200bc01706370bfc61c40178626005e00b8c2886270c04189c31318310c06180831b856a300a180c2fd06030c045f842fd86320bf617e8bd486332f3418cc2b3179d0bee17d831998f2321a17dc2fb06330c4c18cc01706330c1c18cc2ff06330ad418ccc75063331dc18ccc6506330c6418dcc030637306418dcc29063730e418dcc490637313c62d431986020c6617e831997de0c665f8831997c60c665ea831982562f3a17dc2fb06330c1c18cc2ff0633005c18cc31306330ad418cc30106330bf418cc2f90633317c18ccc610633313418ccc49063330e418ccc290633305c18ccc190633302c18ccc0306332fbc18ccbf106332f8418ccbd70633007c18ccbb9177d0c4e15a83138626301215acbf9056b0ad45fd42fb860e0bee17d8c4a860f30f4183c003187d0bee17f82fb85f630ea17fcc2d05ff0aec61742fb802e0bee17d8c2a802f0c6c00bc313002f306c00bcc1d002f302c00bcc05002f2fe400bc01717f50bee17d82ff8636307a17dc2ff05f70bec60442ff860e0bfe17f8bf6860f0c64183c30717bd0c6618e831986322f2a18ecf97063b3e545db431b85f60c6e1898c0685f70bfc17dc2fb17e90bfe18382ff85fe2f72183c319060f0c1c5e443199f2a0c667c98bb486270bec189c30117e50bee17f82fb85f62f6a17fc30705ff0bfc5e343079f260c1e7c88bb286030bec180c2fd17b10bee17f82fb85f62f1217fcf9105ff3e3c5d842fd85f60bf617c8bc285f73e3c17dcf8d175d0be67c682f99f162eb2177c2ef1ead0bde7aa82ef96063d4a005c00b1c710b960058e3685bf002c71a42dd801638ca16dce3100172be471640098012002e5b3800a85b3002416ccb650015001e004800796c6002a002c005000f2d7c00342d3800a0b4e5ae800685a30014168cb5b000d0b3e00482cf9686002a001c00500072cec00340018002000e59b800285970004165cb3500050afe00082bf9666000a15dc00105772cc400142b580020ad6597800285670004159cb2b00050ab658282ad95f62c52150cb0305432be4589429995f60a665828b10851f2be4147cb03161d0a0e4f2800a84eb2784005426f935e002a123c9a7001508c6005823193260022116c00b045b26340044229926a001a112c933000d088e4988006844324bc003421f925a001a10ec92b000d084e49480068423249c0034203924a001a0ffc8f9000d07e647b800683ef23d400341df91e6001a0eec8ed000d076e475800683b323a400341d791c6001a0eac8e1000d074e46f80068387237400341c191b6001a0dfc007037f236400241bd800e06f646b80048377001c0ddc8d50009065e003819791a600120c8c00703232344002418f800e063e4678004831b22a4001418b8cba002a0c4c6590015059e32b800a82b3194c00541558ca2002a0a8c647000504ee2ea80068273174c00341378ba2001a09ac5cf000d04ce2e680068263172c003412f8b16000a096c567000504ae2af800282531194004412788c60022090c4610011046622f800882271174004411188b60022087c42f001104362168008821710ac004410988520022083c4270011041621280088207108c00441018842002207fc41f001103ce20e800881e3106400440ed882e0022074c4150011039e209800881c70024071c4110015037600480dd881e002a06ac00901ab103400540cf8012033e205800a81830024060c409001502e600480b9880e002a059c391000902c61c78004815f0e3400240ad86d60012055c367000902a61b28004814f0d8c00240a586c20012051c35d000902861ac8004813f0d54002409d86a6001204dc34f000902661a68004812f0d2c0024095800a02561a3800681270014049c345000d02461918000811f0c84000408d86320002045c1db000102060ec800080ff075c0004079826e002203ac135001101b6099800880cb04c40044063825e0022030c12d0011017e095800880bb04a4004405b821e000202cc1090001012e083800080930414000403f8162001201ec0a5000900ee05080048073026c0004037812e000201ac095000100ce00080338126000a017c001005f02440014029800200a60478002804b0004012c08d0005008600080218116000a00ec0630001005e0308000802b0174000401180760002006c0330001) (ReplayFast.packedGroup 6 0x2a34583423b84762bca2edc7f50bb71fb42edcaf30bb72bd42edc1f5047517664e985d9939a17562728b068ba7097457a45d195de17460a581c68b9f1d342e7caef0b9f2bb42e6c14b038d172e57685cb82b6172e0af85cb95ce171e2b886c68b8b2c242e2cad30b8b295c2e2c7f5159512761d48510879f12741e7c3cf160d0926577824995d6092607d82498492072a2e1c07d038d170657f85c1865e16fe153830c8b7b18f457545bb838e2bba2dccb070b73272c54645b781ee2baa2dac1c715dd16ce57985b38ea616ce40287ae85d30ba457e45b195d616c631e85b196e619022d7c9ff0b5f27ec15645ad893616b624e877a847308e457945a9940e16a650482ac8b4f182c2d3c6151619168e134829e8b432bac2d0c2990b43184431e44218d1610822cec49b0a2d166624d8518832b2bb40cac44d0329165e57385978b56165641785568b230cc4244458f95e6163e14382368b1b053c2c6c67915d916260a485888b1706545764589829e1dea211c53309210b9e57982e788461eba170c2e105cf0b9c2444587886e0a822c2c20b0b0b29143bd457b8cea1e1211bc23715e50cde5838337959e0cda015cae700572c9c015c02b15cd158e2b18ed68ac31584793456f8ac63b622b3c5631db515962b08f288ac73b4c2b1c2d31da91586791856185b23c922afcaf70abf2b442afcb090abf09c414f455b882e2bd22a9c2710aa72bcc2a9c2710aa709a42a9c2790aa72bd42a9c7530f59135626a8eea8aa31354776454f89aa3bba1e3cefb078f0f1c77e447b9e8211ee23d8f428a9b1f9c2a6c7ed0a9b1fbc2a6caf30a9b2c242a6c4b3046d152e3a6833c8a9312242a4c48d0a93039c2994547841e2bc22a1c63715d514ee1cb853b95a614ee584853b89e2145229cc3970a7313c428d453595ee14d65688535961214d6134829e8837001c20d453388de14ce23382a08a5f1f2c57a423f847e2bca292c9470a4b0ec457f451395e2144e24d820e86db0b4c1b644c99612132629e84c98992144e23782a083fb133c0fe40e18c3603860708af48a03207c57b436d87760db227bca450a2113d656984f596120bc6279851485db2bf4176c2ed05e32d54178424785da2bf2051c3d101472a34051c247014726fc15640a19612028605080a38146150226cca450a2507ee57a81fb95e607ee3b381fa83071a640c1c18315e5135677384d5800a3ba2206c6e70819134613882a2899b2bbc266c119039d132e57784cb824e073a264c53d099304442a044c795262c1a209c413098f082c3bd44c5927613164a2829882832bb40a0c141098b05ac19e44c383fe130e2f484c383be12ae57984ab84e212a65648b088943246423e449f80fa2b9a247ca91091f2e94546447d923e11f6491847d95fa11b619c83fa88cb01c4232c0671615118e568846392322a4a230c4990a211156003845593e61152110cb0904432b14110c2211595117e576845f8326117e0ca845f80ba117608482a088b716ac44a4459921e1166480829888ab210c4d1442f82321242216c1df053110ae4a7829888532bcc214c75508531a743d7442795e6109e4898427920a109614c84258eae10962ee87ac88471024210c69705590d4e131835385020d4a20fca61083f296420fcaf3083f1314584441d889a1076227841d95da10762bf86c682c72bbc0b1c163038d106627a841995422c2220bcaef082f073c20ac1a9082b06c41504413829e2bba208cae908231774300440f8a862c22206c6eb081b06b4206c2ad081b0b64150437786ee10361b8828e842b0854578405395d2014e02985fa88171504584440995e6102634584098eaa1eba203caf1080f19d43bd4405903e2bda1fcc11d07ef207c57b43eb95ba0fae57b811c87a32c1c1e8ca9307a32e8454842f385e62bf21e7ca45079f12a457843cd9f123e62000c0011d650f2e0008eb0875b000475743ab80023ab2165c2cb1add0e8e1658d6c873f0b2c6b5439d859635a21ccc2cb1acd0e561658d6485f70bec67d431f863e339a1c9c31f19c90e4618f8ce2871f0c7c670438d863e337a15fc2bf198d0e2e15f8cc487130afc6614387857e33021c2c2bf197d005e00b8cb48707005c6594313862632621c0c313192d0c061808c6e86f30c04636436b989e314a1b4cc4f18a10c1e1838c4286cf0c1c62042ff85fe30ca1b2c2ff18610bf617e8c228113022460843638112303a15ac2b517fd0d8615a8bfc86330c645e9435f86322f4217cc2f917810d7617c8bbe86b73e2c5d54359960614021abcb0309550c0e57c830285732be415c41fb960607ea10cc21915e10d5655f835588de0d56261854286a7209457b43518ae20d462c0803180622b9a1a7c753069f0d341a7c4b315e50d363a9834d8ebe0d2e11e8af28693112c1a3c33909110d16578834584e20d16134834595e60d1657a83458ea60d163ed878086872ba41a1c57f0bf50cfe131823c867b0674576433b8ae62b9a19bcb07066f295c547433587f60cd605083fe86571a34195c69b05590c9e57e8327854e0c9e19782e8864705240e34321801a2c2a18dc46d063711d415040019d5200060008eaa85973584165c2cb1ac5005e1898017993a005e00b831a86270c04189c3130641005e1898017802e31ca180cc4f06030c0462a431386020c4e1898c588643)) (q (ReplayFast.packedGroup 6 0x1b547bb4017802e33e23a1c6451ebd12d632b8f6685f30be46894153827e054e0a982a0883f12d420fc41f160d1d0627985188e772c1c39dc91915251ce65778739810e071a12ec0d904b91cde1e7873789362a3239ac6750e6b2b9c39acaef0e6b01f40b1473396121cce0ec873383b62b22273c4e7160d19e634386798cd60ab224fcaef093f19e424fc675093f127c0e3473192422ba2397caed0e5f2734396c74d0d8d1cae52b85f08e5315c4573472794ae2c22392c0850e4b01f431d4723810a1c8e04386368e43192c578433f867e2bca0e5c1cb15dd12de25b84ec8e3f04e414c471d84c60a7a38dc9cd0e372764244426b84c609ae135871b96121c6e579871b94ae2b22236c11d08d91c6633a87198cf21c66573871995de1c6603e81c88e2f01f4577457b95e215ee3c2857b8af61c5e0b18ae68e2b1d543bf471396121c4e2798af48e23148c388cb090e2309cc349470f82621c3e09a852e8e1b1d4c3c2470b8c221c2e30c82988b832bfc2e0c0830b811c1e0f487068e131d3414f47078286085a2acc55915cd09ce1398707901e2bca382cb070e0b115c271454189e21502302cae70c0b009c302cb1900590e0e2b883838aea0e0e57683838292064a1aec15b06bb02ec289431f95d20c7e2fd831f8c0a0c7e482831f92260c7e09882988633194458442fb98f2320217cc2fb002f0c7c00bc01705f3332c66b42bf86320afe17c82bf86b60afe5d482bf974e0afe1ae82bf97720afe58d8bba802f0afc00bc01707070e041c1cc8b070732241c1c3830e0b3284382cb3f19451c0e381870595ea1c16382870795ee1c1e702870784d6380a381c7030e0f2c24383ce050e0f202470147059c0a1c163168e028e073814381c2791c051c06764870185a23b2a37fc6ff0e032bac380cef10e030ecc77946ff9de61bfe2928ef08dfb3c6c37ec0071e391bee79686fb889e3caa36fcf330dbf002479a46d58daa1b7e57a86df9ee61b7e20c8f708dab3dcc36ac4fd1ee1195e7b086579ec6195e32b84bd897a2c2232bc6d50caf1b7c58343358a66103a07bc3cf0a2102ce57780b3891202ce0e780b3891a02ce07480b38286195a04ccaeb013303ec04cc0f701332ce404cc3fb01330ffc04cc33501330264059c0b3051d1be60218b0a8def05ec37bc17316151bd671d86f5906238f20cec19d0deb064c37ac44302d51bce52b84c68de305ac2c540a995e602a605486f1814e08d2377c7ad15e51bb63388ae88dd315dc573429b85362bda36bcaf50daf1f9c36b46e595de1b9633284528dc7001414c46e18eb21b860fa8af28dbf3d8436fc4b51ec51b763c28af08db73e047c146d9896613a236bc7530a5d16260a485898b122bc236acf610dab107c7b146459eb219161e78f5a8bff1d4c322425f84be2bd20b6c5ff15d105a60b6816982d22c2a357c6af160d1b4e1648b0a8da32bb4368c1490da31294361c16b033505be0b786c382fe0a82107caf1041f083c361c2190d87129c361c1e5051d1ad657786b58292073a357c49b09c51aae0e78aee8d371a6c58446a998c61aa62f58c648d33123434cc0f30911195667e86558d3233fa229caef08a719540e7444f889e114e22986a9960e1aa64eb8afc8d4b2bfc352c8990d4b2e4444b45578aae2b9a34dca570d151a4e5848693897a1a2a348c37b160d1a364e68aec856b0bac15acb1f05e5022615a80888d172b2c584468986f60fea342c5710aad1a0e57886838292085a340cb0b0d03011c0cc467f9c7619fe4228e3c859b3934166ce4f059b0b0c166c2cd161519f64ea848e87fb19f41fec39707fb0e841fec65107fb0a3c1fec36f07f919f61ff867d87f619f61ba86508ccf199c32f40d395ea034e0f580d381a60982337c3390cdf19bc1fd467387521452338c5dd0ce317a414c466f86de19be1ba80d88cdb2b34584466983962bba333caff0ccf2db444f46658dd619960d98af48cc32c24330cac70cc32e2c566465f91322bfa32ecac7161118ce4eb84888bfb17f4574462d8c6618b232dc3970a211966246865989121966088865781e60a8232acaef0cab2c940e546538fda194e3fa865395ea194e0f08af28ca30ed4328c3bb051d193e3d78af28c9b1b9c326c1cf15dd085e10b8af08c9719d43bd4649879e192626e848e8c8f2bb4323c57f0c8f2754363441d8896107620e8afc81b3034c06cc0d9051d191657986458fce1eba01fcaf5007f096c01fc03f04bd05ae0bb816b82d60a82321c82315ed1906578864183c2085a31ac8730c6b21f45864633850218ce3f78af48c6317ec318c0530c63160c57e428795ee0a1e3f0882284f309e4143c2870c632bdc316c7f715e518ae42a862b90b2169a314c9030c53244414c44e59242139648f84e481c32bdc070c11d052d037e06f80e181c20a3a311c7fd0c471fd4311caf30c4705ac311c1f1047d05c60b8862382ea2c2a310c7d30c431fb441144bd897a18865328af2847b2bcc11ec1f504790c361868afe8c3f018c30fc1a90c3f0d3457a4615830a0a82305c64115d513fe57484ff8afe13fe48f85fa89fb13f427fc4ff161113f655084fd89fa2bd2304cb070c132734304c41f15290c3e1878afe8beb12f42fac4b30be32a5458344bd883e12f625e8b068bdf181457445e795e6179e11d85e78ebe179e0fa8af48bc7) (q (ReplayFast.packedGroup 6 0x1e8e74987a28f9f3a443d147cb9cca39ea3e3ce631cf51e5e7328e7c8017002c72547618f2e392a1ccc76107311e163b087848eb71d6c3c247c39b2a36ba2b0cd951b610b2e6a282ca85f30be4696438b85f234aa1c0c38107150c4e1898560857f0afc63f42fd85fa31fa3dbcf7f1f050d6e5dd835a896b2eec25a44d589aa3cf21cfc39f0f6d1f061cf8f068f730e7c780439d873a3bfa3dbc39d1e050bf617e8c6885f70bf417d42bf85fa0afa3a2cf6f0e891b567b686d485df3d4417747ad9e9e0bba17bcf4d05ed153e78a854e8f4f3c4c2a743a39d820e8a3d2cebf0745000675380008f473a9400043cb9d460f2a3cfcea107950eb674f83ac8f3b3a741d643ab9d360eaa3ccce990755002e715800a8f2f38a400542e59c4e0b923c9ce2505c90b7e71182de8f1b388416f42dd9c3a0b7216dce1905b50e666f983988f0b37c41cc43959bde0e523c1cded07290e366f5838c8ef337a41c643859bce0e123b8cde507090dae6f0836a8ec3372c3cf475b9b921e7a3accdc70f451d266e287a28e8f370c3d247439b821e92381cdbf0f851c066de87c285ff0bfc3e346ff9b721f1a17fcdbb05ff0bfc6ce46fd9b420bfe17f8d828df70bfc6c342cb9aba0b2a1b4cd5b06d11b7e6ac836886cf355c1b346579aaa0d9a1b2cd5306c919166a8836486c719141b143619a9a0d8a17fc2ff06c119166a782ff85fe34ca2b7cd3705ff0bfc68c45679a3a0bfe17f8d008acb341417fc2ff19dd158e17f8cf2872733541c9439199a60e421c7c563071d0d7e667838e85ff0bfc1af456385fe33421c5ccb107151586657838a871332b41c4455199560e221c3c551070d0c1e653838685ff0bfc183455199520bfe17f8c8c86030bfc64842fb86020bea1bcc37905f50bfe63e82ff85fe319a15fc2ff18d5022615f8088879b3e1c1e6435b974e0d6a25acba906b50bbe17784b485ef0bdc32b42ef85de1d0a17bc2f70c89153e2a7875889ab135436f454f8a9e1d6a26ac4d50df5153e2a7856489ab13542b0454f9e321d8226acf170df90e8e1d18770873f0e7c3bc439d873a1bfa1d1c3a30a9d0e7e1cf8550873b0e7426a43a387463b921cfc39f1dc50e761ce8ee087470e8c2b3439f873e15ba1cec39d0ac50e8e7638782873f3b143c2439d9d861c021ccc7970e8d0e563cc878c871b1e743c943858f721eda1b5c7c10e050b2e165874886d30e8c3d34367873e1eb21b2c39d0f950d8e1cc87ce86c31f441b0cd4b07290d7e666838c860f32941c242fd85fa0daa17fc2ff06d10bf617e830685ff0d7c1b342fd85fa0bfa1afc36506bf30841afc36306bf2f941b0435b86be0d6e1ad8bbc86fb0df4432c73115f9217e7c2885f9f0e0f3242ec4ef0a29156e060855a8c6318c457440a381462c1a3fec7fd15dd216e2bf8ae886bb0d74578426b84d209aa319c9cb0c65172e0a485ca8c43188457b4649889e1922325c64b15e1190e08e86428bb718b42ed4859852e2bda2d1c5a315ed157e56f855e903f207c57b453595be14d21aac27906a9118e2318b0689c7138c58341c983922bba410c82115ed215e0e38aee805700ac01840b5800602d2020c2b3008109861308af484b7096c57a4235846a2bca29ec53d1611208e4118af6904f209c57b485590422bda3e2c7c515e91f263e48af490a7072457742eb85d62bf2428c4e3160d213e5628b08909b2b0c584463d8c7a2baa016c02d15cd066e0cd8aec83330664576419383262bb23d4c7a915e5212e5478b068f9b1f3457a477f8efe2bc23d8c7b115e51ebe3d78af28f571eac57948498f022bc231cc63915d520e644b8afe906b00244f545d78006175a419c86d15f914fe29f8b0884b3096457a45458a8a2c22416c89f15fd209600389a29037073c57741cd839a2bba0e8c1d115dd20260e38aee900f0a7c57b46cd8d9a2bb2275c4eb160d13a62748b06891f123c583480595222c1a401c29715ed0a7614e8af68d931b2457646cf8d9e2bb2363c6c715d91b2e3658aec8c7718ec57546378c6e2baa31fc63f15d515762ae8ae681f703ec575477d8bf62ba2301c60315d11dee3be8af08c031dec57840fd81fa2baa188c31115fd0c5618a8afe81f303e457545c98c022ba2013c02715cd0aee15d85c8900321ac57e47ff90d22bf2206c1b908191d9e0e38aee83cf079c3b3c76715e51ff60ad81c68ff72bbc3fdc1cb0ff7071c3fdc1b10ff706a43fbc0e905411fce1d2851c8fe30ccc24447ef8aea2ba23f5cb070fd729043f5c9bf0be113f644a8afe883313f420cc41915e91f9616888e6897b280425eca031619107e20f84bc8fc718dc3f1c60b0fc707043f1c21d0e3d1f7e57687df889a064a218c2d908611f761d287d986660fea3eac7530bcd0afe15f8be68fa335c46b947cf9ae235d23e5cd711aed1f1e6e68dd08f8737346e947c19bea37e23dccdf51bf51c0e3818e088f6f1c0c70547018e023b3237fc6ff1de91bf637e8f1e8df71bec79746df8dbe3cda322c6451eb9195e32b8f648dab1b547ba47ad9ae235e23d3cd711af51e966e68dd48f4737346eb479f9b9a37623cecdf51bf91e666fa8dfe8f2f37d470047938e0638323c6c7031c1d1e163808ece8f071c0476847798dfe3bda3b8c6ff1df11d8637e8f208eb71bec79847598dbe3ce23a4cd711af91d1e3818e108e8b) (ReplayFast.packedGroup 6 0xa82491c61d1247184c14c46c995da1b2636686c996d21b22490caf5124307a448dc1a904bd243631f890d826e1572484c7a9121304d43d749078f821d1247ece3b11fb0aa471e48fb9a6223ee0d98d2e91f327541de434d8d1e0d3634a85a6847b0d3411ec23d15e923de3f688f78ca623de57a88f785020d2a373c5330dcf0c6c2e2458d8dd6163637382ac82bf16340afc15f15e123d62b888f58afe23d657388f591e62bf215ac2b515f923ce57f88f386621ca2478c08511e303bc478caeb11e3149431b461788a21252307caeb0c1f166c307c63f0c1f183c30bc617053102ae05582ea91df16043be46d3939a1b4a2edc5e70bb7176c476c279161123ae43b883480930124475c0cb16151bc657e86f186620ba20abcb1d02af055c37840ad95e202b657980ad89f602b60f080ad8c8202b610c80ad894a02b625380ad82d602b611f80ad869602b601d80ad815a0a3a474c04f11d315c42c548e788a22bf2472caeb11cb24ec472c2230c7d238e57588e38fae238e385860a91c32bac470c7d711c31c2c2d848df88a2237e19c848891bb2f8446ec04f17c5236e6bf88db8dc2360246cc3390d31235e7a188d786363d02369c44f0da7272c369c1930da7014c57e417999fe05e60bc8cfc86530f04194c3290805053e0a4814f829e1802251caf5094706a4251c1f104c10aae25182ab8556106a160c2c10da5232e57788cb835e232a46ac5730ef910ae4aa842a819b1724063c0cd018f031c1474615879e14420c1c1830c29234e57688d38cea225a00fc01f11a7008c17448c595da23160c288c58206231608788c58d9223162c082ea83032bcc0c0cb0b03030f4c0c0c181015116a657e85a9835216a615085a9886a16a624985a9812212b2167c2cf0b5112b60d784ad835212b658584ad854212b608484ad820e12b611a84ad801a0baa240c10505410d5e19c88c4813b275404ec3bd0e35023e174808f85d6023e04e808f811e0d5e1ab8481895a1202047c107011f023c23f472995fe1ca604185be84df2bb4137cb0704df26ec137c84b04df09bc36640bd817a1ca6394877c81b7322c06dc0db191116fe2df8afe91a3017430a48cf9612233e58388cf95ba233e52b88cf8b8a233e50c85f082b30564467c1550f5d10b6098842c82f705ec1ac48cd93960cda465c06b10a523260b582368ab32b9c2acc55911932db42ae48c794ae1bba462c341118b0ccc462c8bb15fd230e33888c394be1bba45ec085101122ee57e88bb8ae622ee41787fe917326e445cc9c5055922be0f18216915b10cc456c43f054122ae3898af2915312e42ea48a793da0ab2452cefb114b222477e48a39e86228e2d48f40913f021444fc087113f01f444f45958b2a2b9a450c1491011227e2ab889f905e2bfa44ec0850aad226e583889b923e16e21dec33915f905c65798171877a05c60b880a88b2b15cc2ca488992ca222244cc0ad047d225e57688978ae21cba44ac449112b10f415048939e86224e5028f4091232904448c9bf08a9223e02782e88def2bb437bc81b0def21ac0cd454b8802152e5a983fe88cb244c14c428d855e106a0bdc313051905ce57e8173923e05ce57e8173905e05ce4e581738ae6152a0b4c16902e71bdc150407180e205ce0b48173854205ce0bd817382e61192446ca5d1009222e293848c90db2bd4436c41910db1c4c436488992c60a62443c1110921026657580998752026619c8098910b2bd4442c40d0f990f26058828e87870f0c1e4c3c9161521ee740887b90f639fa3e8ce610fa339743e8c7cf0fa1220e4d9888394a617c2440c33911031144244487d881a21b243cc07d10f3021c43ccaff10f32b9c43cc9ed0cf11f4673b87d19ce61f4674687d19d121f463cf87d18f3a1f4675e87d19d761f463e888798f7221e678787a68e271f9c389c7f50e251c0e3818aec90eb06841504873810a214a438c4ef10e313e4437cb0910df1fb457a47f98ff221be3f4871290db1d4c3e6486b80c621ae150886b886e21ae08484908e3b0ce4344470382d6066a37fc4f30dff2c2437fc5af0d15152e45987fe817f2bb405fc54b017f2cb40cd404f809e02fe3f78ae6816f02dc05fc0bf051d1bf625d84e68df711440c946a386fe1a8e48d8b068adf10bc40d45658b4a2c322b1ce6b1d0d14367358e828a0b3904729436b9c82396216dc36b05b5140e6cf8702899f367c37f436186c2361223ecd1b1a690e3e68d8d3a86c733c4681435f99e23422183c30706bd0bfe17f83638aca0d8e2b1836386c60e3e286838f8a0a0c062818301899e0c06180838e870f246423e430186020e1a17ec71d15ed022604482fc86f302241bc42fb81120bea2b3c08910d50bfe04482fe8acb022437e456381121bea1b1c08906c51436044856e8a0b02242b3450381121592267c0890ac50e3e044838e870f02241c342bf81120afa180c089060112164b4894a87b3283c3514293852614321ebc3d907ad0c16242830480af121402b4483890a120a15ec485057912b626784ac8627141428142fb85f60c4a435c2fb19250de61bc886a857f0afc64742fd85fa323a435c2fd19290c0617e83008e8b1d147be42ef9e920bba434cf4705dd1eb67a487ac8f833d1c3d6454f8a9e3cfa3d3c7a71e7d0e8e1d187c08f4b1e943e047d187463c12000ce930001)))) (q (q (ReplayFast.packedGroup 6 0x2c24173c53505cf09c4173caf305cf09a4173caf505cf09cc173c0cf05cf2bb4173c87505cf2bac173c7db05cf1d4c173c9e105cf2b9c173c9ed05cf0f3c173ca6905cf2904173c9b905cf0b9c332c7cd0ccb19940e549e195ea278657989e18ea627860b189e18f0e27861e789e194d2278652089e1937227824f6c6750f0d279e56f89e795ee279e56889e79612279e29a89e784d2279e57a89e7819e279e57689e790ea279e5ce89e7810a279e57589e783da279e57389e78106279e57f89e79282157a4f0c9e705cd157e575855f8c7e157e5bb86368a6b2b7c40341ed95d207b62b8877c819f033c0f6c53515e9033e56f80cf900e033e0f680cf90ea033e57580cf95be033e57b80cf95a2033e58480cf868a033e56880cf9612033e56f80cf95ee033e13480cf84e6033e56d80cf9162033e0f680cf8abe033e57980cf90ea033e57580cf973a033e0a480cf93da033e29280cf9272033e49f80cf9282033e28a80cf8a22033e57f80cf8832033e27780cf8a52033e25280cf8936033e15080cf8922033e22780cf819e27864f089ef853227be38589ef8e1e27be3b289ef826e175a4f6c14913db21d44f6caeb13db27b44f7cb7713df215c4f7c0850c7d27b60a489ed90ea27b631b88bc93d7021440448b188de22c621b849083db2ba40f6cadf03db201c0f6c87503db2bac0f6cad103db2c240f6c3cf03db1d040f6caf503db14640f6c4ef03db14440f6c52503db29ec0f6cb9d03db2b6c0f6c52903db12440f6c99f03db12340f6c43703db277c0f6c8b103db2b9c0f6c80903db02140f6caeb03db07b44f5cb770c7d22c645889eb95fe27ae184880890eb2b7c43ac875100520c6158883190622bf243acadf13d506960d2887493d72bdc08e49e995d227a60a589e991aa2b9a43fce8110ff21fc73f49e78f9a1b924f2c4a5051b110414645fb95d217ee2b885fa93c726e43e649df827a277e0a682a093bb20ac3f2413f95e204fe575813f909204fe3a9813f917a04fe57a813f8c6e04fe279813f8a4a1452067caef019f215c067c085019f206c067c739019f1644067cafd019f033c09fc0dd027f277409fc1a9027f018c09fc075027f2bc409fcaf5027f04fc4efcb7713bf085c4efc49b13bf2c1c4efc63f13bf14944efc51513bf277c4f1c44f13c727540cd49df95e2277e10b89df8936277e1e789df93be278e58489e38a52278e246833293c3297c40249df8b22277e57489df960e277e57e89df923e123a286c9630a1927763ed89dd95de277657a89dd827a105a09fc13f13bb201c4eec7d712d90e2e20c85148703017c150431d889a12220f6c08503db01f40f6caeb03db18dc0f6c52501ed079e0f681e783ce2bd217cc01705f30e2c17ccd1705f3345417cc2f9063b33f418ecb4519fd0bee46e82fb85f60c76651831d99420c7618e838092c73a544b1c9631d2d257676e895d86fa3b7a00bc01712ab33ac4aac95519d9237657488dd97c623765f088dd91ba25762c08aec85f3343c17c43818ace0e0247ec8fd12bb257457e49db94aa0a620eac1d50aad27662bf877c93af126c28849d38336274e596833c881b23ec206c40d15e9273e2bb855693931fb441449c594aa212a39dca570e7527065ab84e8937b318c4dec0c718c926e620c8518936b38ec4dac2b11c791bc608982a084bb2bf412ec58104bb15c412ec6f104bb0a9c57340c984ba2bd2062c0c50193032414749b189be178a19ac335161126be57389af854e009a187c30f135f2d3c18849ad875214424d5c3a9070d254e34c895392a612324d4c48d1353119c05949a78b1a206a4d2c49b0939268e22589a1867212224cfc48d133f2d54248413b8f9204ee09c87cc826f04dc09dc13b0a5d22c657e88b1916222ea484cb0912132424497499d8ce205b24cdc5f113372e54263499995de26660a48738932f04141a5471188321c42139c27904e526562bb87fe93271f4c57a49598eba2122223c44712b1264657789918362072a4c7c447131f10ec20b498d82ba26260a18532930f1a643fd4985828e08624c1c699130712344c1c43f12a52606577898181061ff23dec1d30f7b0774385477b8f7a1dea457c143115d25f621c897d895e175214fc29f15ed246e57a891b83e2246a4bcc4390ff525d616082f292e70b0415a496f866212224b6c41715e925ae7a1896b9e820b3e167831a924b06c412f45b38b6624924b4ce4f12d32d4472642b79c760ade15b8e3c853b098c14e461b9916186e30d8c8892cb33fc4b2c32b19f91036698840d881a34ba4b1ce8112c72d6473f496195ce2586041880892bf2c244afc2ad12bf16bc4afca630d15257671d895d907638f24adc2eb12b72d3c123495988760a824abc9b712af270c15642c79c9e0b1e1638e4c92ab057c577495382320a824a8c43905411b3e367895196fa1b2a4a6c0d904b1252e33b894b8cc60ab24a3c0850c6d250e52b87ae926b041c17549318c3a24c2499ca570be10cae19589338012060a498c0df1263184c498c2d305311646228859080f701bc03dc07b161524be21584a88d3f037c2e9442188421a7e52e87ae84e709cc584469d8d3e1a72496c135125b077414c492b99fe24ae0b78cfc885b088c216469d8d3a0ab2494c0851011249e57589278e16182a492c26915e911a6238846988d2) (ReplayFast.packedGroup 6 0x2ae0e180ab95fa02ae57b80ab95fe02ae4a280ab85a202ae0af80ab8af202ae0a580ab829202ae2c480ab88ae02ae57380ab95aa02ae3bf80ab900602ae3ed80ab8b5602ae3f780ab95d202ae08e80ab95ea02ae31f80ab922602ae47480ab8dc202ae2ea80ab821a02ae4ef80ab89f202ae0d880ab8a2a02ae12c80ab87da02ae05580de8af3070c2bcc15f0af32bfc2bccaed0af32ba42bcc5790d2f2b9c2ecc57115a915e65748579922615e6576857995ee15e657e8579869215e61be857983a615e60e1857995fe15e64a2857982be15e60ad857982c215e60a285798efe15e630085798fb615e657a857995f615e602885798bf215e62bc85d98ada176634b85d995e617663aa85d98bb21ab638486ad96fa1ab635686b18b461ac613986b196121ac63d486b1883e1ac653186b18baa1ac645386b188721ac641286b185421ac600482ac8d2f2bd434bcaf70d2f098c40345d995da176657e85d995fe17663aa85d98d2e176636685d9889e17664db85d98bb21ac64ab86b1914e1ac620f86b180121ac615086b192fa1ac625c86b182161ac658486b18f521ac617586b1901a1ac640586b1917e1ac631a882c8d2f2bf434bc6b10d2f1a5c580c8a716032094580c2ad16030024580c2a1160310e4580c5d51603042c580c33905d52bee0e98afb82be2bee0ad8afb8efe2bee3008afb8fb62bee2f78af982be2be63678af995ea2be657b8af98f222be65798af984c6201a367c6cf15d92b6e25c82a095ab2b9c56ac5ab0aad2b363ed8acd8b5a138a565c4f90a312b2606785e2958f113c563c9cd068d2b1608182a095871f6c38649f3939a123a453c9f3114d2b0641f8684957f3de448349439cde250e7388943928639a2410caf710431d34410cadd10412af6459845a957715cc2cb4ab983b617c23d8caf30f631f9c3d84ab795d22ade31489d8952309fc5484ab595ce2ad62bb8596956714fc559cb4b0a891ec63a987b09563115c558c37b10a12abe57b8aaf8e9a0fda556c5ab0c6d2aae0a58ae68deb0adc37ac6f515fd2a9e03d81cc954b2bdc552c7e710452a8e5838aa393aa178a550caed1543053c0c94a9d95d22a762bf877c952f2c2454bc27908151cee39d8b06952b0dec57e4a939afe2a4e0f38d80919323245794a918966103a26dc41f09b7136c26348b991722a624a1ce67128725a428246f98df20cf2419c83312872e4440048c792862bca417c3cb105f0e8c417cebb0dc71e74371c3ad0dc7258c74243bf94aa0efe48284c681a30efc06843b7918e2bca068c3b701a32224068c003051d02d657380b595fa02d617980b585d602d615480b58aea155a049c65301271fd4049c7ed01272bcc049caf5012705ac049c6e301270a0411f401b8126006e0f7801b803602d606880b5816a20be2f5882f8dc62bca1bfcb0706ff0dfc428445b95fe116e417845a94bb297458347b18f5e1ec60ff87b0951f0434547c109081d2a361988a8d8896124a53bcc8b14ef322453bc61b14ef037c57a4a0d9e1a1efe26a8f4487230e4450647a79bba1e9e3df8dda87473af41d1c3a30f4f1ee43d34a71923e2ba247ec1e306950ade15b88fd91fa2b9a535c0bb051d1e9e78787a694cf1f7c533c0f108bd2996138880691b735fc46dcd8111b7236c532c75f15e929865798a618f6229865c587aa94bb11344284a5b9e1e29663d68a599e1a1352528cf4b14a311ec3e04a4f830633f2526c5df0dc5292e13182a2913f01f444fcae7113f19d444f4a47960e291e1b88a4789621752522c48d147f149c28a4a3d874a275a519c6111467186431446e38bda1b8e37180c6945f2c1c517c9d5145f247c2f14a2d8fce28b63f68a2d95e628b62598b08944f289c31b4a2b81062b9a513ca090c1528962da8a258396289602f8982944720a4511c2730545287e262863a943b07b4573445d80c61172493caeb124f249c50ec93f0abd285e3e98a1795ea285e27986728e2f1f8438bc71715d5283e2278a0f89ba178a4aecaff12bb22cc4aec6a512bb13f44aec22512bb20ac14c495584f22556138882291bb13bc28d48d58e26145a3e8caf70fa31f5c411439f91aa2ba21c9cf3b072725743e8430192ba0e7a17fc95505ff237417f42f992aa0be646e830085970be4165408991ba02221bcc8dd06f10afe46e82be86bf25541af42fb85f60e4a2b3c8dd0acd1e964ae87a4874725741d1454f9e76153a1b1c95506c51e9e79d87a689ab3cec26a47b992ba1ee21cec95d073928364aa8cf49417255467b4017802e3442504c1311413087414c4983930612221bfc37f10c9281e0ad8aee93ff079c4ffc1e113ff194c4ffcaf313ff295c4ffc6710ddd0d4e13c835396120d4e3fa83538fda0d4e579835386a62bd2240c111090127f621589fd853227f654f84a893f32bcc4fcca570811265657e8995905e26524fbcaeb13ef1c2c31e48b7916622de45b848893eb2bb44fac04d0df527c657789f18106174218ecb07063b241418eca5f07a10a26199831c82f7016c0bdc0b102f705ec14449ef83ce14ba4f3c74d1051278608489e18206125222ec11908b90b9e21a8afc819f2e74067c0cf05cf2bb4173c9e705cf0b9c4f0caf113c31ff44f0c1ed15cd21d64cf8afc8ccb2bc4332c49b042d14d6299899e85cf279c173cadf05cf2bdc173cad105cf)) (q (ReplayFast.packedGroup 6 0xa54411499788ba265a589cae9162724643be4b1194be212a587c91f15d120ce4198afc961b15d4586c583161b2b9c586c04d15f92c162ba85ee96072c1c581c4570ba92c062998b01866a2c06053853e95f72c1c57dcadd15f7226c57dcafd15f717c457dc41f15f70fdc57dcaef15f71d3457dcaed15f7052457dc0bf15f705ac57dc17715f721c457dc4cd15f7105c57dcaf515f71fb457dcb0915f709e4207430f889e0c3e4e686d082532bfc094c129061d166e1bd859b95fa166e2bf8ae88acb166c2b24525961214962548525974621321d9c52507670ecc57543c9814e0f2257cc5eb15e52b365748acd8ce2172234ec41f0d3b09cc34ec22b0d3b2b0c34ecaf30d3b1ebc004c0090d392b0e0b58ac382de1eba560c5111577021407ac52501eb03d431b4aad882a0742548c3a90c6d29ae1308a6b824e174a532ce6914cb25a47334a63830608fa450c74d11432bbc450caed1143021c4504a49874a144237ecb070dfb0dc437e4429961210a657984298dde10a62148a498ce2283e2d7822094172bb4505c573141715d4505cafd13fb115c0c94845908a2b9a4e9c0c314d51a6e279869a939f27ac4e7c5ab139f281c573486f89e221be27d886e918f05fc463c177118d26de57589b78a4a27da4d2cae9134b24144d2c5e90b911ac6299899e8b5306c42d444ad810212b226ac3e90d610bbe26a82ee8f5b13543d64017802e34a2462c0171a4d0bee17d8a0a877305dc462401b8006006a0bdc9fd161102b6296817a80e313e4056406780ce01c20b8c3b902e1156e06a855a92fb15c457448f78fea23da0abc15715d902fe3a680be8fc71f8c575495795862bc245fca91161122f65568aea877f0efc58343b1876203da12ec57f04b922be2bf8ae8912322bc57847078e0e2bc2261c273098521ce1e78a0e907b299457b47ef93a62bb234bc15f10e517660af88bc8b031a1c44840df8bb22b9a055c15f01572bfc055c945015702ac06fcb0701bf037c2c0cafd0b0320ac2c0c90f0b03160434bcaf10d2f052434bc15b0d2f1a5c576458194861f9206fc0ab01bf2c1c06fcaff01bf251406fcaf701bf057c06fcae901bf244c06fc0df0b032bc42c0ca430b0318042c0c77f0b031f942c0c7db0b0320fc2c0c83d0b032bd42c0c5810fdf0f443f7cae70fdf1b843f7c41f0fdf05843f7c14b0fdf2bb43f7cac70fdf1fbc45fc6ad117f168c58447ef95da1fbe57987ef867e1fbe13187ef86561fbe38486cc8b032bdc2c0c8070b030d142c0c3470b032c242c0c44f091d037e0af80df8292037e0ad80df81be2bb2055caff0157057c055c0ab0b032bc42c0c1490b03056c2c0caed0b03037c57440ab95fe02ae3f780ab8b0202ae05588bf86fa21061bd884193d22bf23f7cae90fdf21043f7caf30fdf2bfc3f7c15f0fdf2bb43f7c7ef117f037c45fcafd117f056c45fc161117f051445fcb25117f0dec45fcac3117f02ac45fcaf5117f10e445fc2a1117f06c40e5484195fe21060af884195ee2106401884195d221064a28841823a210642088bf95da22fe06f88bf964a22fe0a288bf82c222fe3f788bf95fa22fe1bd88bf900e22fe05588bf84c622fe21c88bf95ea22fe15088bf8fb622fe2d688bf839622fe093851890832bdc420c14b10832b9c420c807108316ac420c2631083157c57a480d8dc2097a405c83d10491fbe57687ef92220d0a34bcae70d2f16ac4e7458182be16060a5858188ae1606573858195fa160655d8ae881572bfc055c94501571fbc055caf101572034055c58101572bb4055c14b01572b9c055c83f01572ba4055c7e50157244405545818fde16065788581901a160657f858182be16062c0869790161a5e41f869790561a5e0e1869795ce1a5e57e869782961a5e1a4869795d21a5e34b88418efe210657c860690171fbc405caf110172034405caff10172514405c1911017065c405c7e51017202c420c62915d1202e57f880b928a202e3f7880b95e2202e406880b81561f922c0caff0b03057c2c0c80b0b031604420c0df15d12036524880d948621422c0c1610b0305142c0480b8afe2ba23f7c15f0fdf2bfc3f7c1490fdf05743f7c15b0fdf050c3f7caed0fdf2b9c3f7c5ab0fdf20fc3f7c5570fdf15dc2c0caff0b0325142c0c5810fdf0a843f7c7ef1017056c405c59910172694405cae7101713e4405c5ab1017157c57a47ef95fa1fbe1bd87ef95d21fbe57f87ef82be1fbe06f87ef964a1fbe34b87ef95ea1fbe0d881ca8d2f1a5c578458195fa16061bd858182be160657f85818b021fbe57a87ef95d21fbe06f87ef82b61fbe5788697959a1a5e3ed8697948618022c0cafd0b030dec2c0c3490b032bfc2c0c7ef0b032ba42c0caf70b032bfc2c0c9450b03057c2c0c5810d2f037c34bc15b0d2f2bc434bc0ab0d2f202c34bca430d2f1f9434bc77f0d2f180434bc8410d2f1b8434bc7db0d2f091c34bc697101b042c406c10f101b2c24406c6ad067d202e428880b8baa202e1e7880b8216202e3f2880b9082091a3f7caf70fdf057c3f7c1af0fdf068c3f7c8030fdf201c3f7cae90fdf092c3f7c5150fdf037c358cafd0d63045c358c11f0d630fb44b946ad94861ab648986ad959e1ab64e686ad94ae2a6234bcaf50d2f09a434bc4f304bd15e6125851881bf2b9c06fc5ab158102ae1be80ab83a6) (q (ReplayFast.packedGroup 6 0x227c0fbc8b103ef1ffc0fbc80103ef105c0fbc82b03ef07dc4d3c8e115e9266e404899b810a266e40d899b8d32266e246899b882e266e22e899b95ea266e3e9899b8652266e3c3899b8a2a266e3a9899b8a5208f2467c9450e15060e57981838696060e0b5818383061b32375c49b0dd72c1c04e46c9917a2b9a349c8e315e919362c08ae68adf15bc37b45b993362c1a29ec6990829131e0e78aee814727342f840938126028e05184c78416131e40484c7810a131e28a832987660ca61d48636861f1144187c33909290a56576829590e62bea099c3b30a29028e24d80a3960e028e10580a3894a028e1e780a3814604ce57e813394e204ce43981338b7204ce551813383362c72051c49b01472c1c051c093014704cc051c29501471064051c2070147082c051c4a501470f3c051c0a3061f0c3c194c329098f2bcc263c4c70a7b20a429ec8710a7b1fb429ecb250a7b2bd429ec53d0c9b2c8c326c9cd0c9b1824326c5e30c9b0d2c326ca710c9b2ba4326c4170c9b0ce41dc453d814614f624d853d960e14f6049853d826614f61e7853d894a14f6105853d840e14f620c853d852a14f6187853d865214f6263853d905214f63f6853d95ea14f64cf864c898f2bcc263c53d098f267c263c4c70d271fb4349caf50c9b2bbc326c81b0c9b265c20a453d8e9a14f62658b24898f2bcc263cb07098f0444263cb25098f206c263c45d098f0d2c263c41f098f1a4c263c5f1098f271c167432988320ca658383298e260ca652b832990520ca62f88329919e0ca622789a0861f028c187c49b061f2c1c187c093061f082c187c3cf061f13cc187c30f065314ac194caf50653295c194c86d0653267c194c7eb065317c4194c9b3134d028e24d80a3960e028e04980a38266028e14a80a38a1e028e10580a3894a028e1e780a39612028e27980a389de028e57a80a3861e028e38980a390da028e3a980a39052028e26380a395da028e3f780a38c9a028e56180a3883e028e40480a39036028e01b80a3802a028e22e80a390d6028e37580a38a7a028e59180a381460ca602c832995d20ca648c8329865205a2263c74d098f267c263caef098f206c263c1ad0a650c3e579830f89e60c3e57a830f89de0c3e24d830f960e0c3e049830f82660c3e14a830f840e0c3e105830f894a0c3e1e7830f964a0c3e18784c7933e131e3a684c7939a131e30484c78bc6131e2f884c78696131e0ed84c782d6131e0c184c78d92131e36684c795d2131e57384c78e6a131e0b184c792260d4e04288e2861f1294187c20b061f126c187cb07061f024c187c133061f0a54187c207061f147c187c34b061f117440d4295962a0a5614a88ec8267131c099c133061f126c187cb07061f0c3c1a9cafd06a7267c1a9c52906a72c241a9c11106a7143c1a9c20b06a712941a9c3cf06a70d4c593c5e3164f21cc593c80f164f1224593caf3164f23e4592caed164b05ac3f74353960e0d4e1c38ae8861f04cc187c49b061f2c1c187c4c7061f082c187c4a5061f0f3c187c30f06a7247c574430f960e0c3e439830f95460c3e248830f95da0c3e0cd830f8a520c3e088830f96120c3e0b58b2485c714a45844133893604ce1e7813382660b8e57e82e391362ba2099c0930267131c099c20b026704cc171c2e3061f0d4c41442e38e9a0b8e26582e390360b8e57682e3867a0b8e0c982e380c62252099c49b02672c1c099c0930267131c099cb2302672ba4099c50f02671064099c20b0267129c099c3cf02672c9c099c13305c72464171c91305c714b4171c3fb05c72c24171c2e3061f0344187cb2b061f17c4187ca57061f2bcc187c30f165b20a4596c74d165b2bbc368c4cb0da10c3e139830f90e20c3a595ca75165712a4595c66d165728641a94b27960e2c9e2f18b2780a61a32591c49b16472c1c591c20b16470f3c591c37d1647178c591c87316472734591caed15f7014c0c944c795d2131e28784c78126131e24d84c7960e131e10384c7894e131e1e784c7918e131e38984c790de131e1c384c6861f126c187cb07061f1294187c3cf061f2bbc187c30f15f5231e15188228127082c049c0931035131e26388c7883e2c82099c91902670df420040938fa6024e57a80939646024e27980939612024e27c80938a1e024e3f0809395d6024e57780938eea024e24d8093960e024e2538093841a024e2528093882a024e12a809381fa024e07c8093918e024e08e8093810a024e38b809395d2024e27f809395ce024e2b8809395fa024e2fd80938bde024e2ae809391b2024e48980938266024e3a680938e5e024e0498854918f2bb4463c7d3118f2bd4463cb23118f13cc463cb09118f13e4463caef118f1dac463c49b118f2c1c463c20b118f1294463c8c7164f1c4c593c281164f2bcc593c4a3164f1b44593c16b164f23dc593c0ff0541231e57688c7882e231e4638b27867a2c9e3f78b2796322bf2592c80f15e52c8e3f08b2395d62c8e1d48514901f2c1c407ca57101f2b4c26342818502203e13c880f95e6203e4078b0896432bcc590c0cd04752c7e57a8b1f96122c7e2798b1f92420cd258ec6ab163b11742484b1b95da2c6e02689fc96332ba458cc91f0c610a5614a8b1995a62c663108b19962a2c6657a8b19901e2c661408af2801300240b74b1789e22c5e1cb8516962b) (ReplayFast.packedGroup 6 0x83400ec4a5003b0f3c00ec01d00572bf4015c33900571144244401d89e6007657a801d89de007620c801d95da0076375801d803a00ae389802b8dae00ae3a9802b8c2200ae30c802b88b200ae318802b867a00ae0b7802b82d600ae3d8802b8e1600ae013802b8f0e00ae57f802b8ede00ae199802b8056014e246805380da14ca013c4c513b90076277801d95da0076579801d82d6007658c833c803703d400dcaed0037126c00dcb070037024c00dcadf00372b4c00dcb090037082c00dc4a500370ea400dc6470037007400dc01b004f0454013c3c5004f152c013cafd004f13d4013c02700a72bcc029c16b00a72c6419e4027960e009a00ec49b003b2c1c00ec093003b2b4c00ecadd003b0cb413c401b8416006e07a801b8936006e583801b803a006e19e801b8036014e57e805396322bb2018caf3006308fc018cb4b0471006e252801b841a006e253801b8416006e24d801b960e006e049801b81ea006e00d8052804f2b4c013cb09004f2b74013c3a9004f191c013c6eb004f2bbc013c673004f1ad4013c86d004f22c4013c1ad0541007624d801d960e0076049801d95a60076584801d87520076323801d894a0076106801d894e0076105801d81ea007600d801d95da0076033801d804e00762db801d81f2007608d801d8a4200760b4801d95fa007600e8031873e00c63188030804f126c013cb07004f024c013c3a9004f13d4013c49b004f2c1c013c4a5004f0834013c4a7004f024c013c0f5004f2bb4013c3cf004f082c013c01b004f1df4013c631004f2b4c013cb09004f0ea4013c647004f05ac013caf3004f2694013c6eb004f2bd4013c753004f1e1c013c82b004f18bc013c70b004f1484013c7e5004f2bf4013c555004f20dc013482b95a620ae584882b8dd620ae36b882b883219ca033c0f500cf2bb4033c49b00cf2c1c033c09300cf2b4c033cb0900cf0ea4033c64700cf1294033c16b00cf0f3c033c067105720ac573485d8df62bf2415caf310570ea4415cad310572c24415c6eb10571454415c4f510571064415c71310572bd4415c75310571e1c3b7c6870edf2bbc3b7c8850d69191e277851480a72bb4029c45100a7014c0c9452181ea14865768521893614865838521812614862288521894a14861068521894e1486105852180361486029819284f32c2413cc4770919006e56f801b8752006e569801b9612006e1be801b83ee006e1e0801b8ca2006e1e2801b961e006e57e801b8672006e1fd801b8236006e574801b9226006e13c801b95d2006e56e801b95da006e228801b8672006e569801b9612006e0c9801b8916006e582801b808e006e23c801b8a66006e00d8b0a84f32bf413cc9f515cd07de1be81f7880607de19c81f795fa07de48f8ae881eb126c07acb0701eb024c07acad301eb2c2407acadd01eb2b7c07ac1f701eb03d413cc3a904f30df413ccae904f3247c13ccafd04f30ce413cc40304f3145413cc527133d03d624d80f5960e03d604980f595a603d60fb80f5841603d607a82798a4209e624d8279960e09e6049827995be09e6569827984f22c22290c5150a430ecc290cb090a431bac290c9eb0c6d09e61be82798a1e09e627982798a4209e657a8279880609e619c8279866609e657e827995fe09e648782799202238207acaeb01eb126c07acb0701eb024c07acad301eb2c2407ac6eb01eb07dc07ac20701eb082c07ac4a501eb0f3c07ac27901eb1dbc07acaef01eb202407ac81b01eb176407ac64701eb03d4415c7130a291dbe1e7876f894a1dbe105876f89361dbe583876f81261dbe569876f96121dbe56e876f83ee1dbe574876f923e1dbe57e876f8672266a263c4f1098f0e5c28a427995a609e6584827995ba09e6375827984f2131e263876f90121dbe415876f8ffe1dbe1a5876f88ba1dba415c08510572bac415c787105703d4415c7e310571454415c901105714a443a481384e2209a13ccad304f32c2413cc6eb04f32bbc13cc81b04f3176413cc64704f318dc13cc27910270704409cb1f1027238c409c90515d120064708801936e23ca3ffcb090fff038c3ffc4ef06691bae3f086eb942e2baa0fbc49b03ef0f3c0fbcb0703ef1bac0fbc09303ef081c0fbc20b03ef129c0fbc4a503ef2bbc0fbc53b03ef206c0fbc80903ef02140fbc1f70fff205c3ffc8130fff191c3ffc8050fff107c3ffc7870fff1ffc400c3b315211ffe58387ff95ba1ffe56987ff96121ffe42e87ff89ea1ffe28a87ff95ea1ffe3a987ff95e61ffe59087ff819a1ffe29487ff84721dbe248876f80c62b12323c76f0c8f19dc323c7350c8f18dc323c3b30c8f13d4323c5150c8f106444241f7841607de24d81f7960e07de04981f795de07de40481f7810a07de40d81f7879e07de37581f7900a07de10381f7894e07de25281f783ee191e3ba86478ede191e33a86478cee191e39a864795ce191e041864795fe191e57586478a76191e20f864795a6191e58486478652191e31b864789ea191e28a8647928a191e57a86478832191e4708647910a191e52f864784f22c820fbc20b03ef126c0fbcb0703ef024c0fbcadd03ef2bbc0fbc80903ef0f3c0fbc6eb03ef20140fbc41f03ef2b4c0fbcb0903ef12940fbcae903ef266c0fbc33903ef0d040fbc33303ef2bf40fbcaff03ef191c0fbc57f03ef))))) (q (q (q (ReplayFast.packedGroup 6 0x6425a46258c4a2bd2443cd47110f23ec69c48859cc2221673b88859cf22216733888592d2396a43acae910eb18a44ce486d883e13aa013c629004f009c14c48378f7220de1ce88379e1e2832415c4b108151ec65248afe8edf2ba43b7c91715391c9e2ee86288e4715cc3be468395e21a0e0f086828ddb132c28c461381c6184e06086138f6e184e3a2861391ae1f022e1ceb70b870d0475a45bf95ee16fe51688268b67107c2d9ca570ba9048609083588b071f843254555947e124a29fca4915fd1486328853e867f268c57e429d8e9a20a20afc15f15dd0a5657582958c6e0a5646785b083af18dc0ebc1d7144d09662c18ae8841b395c106c79d041b39d4744420b89e61462103c29d15ed02d613885b280a7221c28a401b80a6006e575801b803602d657b80b5816a04720e3c5c315dd05de19885be816b006c401405380a602d600d880280a7014c05acaff016b126c05acb07016b082c05ac20d016b02d40bbcaed02ef05dc0e3cae9038f07b40e3c8ef038f2b9c0e3c4ff038f2bf40e3c9af038f020c5774177816a05de0298177803605de24d8177841605de2528177879e05de57b8177960e05de538817795fa05de576817795fe05de0bb81c78fb6071e57a81c795de071e58381c7865e071e04e81c79036071e14a853c82ef2c1c0bbc5b702ef04740bbcaed02ef2bfc0bbc177038f1f8c0e3c9ed038f2b9c0e3caef038f020c4044177810a202205ac053016b2bfc05ac01b016b2bdc05ac49b016b2c1c05ac207016b082c05ac4a7016b129405ac3cf016b096405ac521016b047405ac1c1016b16dc05ac0b502ef05dc0e3c33f038f182c0e3c085038f071c577433f95e60cfe10e833f8e160cfe14c833f95ea0cfe001833f8c260cfe131833f8ba60cfe27c833f89f60cfe0b5833f851e0cfe44c833e82ef2bcc0bbc7db02ef0bf457a40b595ee02d658380b58b6e02d653880b595fa02d608e80b595de02d64c080b5901202d640d80b595ce02d604280b5806e02d603780b582ee02d63ba80b58fb602d657a80b5882e02d60d180b5887a02d657480b586fa02d608b80b5865e02d616080b482ef20240bbc08502ef07040bbc7e302ef182c0bbca2702ef1e1c0bbc9ed02ef1c2c0bbc55502ef1a1c0bbc7ef02ef2bd40bbcb0902ef00240bbc41702ef295c0bbc1770f5516de4828ae88aab08742aac70b0b6d148612c852187661486029852195fe148624d8521960e14861058521894a14864c08521903614865738521873e14860f685218c62148657e85218fde14860c9852180c6148621e85218c921486150852196121486277851484b3014c12ccaff04b3082c12cc52104b31dd412cc76b04b31f6c12cc73904b3202412cc08504b3096431f452180a6148657f85218416148657785218e462022029c0530a43006c07040538036014e24d8053960e014e02985218ed614863ed852195ea14862908555928a155649d85548ab713e428a455595ee15562d18555900e155617e855596121556139855595e6155637683b68a43082c290c5210aab019c31f4295960e0a562d1829585fa0a52290c0530a431f6c290c76b0a431dd412c429596120a565798279959e1caa12ccaf504b3006c12ccaf704b3126c12ccb0704b3081c12cc20b04b3129412cc3cf04b32ba412cc52104b32c2412cc27904b32bb412cc55504b32b3c12cc89b04b32bf412cc7ef04b30a5412cc55b04b3201c12cc2fd04b305bc12cc27304b30964393ca750c9d1556577855595da155635585558ade155621b841484f32ba413ccaf504f32bbc13ccb0704f313fc13ccafd04f309e42aac6ab0aab105446c427995ee09e65838279939a09e6567827984b209e630482798be209e652b82798e1209e2290c5a315e9014e00d805395ee014e24d8053840e014e1058053879e014e029852195da14862d885218aaa148658485218a421c9e03386368c5f2ba4317cb070c5f2414317c5c90c5f07fc1e845b78b6e0a62290cb070a4313fc290cafd0a432ba4290c9450a432b1c290c5210c5f2414317c4c50c5f1c2c2dbc6130b6f2bd42dbc2690b6f13cc2e9455589361556583855580a61556576855595d2155627f855595fa15562d88555803615561e785558aaa16de49d85b7863e16de56385b7928a16de5b985b78b6216de58385b7891e16de48285b78bf216de3f185b78e1616de3c385b795ea16de35385b785fa29822aac20b0aab019c31b42798ab6060a029c01b00a72bdc029c49b00a72c1c029c3cf00a7014c13cc5b104f309e42aac6370aab25142aac93b0aab2ba42aac5210aab24142aac70b0aab15542dbc259100d155657a855594e6155657b8555900e155617e855584e6109a290c5c90a432014290c1ff141109e6105806684b32c1c12cc5e304b317c412cc90504b3244c12cc70b04b32bd407ac26301eb09a407ac72715e5024e5838093819e01b648c85e280a7126c029cb0700a7082c029c06700a716c4029c0530c6d019e042885680a7113c029c93b00a72ba4029c31f00a71b14029cb0d032500ae57a802b9262096200dc49b00372c1c00dc09300372b4c00dcb0900371bac00dc20b0037006c015c515005727ac194401d87ba14fa00dc49b00372c1c00dc09300372b4c00dcb090037006c00ecaeb003b03d400ecaed003b2b7400ec20b003b) (ReplayFast.packedGroup 6 0x12942a34a59873a2962146c1610519250e577894382b6250a202caf7080b10145a7cb8d10a90b5e16b84308aa315441c84b4396862c1a5a6c94f09512d2e73f820c959321cc0c9436395920d8a2e7caef0b9f01f42e7492589f224923d2caef0f4b01f43d24b4995da2d262c58b4983262d260a6816a955b277c5564b4783e20d2a5a2caf7168b1fd44114237846e2d165a482389687295c2dc47ff81821ffa599cb07166712cc599cb330e05293e03e8a4e968305a40cd4a6185b6298653084ce967f186c044479d8f3a25e259ec30706c52cee23a865c96730844181480d901a2bd2415cb09105713cc4154b3789d22cde04b85d4966b2bdc59acae1155d2cce24b84e8966334c4598c1ad1a5d09762cd825c93932b644e44b2f89762cbe1b985d490bf3dec42f4b2d86fa2cb648c85d494b71ee452dc39d14b5293e5778a4f828a293e0d481c885bb0b74527ca4f165b3974595464594a219163228b2d86ca2cb66a38b2d91f611f2064caf50193036406449db91f2124a427c3a905e112d632e84b5909e12d654f89da86b70a3c1adc65106b70dbc201401395de004e03e85cc801f2b9c007c4b5001f0d6c007c00f0027004c5854b2b86d62cae73a8b2b856e20be747882e8033006457348c395e6230e4618298905f00044174b27971e209a064c0c9164f01d412d4b2388962c1a58ec0070541097e031825f80ca097a2e6c5cd15dd2c6624b84ec8db71e6451f428385061b6a586c7790f1b1e344f64afb8c8a2942549c78d15270b74549c9ed152521f657a887d8fce21f2564c089060d2b1e6318ac78bda3192562c4b30ba92ad616e8a4e95472d342a24a9d882a072a549ca4f0419106e20d8c8895231dc4548c3851523376c548c4cf152323ec530c47d06c1250e03e88088f872c1c3e1c37b16051e9657787a58e9a1e960e887a582962bb233fcb070cff273404942b7856e250a1c8cccb07210bfe33f82ff99960bfa17ccccb05f10c1e665830680170adc0054505856e14122e1c5c30f490dae15b836a8ec30adc3b043618cfe0d82165c2cb0f8719fc3e145618cfe1586165856094a319fc6c44a4f856e391251fc5c31d71005e00b8d4085f70bec6864a25802e350a50ac67f1b19283633f8d9093db0adc72349c1856e39224bcc5c31d7524762e18ebc91a30bec68548a19ce6228672b88a19d1e27b2312c9c109cd106e645841b81b61892157c497055f1114157c2af0837058420d472d945a1cae20a8af48daf2bd436bc7d30dad0e8e48b83a3923a0e8e3828afc8727017c1c9c06104bd08362e1820d9cc2083672e820d9cf20836746820d8f3e0836000820d874608361c9820d9d760836532820c875f2bbc1d7c149082d091e2268490813f2bbc04fc3af013f021c04fc5b5013f027c123c0f10a21027e04f8247810e091e2da82478396091e02f82478ce6091e1998658813f0ebc04fc09f0a21061e0af818782c2061e0a6818795ce061e57681878ae21cb204fca29013f228404fcaf1013f1ce404fc15f013f0f3c04fcaef013f021c04fc7e1013f0ebc04fc7d3013f2bd404fc95b013f283404fc255013f03e404fc77f013f027c0c3cae9030f03ec0c3c4f3030f13ec0c3c253030f092c0c3c0f1030f10540c3c1b1030f068c0c3c1af030f1cac0c3c187048f2344123c24712f3107c4bcc79512f317244bcc5ef12f30df44bccb6f12f32bf44bcc9790ba9234607888d195e6234625c88d1869623460af88d182d623464688a1595da28563a686cc848f13cc123cb09048f2b5c123c419048f1c4c123ca150d15061e584818795ae061e20c8187879e061e0af8187875e061e26e818789ae061e26f8187944a061e54c81879232061e48981878236061e08a8187923e061e123818795fa061e5738187865e061e1608187912e061e2018187918a061e0688187830e28fe2928a3f8e260d2a512ca79144b295c590472b89e61cae584872b95ae1cae129872b84961cae20a872b83621cae0d4872b8e56289644d8a258bc628962f88a2595fa28961be8a25883e28961978a258236289608a8a25886a289624a8a2588d212b2506c3af0a292666110829891430ebc450c8a11333275c58348a195d222864cc88a195da22864508a0d939a283250bc62d10a928463168182941b2bbc506c5cb0e711cae583872b95ba1cae20c872b89e61cae2e2872b96121cae508872a93eb293c67f49ed9cde20be2e1882e92b72bbc4adc087039520be745882e91b71aa446dc9bd15e523164ad8afc8597005c165c2cb1a91005e17d8017802e231668588c591b6231657988c5918a27b60bc8d1491b70bec46dc01711b7342c46dc8c50deb195468b467f91b619fe5498af0856f1bd415bcafd056f0adc33fc67f15fd26d65208600935f064c4d7c141088d1cc654187318e62139a4d3c809134f072c4d3c05f12a522e648f88b885f7332c17d467f8cfe269e4da8ae6864b2bc4192c753064b1f6c424424795fa091e15382478872091e1608247856a091e1238325864a269e0228b0a92df113c4b7c9cd12dd267604185b4922b2c1c48ac9151591266e1e78518850729443a24275850609d613a868a90eb063c43ac1bb10e9261e4c3848892d30ccc512490f88a6243e125829a919f2b9c467c6751569226657a88998ea6226638588998fb614ba00cc35b0033)) (q (ReplayFast.packedGroup 6 0x215205ec3a90a2901e65788079893601e62528079879e01e60cc8079823a01e657b807995d201e61e680798e6e01e6247807995ba01e63398079961201e6277807981d601e65768079817a01e63be807995de01e62bf80798ae201e657e807995ce01e603e8079839201e61a8807980f20f16299893c81d72bc4075c19901d70474075caf701d71cdc075c67301d72b74075c4a501d70f34075c6b501d71964075c9a701d701d4075c0eb043106661d481998a220666401819995e206662528199879a0666577819983320f160af83c582920f160ad83c582860f1657683c595ce0f164be83c58e5e0f1632c8672833301b40ccc3cd03330ea40ccc3ff033306641e2caed078b02744454199875206660cc851485af013c3be4199879a06660368199875206661fd8199879e0666577819987fe06664458199889e0666244819995ba066626d819995e20666319819995fa06664e68199894a066626581998da2066640d81999012066650a819980d6066603b8199961206661e08199878a0666293819982d20666340819983320b5e16b81a491172bc4445c49b11170f3c445c3cd11171cdc445c48f11172b74445c6731117222c584494395ba250e4e68736879b0d041e6caf1079b0ccc1e6c339079b2bfc1e6c3cd12872bb44a1c8f9128726544a1c94315cd0f3657483cd86720f361e68afc8d031a0457646d195e61b4657886d195de1b4657686d182921b4643986d09377094c40d43cd80260f3657383cd8ae61df2141c2830799184e30983cc8f6f1edc1e6488d93762232340c1690d01285e48f8afc8633047418ccaf10633101418cc85506332bd418cc653063307ac18c497582be25d60a4897582b625d644b8ae6914310d44ba458d963a1632283cd3d06d1108668382fa8463397c118c77904631dc4118ce7704631e34118cab504630004118ce5b114107f60fe850680db01b4118c511075101b6578806d893601b6583806d80da08c656f823195ee08c6401811c81932bcc064c2310841028619a80a181420322036caf100db01b450bcb07142f126c50bc5110751275627c851c896f043425bc8e90ef90dce1b984b692df2794573406d80da25be28883a8927b0a8449ec4350925207e40f8af680db2ba4036caf100db126c036c93d00db2bb4036c3cf00db01b44b7cafd12df24644b7c73712df27344b7c8731341087e57f821f926e087e4b7821f9316087e5b6821f8fca087a49ec9ad127b2ba449ec919127b2bc449ec737127b21cc49ec4a5127b2bbc49ec149127b285c49ec49b127b0f3c49ecaef127b19fc4ea4937926e24f649e8a258ce217224eac14913ab24644eacb1313ab013c564496f931625be4b784fc80db275403646d18da22bba50bc56f142f1b145894a15879e285624d880e856f0dac15b4a0d8e9a0fda4fac77d13eb0e0c573433b86761df24f6c04f0ef927062b9877c85070a0c58449898f8a262609a86028bfb34542fecaed0bfb34e42fec38f0bfb2d742fec9f5167904a609481ca8ad317942b4c5690bf925e645d8ae692df20fc10fc667043f087c5664865889e21964e6885080db01b4583450d84c6285a195caed06571b1c195c32b0d9d1326088849089772c2425dc53309772a8c26443a7801a0e9a1d5c6db075714341d5438195ea0e0625d838189720e0606c838194d60e061c082608d471a8c43240bd817a2ba248ec46f123b262420b448b8a66122e24582a088d32754234c96f15f90e9e23483a796160e9e23983a6891710d4245465795de195e20a81c88b871b6c2e1ca590e8906160c2834a8b53068c2d4454f8b86153a1d5c3ab147d0da65128368802f005c32b48d1944a195a17dc2fb1a491b7e17d8d2286bf23446914307860e0d7a1e5c3cb12390eb61d6897885cb0b944e042df85be27b21b4c3691419195e36f8a0c86cf0d9c50a43918cae28521c4c389072112b608c84ac811f0f3c0474a9d953a2bba5b4ca9d15dd2c065808b089387270c574470d8e1a2bc24f9c9f3160d2cbe5978b06958b2b145834a4f949e2bba398c3cf0e6121d60de8874933b26745774b67922227724cbc0b9132d2d962d68af096232c445834b05960a2ba2505c571141516160af858488270f3c20949498766252211bc23715e5035e06b8af48c4b18945834ab395662c2258ac62d162927960b289e481ef0ecc07b4b5d9a622d760dc8d2e94a31d34528ca0b14a32b9c528c07d10111e666d187999a3e1e62235cefb08d7034477e43a788d60a82186caff061b0e9c186caff061b021c186c32f0619270e48c877c8657270c195488583fe14923d5cb5d11b51c7e73b871f910a39a21b2c36514a11b5621686d584461b5638f87aa85ef1b8c17bc2f70da92d8e2208488935f27344d7c919066d1e7e3cf891c8f271e4c4e0482f9cde20ba2f5c1410bd726bc2f5c44702ad05b62f5816c96c30d041744b5f8bda0a625aec2d1158f318c563cc65158f2b1c5aec5df05312d6e3fa8828969f2cf423e42bf98f20afa4b1c4f902d51e8e5a789c080031e8c000c00112c7258c74648cd810a0c3241bcb07106f247c46647999a722bea371c36b0dc70adc371ce750dc73a2c371ce850dc71b8c3ccc799106f25e441bca3f106d271658389c5920a27125a7c7830f25207e5a7881e81af035c5adc1af04c12d5e072826096a3) (q (ReplayFast.packedGroup 6 0xe0656e83818e9a0e061fc8381960e0e0656e83818e9a0e0651183f680f301e41c0c74d07032ba41c0c41d07031cd418c407993a201e61d48079863201e63e9807995ea01e62ad80798e9a01e650a807980f20e0656e8381939a0e061c08a37879e28de24d8a37892e28de26b8a3789be28de3bf8a378dc22842512caf3144b14340c14a11875228463398a1189fe284657e8a1188da284642a8a11878a28421c0c3a90a2101e618c807993a201e63e9807995ea01e65778079944a01e61e78079893201e624d8079892e01e63bf80798dc201e63c480798baa01e61c0807995ae01e65848079948e01e62798079895e01e21c0c9d107031d341c04a258f1221421c0c31907031f4c1c0caf507032bbc1c0c7e107030ea41c0c673070314441c0c4610703275c1c0c6150703125c1c0c77f07031e241c0c6e1070317541c0c381144b2bcc512c3c5144b0474512c46d144b0a8c512cafd144b1ba4124438195ea0e0625c83818a1a0e061c08416942b1cd418c49d1863227464e88a158e6a16b24eccad716b527461d48510927b1c4c41448398d4a20e649e8838938f057c4e3c1490c012536248894d820a25324bec9df0e052536577894d901225360e5894d885e277a0dac1b5129b06ac456489f95de227e0b08a9c8dd30c64374c07d0dd31ba444f493d85622bf2342c68515cd241e5748907922e2762361c6c315d9222e574888b8026222e440888b95ce220e57e8883923e0e7a407cb07101f2bcc407c80f1107295c441c7f5084d1a8622e86a08fab112c3eacafd0fab0c643eac57f0fab2bbc3eac89f0fab10cc3fd42338e0208ce28182339b6a08ce1b082338caa2d3a117cae9045f18c4117c04d142d089e1198227844e08be0cd822f829a08ba3c4c37d0f13166c3be46d1945a1f5234acae90d2b245c2ff463385b210522ffc9e90bff29443be4145828a17fe0b082a08b8f1db42e3c7890d9915ae22b8afc88f311e4574455595da15560a58b1a8a17229459543c39df60f0e1e18efc899b220c583408b81160236200808d87f6023604684cd80b62c2a264c5ff15e510962128af288f3172423ccb6f0bdd101657684058d2a10162b586ce87ff057c1ffc67503250fae3708af487cb1d4c42443d796822bb2036caf100db01b41ebc49b160d0f362e38aec878b1c4c42a43c18b661ea21ddc4c90e050e9e2658702845f08bc1c0431986320e9e1d48510863301b418ccb070633126c57842938baa0a4e240849085232144148c0ff09cd0a2e3148afc8393241c3db41a182be105a053cb07014d060606a8416814f0dc4053c5d5014f029c20040d795622c1a05fc9d1017f2a5443240a995d202a62ee85ee80f310544a6406d80da01e61d4807980f202a61be80a9815202fe5ca80bf95fa02fe05f80d788da2bda05fc0bf01af0ea428840bf8ce602fe03680bf815202fe03c80bf950a02fe5ca80bf95fa02fe1be80bf875202fe23680bf867202fe06980bf8e2602fe57980bf883202fe57480bf922602fe0fb80bf94ea02fe57880bf894a02fe25380bf817e035e22780d7938e035e4e680d78926035e2aa80d79612035e16780d781a219b2069c44f01a72154069ca37134102fe57680bf95e202fe57780bf829202fe2658b24815302a405fc3a90a2102a603680a9875202a603c80a983ee02a60e480a987ca02a658780a995fa02a657480a9922602a608d80a9822a02a608e80a98ce602a657880a9893602a625380a9894a02a61e780a9816202a620c80a981ae02a605480bf95de02fe06980bf961202fe56980bf81a202fe2f880bf94ae02fe57980bf817e060657681818e9a060632c8181934e060646c8181933e0606071818183c606060a1818180d6060620b818181220606059818195ea06061ac8181834206063f681818a160606149818187ae060614881818516060205fcaef017f220405fc6b5017f0c3c05fc149017f117405f40d38752034e1e080d3948a034e3a680d2839301e40e4c9ab15d1035e03c80d78752035e57b80d7823a035e1c38ae881a72bb4069c45101a72bc4069caef01a70524069c30f01a72024069c4cd01a711e4069c06b0d0102a61d480a98a2202a603680a9839202a603c80a9875202a60fb80a995d202a648f80a995fa02a619c80a9823a02a657b80a98152034e56980d395ba034e5228b0881532bc4054c079015301b4054c1c901532ba4054caef0153172c054c49b0153129c054c4a501530f3c054c3a9015307dc054c3bb015302c4054c91f01532bf4054c33901530474054caf70153046c054c11501530df4054c85501531014054c5f101530c64054c62d01531c4c054caf50153107c054caf30153034c054c0a901af0ee406bc65701af10545ab40d395e6034e06b80d395ea034e57e80d3851e034e06c80d381a60e9e25183a783460e9e20a83a7886a0e9e1dc83a785820e9e11a83a788620e9e1d382ea87770ea428a435195a62d0a0e4c07903930ea40e4c38715d106661bb84ec81d714cc24640bd961202f625f80bd8776151203cc3a900f3144403cc19900f3047403ccaf700f32ba403cc3cd00f32bbc03ccaf100f3129403cc079017b050c05ec975017b19643394079879a01e603c80bd889e02f60cc80bd823a02f657b80bd891202f61f580bd939a02f605e80eb8da203ae38980eb946e) (ReplayFast.packedGroup 6 0xa1e5a28287850e0ace3c682b38eea0ace65182b39cc20ace6cc82b3967a0ace3cb82b39b460ace23e82b38e020ace1b082b38ee20ace26782b3956a0ace16d82b39cba0ace1b582b39cf20ace73a82b380020ace74782b38f3e0ace0af82b38e720ace74a82b3856e0ace1b582b39cea0ace74582b38f3a0ace3a882b38e7e0ace3db82b395fe0ace44982b395de0ace78582b39ef20ace18c82b390120ace40d82b3882e0ace46582b38b9e0ace03b82b383660ace0d182b385b20ace57382b390f20ace34382b38cd60ace33c82b38b5e0ace43f82b38b8a0ace33082b3906a0ace74282b39ed60ace36d82b38e8a0ace18082b39e1e0ace2a782b390d20ace37182b39df60ace1e182b392ce0ace15986348657057c195c3c506570474195c2a30657092c40d432795e60c9e18c832786420c9e1d4851082e72c240b9c173064f2bd4193c4f30ce505ce045817395e605ce1d48173863205ce0b983278a360c861e78321803607da0b9caef02e7022c0b9caf302e72c240b9c31902e72ba40b9c7d302e72a940b9c7e702e7190c0b9c82902e70c840b9c15f02e71ce40b9caff02e70ea40b9c41902e713cc0b9c173064f152c193c52d054505ce5838173863205ce57e817382e60c9e44d832795ce0c9e520832790fa1e92190c15f06430ea4190c31906432ba4190c2a306432944190c77d06430df4190c401064314b4190c51b06431674190c3cf03ef1f4c1f2408b811619ca0b8caed02e305ac0b8c7f502e318b40b8c38102e312640b8c58b02e3031c1fd408b8752022e190808b95de022e1fc808b960e022e195808b95ae022e003808b8832022e024808b95da022e0af808b8632022e574808b8e72022e404808b9036022e57f808b80fa022e035808b80ee022e573808b8cd6022e2d7808b864e022e0b9808b8892022e155808b8326022e318808b808e022e1be808b9226022e04581718c4205c657a817189e605c627d817184a605c60d98171849605c62e28171863205c603e817195ce05c633581718b5e05c603b817180d605c65838171875205c627b8171899a05c6156817190f205c641a817190ee05c614c8171800605c6147817182e207da045c3a901170474045c2a30117022c0cd43f9892e1442195c32106570124195caed0657057c195c3a906572ba4195cb0906571444195c3cf0657125c195c0e706572c1c195cadd0657226c195c19306572bf4195c63106570ea4195c30f0657149c0fb432180920c86190832b95ea0cae576832b89f20cae0b5832b86560fe60af83f987f210765928afc87f7013c2f743f9960e0fe60af83f995da0fe657483f9923e0fe6318833c86570c84195caf506570124195438191920e063118ada86572bb4195c15f0657263c1d3432182be0c86024832186320c863e9832186560c865c2832195ba0c8656b8321960e0c86584832186420d8e316881286570124195caed0657057c195c3190657132c195c16b06570ea4195c32b06c718841b1c11d06c70cf41b1c19b06c718c41b1c37d06c7121c1fd432b82be0cae18c832b95d20cae024832b89960cae3e9832b96120cae4aa832b86420cae195836391360d8e5928afc86570c64195c0490657057c195c7d306572c24195c95506570c84195cb0706570ea427b4327960e0c9e5748327920a0c9e2e483278da60c9e0ff884a86432bb4190c4cb064305ac190cae906430e9c190c4b306430d3c190c33d0643115c190c63106432bf4190c37d06431cc4190c91f0643139c13dc01b109108fe63c823f95d208fe380823f8a0608fe6da823f86c208fe354823f86c611f211ecb09047b222425a4237865e1a220c3caf3030f17bc0c3c0c7030f08fc0c3c16b065503b62b880ed8afe03b657380ed95fa03b6028832680f334e403ccb3d1a41017625c872c809301e4024c0ed00932bbc024cb0700930ea4024c31900932ba4024c67300931444024c735009313dc024c09d0093006c024c4ff00931804024c77f00932bf4024c7d300931bac024c9a10093267c024c8d900932bd4024cb0900931104024c11100931fec024c2a10093105c024c4f500931924024c717009301ac024c07700930174024c5f100931284024c1f700932b9c024c41f0093295c024c091009315c4024c23d009308dc024caf3009317bc024c27b009103b657780ed875203b618c80ed95d203b633980ed8a2203b639a80ed934603b624b80ed8b5a03b657e80ed8f1203b63e980ed89fe03b637480ed95ea03b640480ed839603b63ea80ed80be0a4a03ccaef00f32ba403cc07901db0e04076c0ed030f061c190c31906431f4c190caf506430ea4190c55b06432c1c190c9cd06431d34190c4ff06432bf4190c44106431144190c43506430f34190c4170643051457341878e6a0c62076cae901db0c64076c07901db2c1c076cadd01db0e04076c7d301db2bd4076c3f901db2734076c41d01db0f3c076c60901db178c076c89b01db2bf4076c37d01db0c64076cae901db006c076c3cf01db1dfc076c6e101db0ea4076c55b01db2734076cadd01db1d34076c67301db2844076c4a101db07dc076c33901db11b4076c18701db03b4190c1150643046c190c49506430f14190c8550643206c190c8cb06430ba4190c0910643176c190c1a3064110761d4851087f31cd418c4381960e)))) (q (q (ReplayFast.packedGroup 6 0xee577803b875200ee3e9803b95ea00ee005803b89ea00ee024803b95da00ee389803b89e600ee1e2803b856600ee445803b961200ee2e7803b943200ee509803b93f600ee2d7803b94ae00ee573803b917200ee22a803b904a00ee57e803b95fe00ee154830c80270ea4288400b8632002e574800b800e002e04c800b8fa6002e57a800b8752002e2ad800b8fc2002e024800b95da002e069800b8016004e08e80138546004e132801384ce004e28a8013960e004e24c8013892e004e57780138752004e27d80138496004e127801381ca004e124801388a6004e4ad801381fa004e21d8013810a004e035801380ee004e57f8013814e004e2ca8013851e004e57e80138076004e01e801386f6004e3e180138582004e0468013821a004e023804080170ea4005c51500170454005c31900170264005c7d300173774005cd4900172bbc005caf5001723ec005c01700170124005cd17001731e4005cae90017023c005c6a900170de4005c7e10017328c005c55100171b7c005cd3d00170e44005cdad0017036c005c08900170c1c005cd1f001734e4005cafb001736a4005c75900171e0c005c0d30017006c005cd990017368c005c74700172bb4005c00700170ea4005c55b00172c1c005c497001724ac005c23f00170e34005c2e500171dc4005c2df00173984005ce1300172ad4005ce5d001739e4005c56100171e14005c00b00271e5c009cb3d002711f4009c36100270f3c009c77f00271d5c009cf6b00273c2c009cf79002713cc009cb0900271edc009cad700271d14009cf4b0027237c009c1730027004c08dcafd0237039408dcdb302372b9c08dc0dd0237133c08dc39f0237235c08dc2db0237244408dc50b0f8104561d481158a2a045618c8115813204563e9811595ea04560248115811e04560698115803604565768115800e04561d481158ab604565838115892e04561e781158efe0456389811589e604561e2811581ca045620c8115889a0456009811595ce045608a811b8f2a046e345811b9442046e23a8490822b11e408ac5c9022b2c1408acafd022b0df408ac339022b24d418740e595de03964ef841681a70ea42884099863202660038099812e02661d48510812f0f3c04bc01b0c01023e003808f8752023e18c808f8656023e1e7808f8036023e300808f8fa6023e57a808f8ab6023e18c808f8656023e00d808f800e023e574808f879e023e300808f8fa6023e024808f95da023e57a808f8fc2023e0c5808f8efe023e370808f82b2023e583808f9116023e577808f93be023e18c808f8752023e583808f95ea023e27a808f879e023e44d808f95fa023e21e808f909e023e584808f8a2a023e579808f81e2023e0b5808f827a023e00d808f8672023e187808f88e6023e502808f8902023e238808f812e023e035808f80ee023e0e2808f8132023e130808f8c5a023e131808f84fa023e069808f9616023e247808f808e023e1be808e81330394337409795fa025e19c809789f6025e577809795e6025e04c80978396025e08a80978236025e1258097895a025e11a809786fa025e04b80cc83170c640c5c32b0317006c0c5c00703170f3c0c5c60103171f4c0c5c04903172bd40c5c77f03170ea40c5c15903172c1c0c5c4f503172bbc0c5c73903172bfc0c5cb0703172bb40c5c3a903170c640c5cae90317213c0c5c88b03170e2c0c5c8090317206c0c5cb090317226c0c5c62f031701f40c5c1a9031706cc0c5c4cd03172bf40c5cae7031722540c5c5810317064c0c5c04f031718c40c5cb05031715640c5c913031704d40c5c18b032b0a640cac8a703290cae1d48510832b16bc0cac8eb055905665798159800e0566024815995da05661d4815986320566574815982b206560ca832b879e0cae00d832b89320cae2d6832b89ba0cae24b832b89ae0cae3bf832b8fa60cae57a832b8ab60cae370832b82d60cae11c832b8b160cae027832b8c620cae2f7832b922629320cac3a90a210566577815995e605660038159809205661d48159863205660ac81958b5a065624b81958fa6065657a81958ab605ce576817382d605ce2268173832a05ce38181738c6205ce4ef817386fa22a20acc3a90a21022e59383f6800f057c003c049000f2bb4003c3a9000f001c045c6730117132c045c88b01172c1c045c44d01170fe437b40078116001e5798007800e056656b8159864e2c22003c08b000f2bcc003c3a9000f0c64003cae9000f05cc003c00702b30fe40accb0702b30c9c0accb0902b31fd40acca5702b30564195c5af06571714195c22106571064195c4d9101d0c9e1d4832786320c9e42783278a220c9e1908af48567106434d41738ce605ce0af8173811605ce193817395ea05ce0b982b3823a0ace15182b38496206a143c8890cc105ce5748173809205ce5768173811605ce579817382e60a1e5778287864e0a1e57a828786320a1e3fa828786560a1e279828788320a1e0af82878e720a1e74a82879bba0a1e6d982879a920a1e47d8287802e0a1e68b828798f20a1e354828786f20a1e06d828781120a1e1c482878dbe0a1e69e828787220a1e6d682878e920a1e3c1828787520a1e2ad828792560a1e68382879a3e0a1e69c828795f60a1e6d482878e860a1e3bc828785ca0a1e2b082878eb60a1e00582879c26) (ReplayFast.packedGroup 6 0xf618c803d80fa00f63fa803d95de00f6583803d883200f62e4803d8c6200f64d6803d879e00f600d803d864200f624b803d95ea00f6279803d89f200f6072803d807a023621d808d832602362c5808d954202360af808d829602360bf808d8efe0236573808d8eaa02363ca808d92120236345808d8b5e0236423808d8fca023649b808d95fe023604f808d9436209203ecb0700fb004c03ecaed00fb001c03ec03b00fb2ba403ec31900fb2bcc03ec9ad00fb0f3c03ec49700fb143c03ec07d011b1a8c046c917011b242c046c8ff011b2bf4046c457011b2c0c046cac5011b107c046c4b9011b2bbc043caed010f1064043c077010f013c043c5ef010f021c046c4f912f9021e56c808795ea021e3e980878fda021e387817a80fb2bbc03ec01300fb2bb403ecae900fb001c03ec31900fb18c403ec9ad00fb143c03ecb0700fb125c03ec3cf00fb2bcc03ec03b00fb01dc03ec45700fb2bf403ec5ff00fb27a403ec06b00fb0cf403ec96315e901de5a48077954201de2ad89928027001c009cb070027241c009cafd00270d24009c31900272ba4009c077002726b4009c3cf0027006c009c32100272bd4009c4f30027143c009cb070027001c009c03b00271fd4009c41900272b64009c01300fb01f4043c6a3010f242c043c7d5010f0c64043c49f010f1dfc043c757010f10ac043c5b3095101f6003807d863201f63fa807d95b201f614e807d8fc201f6577807d8bf601f6573807d80fa021e229808784aa021e08e80fa80ef004c03bcb0700ef0c6403bc9ad00ef01dc043c819010f1cd42d64077863201de5748077935a01de5778077960e01de24c8077892e01de009807795e601de0038077920e01de57e8077807601de56c807780d601de57a807789f201de27d807784c601de03b8087889e021e26980878872021e1508087882a021e0f880878e32289203bcaf500ef2bcc03bcb0700ef2cbc03bc0d900ef0a3c03bc4a300ef07cc03bc2a100ef12e403bcb2d164101ae3e989c880772c2401dc03b064d01262798049932624f201dc01300772bcc01dc03b00932bb4024cb0900932c1c024c4b3009309c4024c31900931ffc024c44d00932ccc024c6d900931754024cb370093104c024c0f100930124035c7d30141012624b8049803601261e7804989de0126279804982d6012657a8049869e011e3e9884880772c1c01dcaf300772c2401dc4b30077001c01dc90700772bf401dc625007700ec023c319008f2c1c023caf3008f12cc023c007008f241c023cafd008f1894023c4f3008f2bd4023c7d3008f1cd42d64013802619ca01dcaef00772c1c01dc49700772bcc01dcb09007700ec023caf5008f22fc023c27f008f246c299403b960e00ee18c803b8fa600ee39a85ac80272c1c009cae90027001c009c31900271064009c01300771c4c01dc9ad00770f3c01dc01b00770c8401dc49700772bd401dc4f3007713e401dcb0900772b6401dc3c5007700ec023caed008f0394023c43b008f011c024c491009311d4024c65d00932684024c7f10093253c024c971009325dc024cafd00932bfc024cb671599011e27980478e26011e20c80478b9e011e0238ae6807b2bb401ec43b007b2ba401ec4b9007b00f45a44047800e011e584804795b2011e51080479462011e51d80478d16011e32e804792ee011e577804795d2011e2e48047843e011e3ca8047810e011e2da804782be1dfa01dc0130077001c01dcb070077241c01dc03b008f2bf44d14041969a109201dcae100771d341e2401395de004e5798013960e004e0038013802600ee01d8041892e010628780418082011e5768047889a011e1dd804780a6011e5a48047827a011e31880478d460a4a020c01300832c1c020c0070083241c020cafd0083112c4d0403b8a220ea2009c3190027004c01dc7d300772bd401dc4f900772ba401dc00700772bcc01dcb07007726b401dc497007700ec020c74d00832bb4020c16b00830394020c43b008312e4020c58b007b2cb4318403b960e00ee579803b863200ee009803b8fa600ee57a803b89f200ee279803b961200ee4d6803b892e00ee27d803b8fc200ee003803b95c200ee42a803b8a1a00ee01d803d95da00f60b8803d82d600f6269803d968e111a01dcaf500772c1c01dc9ad00770c6401dcae900771f5401dc0070077241c01dcafd00772bcc01dcae10077143401dc50f0077126401dc4970077006c01dc3cf007713ec01dc4f900770ce401dc789007700ec01ec77f007b1b8401ec187007b15c401ecae7007b01f401eca4f007b0ad401ec2a1007b0b1401ec0d9007b02dc07c403b8e6a0c62009c00700272b84009caf300272c1c009cb3500270fdc009c823002721c4009c9ad00272bb4009c00700270c64009c4970027104c009cb2500271a5457e400b9612002e3aa800b8eae002e2d78998800f0ea4003c515000f0264003c03b000f2044003c11d000f023c003c319000f2ba4003c0070017004c005c3cf0017006c005c77f00171d54005c3a900171f4c005caf50017002c01ec4f5007b012401ecaed007b13cc01ec2b3007b222c01ecb09007b27ec01ec5af007b295c01ec8b9007b1fac01ec71d15f900ee1d4803b8a2a00ee047803b863200ee574803b800e00ee009803b879e00ee00d803b8efe00ee3aa803b8132)) (q (ReplayFast.packedGroup 6 0x5ce0b981df83be09963a68265939e09964d1826595fa099610b825582be09560ad859483bf05cc0efc25303bf2bb40efc19503bf2bbc0efc00703bf2bac0efc7e103bf2ba40efc49b03bf19940efc15b03bf172c0efc78903bf2b9c0efc44f03bf07b40efca8b10a105ce003817395d605ce0ca81738fae05ce57a817383d205ce129817395da05ce0b981df8936077e3c481df83be0956276825589ce095627f825595fa0956222895083bf126c0efc00703bf2bac0efc19503bf2bbc0efc7d703bf2bd40efc1e903bf05cc0efc1df04ab0a8412ac15d0491077e07f81df8936077e0ca81df95de077e00381df95d6077e57481df84a6077e57681df8f12077e42881df89fe077e57e81df8fae077e57a81df83be09564ba824884a70654129c49b04a7001c129caeb04a72bbc129c7d704a72bd4129c7e104a70524129c249042d066625781998a720662127c62d049f1fd4127c1d511a909264dd8518848f021440442358e16287a113c9d30a8d087e579821f8fce193a0f8c99d15cd077e22581df867212220ecc931191107561d081d5872e075658481d58ca20756415828e832b06540eac00703ab2bac0eac85703ab2aec4eb41cf8e9a0d220e3c0070c6d06565748195800e06560af8195832a071e57681c795de071e0ad81c795ce071e2b881c781f2071e51e8afe831718dc0c5c18b0c1503e657580f995ce03e62d580f981f2071e0c585b0838b2b5c0e2cb0903670e9446e41878bde061e3be81878382061a0cac14915dd062e2f7818b8efa062e0ea818783ba28220bfc31915d505ee3b8817b952205ee6ee817b967e2cf20b9c7d702e7023c57a4171810a195a0acc8af15f9055634f8af482370e0c577411583ba289a07ec333092903ee0e78aee81f32bac07cc5ab0c6d03c60cb80f1837a27da06dc44d091103665538aee81a70464069c997054102de3a580b78afa02de45a80b78b4a0aea053c32d014f11dc24640a19cc21c7a04fcaf5013f2c2404fc415013f248404fc03f013f14cc2904099882a02660418852811f13e42cc408d88720dca03ec69900fb1bc4246400b9612002e583800b959e002e379800b801601f64d58aea80170234005caf700170234005c29b00172bc4005cb0700172c24005cacf00171bcc005c9130017295c005c7eb001701f4005caf500170c74005ca4b001709cc005c00b011f1ebc047c427011f1dfc047c155141d0236583808d95e20236584808d959e0236379808d9226023652b808d8fd6023618e808d8fc202363fa808d80162122043c00715ed01f6578807d83ee200a03bc1d900ef077c301406b853201ae10189f680a30764028c1df0b9101263ae85d6808f19342d7404189de146a01dc4b912f9004e2b8801380a22b9a003c00700270ea428a40078082001e18c800795d2001e0038013802600ee589803b8076011e5768047809e011e48c804795be011e0238049893a01261e780498a1e0126439804986420126248804980a6012657a804989e60126584804994ce1bca023c041008f1c4c023c319008f2ba4023c007008f004c023c919008f2b7c023c3a9008f26b4023c4f7008f0c84023caf5008f13cc023c2b3008f2c24023ca57008f286c54c404180760106576804195e6010618c804195d201060038041802601065898041809e010648c804195be01061d48041935a010627b804190e6010603b8aee807b094c11a403b95de00ee01d803d800e00f6574803d920e00f657e803d933e00f6088803d802600f6589803d8ae200f6573803d838e00f60a288d880770c6401dcae90077001c01dc0130077246401dcadf00770ea401dc9cd007700f401dc03b008313dc2f1403d8e9a00f620c803d95d200f648c803d95be00f6389803d809200f6208803d961200f652b803d8d5a24ba01dc74d00772ba401dc0130077001c01dc3a900770c6401dc91900772bcc01dc4f7007726b401dc9d70077118401dc4d7007700f401dc04100772c2401dc06b00772bd401dc4fb0077098c01dc0cd00772c8401dc5e700750106579804189e20106279804184e20106066804195ea01062f38046807b2bcc01ec74d007b0c6401ecae9007b001c01ec919007b2b7c01ec855007b207c01ec62d007b21bc01ecaf5007b033401ecb21007b176c01dc25300771c643bf4013802600ee28a83a88027001c009c03b00272b64009cb0700272ba4009c31900271064009c013007b2bb401ec03d00831134020c07d00832bcc020c7f50083021c020c6a30083242c020c8ff00832cb4020c5b300831244020c51f0081021e5768087960e021e22680878c62021e24e80878a1e021e248808780a6299a03ec01300fb2bb403ecb0700fb00f403ec44d00fb001c03ec03b00fb2ba403ec31900fb01f4043c6a3010f0e8c043c90b010f23fc043cb2d010f2b14043c3cf010f125c043c50f010f107c043c4b9010f021c577407d95da01f6226807d8c6201f6123807d893a01f60888a66807b2c1c01ec013007b2bb401ec419007b001c01ec03b007b2ba401ec319007b01f401ec7f5007b2bbc01ec03d011b1a8c046c3a3011b245c046c90b011b23fc046c321011b1264046cafd011b2bd4046c457011b2c0c046c4f3011b089c046c5b3011b1094046c94f0a4900f6009803d95da00f6003803d807600f656c803d95d2) (q (ReplayFast.packedGroup 6 0x1040b8c0851011055e0ab851082b32bac0acc7d702b30274075415782b2055e28c815789e6055e57a81578766055e57581578fae18da036c5ab00db2aac577404182b201060af804195e60106020806d80da055e56e815782e2055e57881578dd6055e300815794f6055e53e81578566055e24481578672055e1ab815795fa055e573815789fe055a0b8c14915dd056641e8af282a70ed42a040418082054e2268b06828313c40a0c39b0a35010657980418082050657b814184e2201a05dcaeb01770a6405dc93913ed0106579804188860106569804195ba01062288041886e010605d804081d72bac075cafd01d7247c075c57f01d716c4075c83301d7181c075c61101d707e4075caeb01d72384075c4c5017b290c4ee40bb95fa02ee57980bb95d202ee48f80bb8e4602ee57380bb89fe02ee1178140808314cc020c2a1008303ac020c041017713bc05dc3dd156501b636c8b0680c3079c10b401d960e007656e801d95fe0076036801d87020076030801d8a32007600e80bb841202ee0a980bb95ea02ee05d80bd89fe02f604f8afc81772c1c05dc339017713fc57e401d95fe0076036801d8702007600e80bb95de02ee58380bb95ba02ee03080bb858a02ee56980bb961202ee05e80bb829202ee4c680bb840a02ee05d81598d8e056619c8158817b2c1c05ecadd017b02f40b8c44f02e323e424440bd95fe02f603680bd858a02f61c080bd803a02f657780bd960e02f603080bd95ba02f61d480bd8a3202f625280bd876602f656980bd961202f605d80bd867202f657e80bd915e02f636380bd916202f61d780bd842a2bd205dc0bb017b050c05ec219017b01d435540bb960e02ee56e80bb8a3202ee56980bb8a922c2200ecb07003b01b400ecad3003b2bfc00ec2c5003b0e0400ec061003b0dcc00ec243003b2bbc00ecaf5003b057c00ec3a9003b2bac00ec397003b2c2400ec519003b129400ec265003b007405dc5ab017705c405dcae7017711bc05dc0bd13a50076583801d95ba0076569801d95fe0076036801d87020076030801d8a320076252801d86e60076577801d803a02ee58480bb81760c76298831d863a081622789da81772bcc05dcb0701772b4c05dcaff017701b405dc3810177018405dc5190177129405dc37301770b1405dc24301772bbc05dcaf501770ea405dc3a101770e5c05dc3b301772c2405dc0bb040b1944102c91d0a8902ee04a80bb817608161028a1c863b2bcc18ecb07063b2bfc18ec06d063b0e0418ec061063b146418ec4a5063b0f3c18ecad3063b0b1418ec373063b090c18ecaf5063b057c18ec3a9063b0e8418ec397063b0ecc18ecb09063b107c18ec805063b081418ec4bf082d0816102831d960e0c76252831d95d60c7656e831d851e0c76001831d95d20c7631f831d863a2bba121caf50487057c121c3a104870e5c121c54704870864121c4a5048707ac121c1e904870a3c121cb010487090c40d437382be0dce036837387520dce1d9821595d608563eb821593d618da0a9c3a902a72bac0a9c7d702a70e5c0a9c3b302a718dc0a9c5ab02a72b9c0a9c37313a501865838061875201861cb806187660186569806196120186279806195ea0186030815382a60856594821586e6274a0a9caeb02a71f5c0a9cae702a716ac31b4061960e01865698061961201862878061858a018656e80618a8e018610a806180c2054e0af815389de054e04e815382a60e163638385870a0e26150838982ba2bba1c2c8d902b1054e458815287032bfc1c0c06d07030ea41c0caeb07030ecc1c0c8170703273c31b42c587520b1657582c58fc20b161d982c595de0b16162838182b60e060338636858b0ea4162caeb058b1f84162c3b3058b2b9c162c5ab0c6d01b6583806d95a601b6584806d95fe01b627a806d898e01b6288806d8a2a01b657a806d803601b603682c595d60b163eb82c595d20b1657782c587020b1657382c582b60b16162838593d60c9a162cb07058b06f4162c18f058b06ec162c2d3058b274c162c219058b083c162c1e705890e06574838195d60e060f683818b560e06482829486e70b4c1b9c9eb064d07be14781ef93a607be0f7898486d72bd41b5c1bd05290d3e583834f94be0d3e48088048527110420a409f8912027e220809f886a105a00ec3a1003b2c7c00ec09f003b0a4c00ec10500390cae57a832b9bba0cae47d8a6085bb0b6c16ec38505b90c9e57583278fae0a52186c46f06190c7657a831d920a0c7648f831d92260c7657e831d85320c76015831d86720c76114831d83520c7620a831d8dce0c3621a849285df056c177c0830b69077e57f81df865e077a172c7ad05cb0bbc172cf4b05cb224c3df42df8fda1f420c5caef03172ba40c5c417031710540c5c15f0317056c0c5c1cb03172b9c0c5c085031715c40c542c59156230a15dc91f0e450ace233849085530e9428a429396120a4e57a829389e60a4e58f8293813e0a4e082829381fe124a11ac23515d509f6583827d8bc6099e47c871a84cb2bd4132cad304cb2c24132c27f04cb129c132c4a504cb2bd4132cad304cb13d4132cb0904cb143c132cb1f04cb130404f4253924a2bd20efcaff03bf0e943944173832a05ce24d8173800e05ce575817395de05ce524817395fe05ce3f0817395d205ce129817395da) (ReplayFast.packedGroup 6 0x20241a9c1cb06a705741a9c97506a7133419c4261960e0986576826189fe098657e8261800e0986574826184fa09861dd8261920a0986489826184c20d4e1fb83538e9a0d4e46c835389120d4e220835383160d4e4d3835386a62bd2130cae904c32c1c130c00704c32bbc130caed04c309f4130c91304c32414130c4ff04c32bf4130cb1504c309841dcc70907730d1c1dcc8d9077310f41dcc441077302141dcc18b0d2509865748261960e0986003826195d60986577826195da098613e82619232098608f8261822e09861dd82618e3609864898261920a09861be826189fe098657e8261905209862e5826190ae098604282619576098630582618c6e09864718261880609864918261830e098613083b98ae225ba130caf504c32bb4130cb0704c31c6c130c5f104c3107c130cb1504c32c7c130c7f504c3194c130c3b904c316a413043b995da0ee63a683b98fea0ee657983b995d20ee658383b9939a0ee62f183b986fa0ee61dd83b991360ee630483b9938a0ee629083b991ee0ee61dc854b95fa152e3f6854b95ea152e2a585598fea15665798559800e156657685598fda156657a85598ab2158e0af85638c82158e252818a8ab32bb42acc0070ab32ba42accaf50ab3225c2accae70ab327940c5454b800e152e574854b95da152e469854b95ce152e4f2818a8a43001c290c7210a431804290cae70a43058c290c8490a4302143f1425f82d6097e579825f8c5a097e389825f8fea097e12f852082e3115c0b8c00702e32bac0b8c17302e32bc40b8c7e102e3152c0b8c41302e313a40b8c70502e30df40b8454b800e152e575854b82e6152e578854b8fc2152e06b854b8702152e13d854b896e152e3be854b8bde152e0ee854b8fc6152e04285ba896f013c25b4171800e05c657581718fc205c6209817182e2152e573854b82962bba0b8c00702e32bac0b8c7e102e303fc0b8caef02e3277c0b8c12702e30e8c0b8c1710c6d09ee1e7827a8a8f07fc2e441f185e207c657a81f182fe07c61cd81f1800e07c630081f195d607c60fb81f182be07c657981f18c8e07c62ec81f18c6e07c630581f1830e07c60ce81f18a8207c20cecaed033b013c0ce454595d615162d385b08a070f3c281438189360e061c08b6487d71d7c1f545418b062bc2293c4190dfd02660a280988a4305ac290c2a10a432bcc290c713151d01c649e80708a2f125c150450f8f7a1df2285c7b50a1716c40ef450386fa26c226ec4df091d127e1e7849e810f021c26ec00709bb047440142099cba082225bc6bd096f27f457640ff81fe2ba216fc2df15ed07de0fb8af088371c8c57442598322106a02acafd00ab096402a42b995ce0ae657e82b990760ae207fc0ff096d01260cb8048807700ec576419d833a2bb20f7c1ef15e1136e44f880889b318b4368447788ee2bb21e1c3c315ed054e0a98b0886af02e41ab42ef85de2bba0c0c0c1030109e613c8b0689a715a4574422d911a2c1a064c22d0191133602f8952898f1bcc58344c18bd62bb225fc71515e1022e0458af686a30d4458344b5879e26e2256c37d09b5106e0dd841a88431b7c210c6f5084106e613981b98fda201a0dbc1b9036d128e0ff8a9882f72bfc0bdce9502f721ec0bd441b8836128e1b98aea89431794250c5e10ac901e63a180798e8e01e66da80799b4601e632a807980f22bea24fc01b0efd1276577849d82c21d9a249caed092710dc0c94487805618fa23bc5710d9d028e58380a394ae028a23ac30708eb1e64119418595e6061625c818481bf2b9c06fc67b01bf210c06f447395da11ce5748473832611ce27289ec88e32bac238c3af08e30884238c63f08e30214238c5ab08e3164c238c59f08e32bfc238c4bd12d111be57b846f84e6201a15dc2bb15d111b6042846d83fe075a235c04f08d723bc576445595ee11561388806887b2ba421ec809087b072c21ec7fd087b017c21ec15d087b052421ecae7087b254c21ecaed087b0eec0f643ad809e1bea1d5c56307570eb41d5c3ab14b506de0d6858c834f08240d3cb2b034f090c0d3c2db034f133c0d3c361034f11f40d3cd31034f34bc0d3c1b7034f069c166441d82e61076524801c88032b0442b417f8fae05fe3e9817e87f7182c1fdc5b111990f9602783e5889e0f96362819282ef05dc57f43c58a4e0f161e7851a87872b4c5a243bd944e17ba1ddc91f07790ed61e7880483f32b4c0fc43af84460ebe11484a883b3076464543a3876614421cfc599073f0aa400e415986720566199815982b22bfa1cdc01b0a210e2604288088147028c58343859b360e1600d8d9887031f84578437399160dce4918c8886af11741abc0f303350c762b782c5886e0eba132c37904cb1544132cd0704cb347c132cd3904cb0e3c132c8fb04cb2cf4132cb3f15e9090e72f82439cae090e73b882e82f70d7c0bdc37902f715440bdcd0702f7347c0bdcd3f02f70da40bdcdab02f71d240bdc36702f7369c0bdc74302f70e540bdc79302f72bec0bdcda302f71c040bdc38d02f705ec5494215960e08562268ac4841339d4104ce730413299472b4205878e08162358b0883f301045844171810a072a09bc3b3026f106428b404995ea012609b80498e1e0126385804882af01b44f5404195e601060208157810e055e08e84d080832ba4020c1570083)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6640b6c37b02db0d740b6cafd02db2ba40b6cae702db272c45d410195e2040624d810185f204065848101895e0406403810184e204065798101820205b6276816d876605b6578816d893605b61d2816d833205b61bd816d86ba05b657e816d957a2b9a080c3b3020312bc080c4e1020310ec080c439020304040b6caed02db2bf40b6c8b302db0e940b6c3a102db116c0b6cae702db0d740b6c28f02db0db40b6cae902db15fc0b6c91f02d90cd658b837685ff2c2417fc0dd05ff02e417fc26905ff13cc19a42f996120be606e82f981aa0be645682f98172108a16ec01705bb159c16ec55105bb022416ec30705bb0bec16ecd3d05bb0e4416ecdad05bb0be416ecd2105bb34e416ecafb05bb36a416ec75905bb1e0c16ec79305bb158416ec78505bb1d8416ec47d05bb0d8416ecda505bb1d1c16ec77905bb1e3416ece6105bb1e5c16ec0a105bb11d416ec2dd05ff0be417fc47d05ff0d8417fc4cf05ff0bfc1dcc6551b690d4e2b58b06858b1df4162c7270bdd09de13b82c5822e0a8a160c15f058305244ab4261889e098622585e284a72ae42f1423b95d208ee4d28464830b0f3c0c2c51107d901c657f807188a601c607b86c880b32bbc02cc05900e301c40c2c26102e501c602c807195d201c658a8071800e01c60a48071901201c60ca8071810a01c65838071830a01c61d9807181ee01c63058071830e01c61f280718bc601c60408071922601c648280718d8201c635e807191c601c63f1807195ea01c63c3807180e214520c2c059030b05240c2c809030b02140c2c0070c6d060e1778afe81a7110c162408195d202065768081829202064048081810a020630580818c6e02060c38081809e02065b7885c80b3020402ccaed00b30164069c18501a71134069c0d303070df40c1c4e3030506160c18b0680b32bc402c408195e20206040805981a601660c1805980b22c1a040c081030b2c1c0c1408195e2020604081858dba06161f581858c020616003818595de06160c1818581a6061607b818586fa061631b81858c7a06160428185901206160e5818580be06160c2823b88f208ee57e823b889621420c2c37d030b2c540c2c007030b2bac0c2c7bd030b094c0c2c8ad10a1020657880818cea02065738081800e0ee202cc37d00b32bbc02ccae900b3001c02ccaeb00b309ec02cc09700b3125c02cc15f00b3176402cc81b00b3202402cc60b00b318dc02cc7e300b32aec02cc03700b3005402cc18700b323fc02cc90300b32bf402cc33900b3112c02cc49500b3100c02cc08100b3046402cc059030b02440c2c681030b15c40c2c013030b1adc0c2cae7030b0bac0c2c829030b142c0c2c2c10e55034e0c180d3960e034e57780d395d2034e57880d3962a034e00380d395d6034e3be80d38b92034e23580d381a6061613d8185812e061624b818587d6061609a818582be06162ec81859036061640481858c6e061655d81858fbe061635b818591ea06164148185898a06163c581858bda0616579818580ba08ea069cae901a71df4069c46b01a7060c069cb0701a72bbc069c0d3030b2bb40c2c171030b16243ef4171960e05c65778171800e05c607b81718c6e05c60428171901205c64f4817195fa05c60b8851881a72ba4069caf101a71724069c77d01a7060c069cb0701a72bbc069cb1501a7001c069c5fb01a715fc069cae701a72bf4069c28d01a7114c069c3b901a7112c069c60101a71b74069c0f701a70fac069c63701a70ce4069c9a301a70214069c49501a71d34069c80901a720a4069c05f01a71e2c069418395de060e574818395e2060e58a8183800e060e5758183825e060e3be81838b92060e235818386a6060e251818389fe060e0f68183830a060e57e818395ce060e13e8183851a060e22981838772060e27b81839336060e36e8183813a060e19c81839576060e093818387d6060e4258183934e060e20f81838f2a060e3a6818289472bbc251caf109472bac251caed09470fdc251c58909472024251cabb0a210fde57583f781ee0fde27b83f78c6e0fde55d83f790120fde036853e830b2ba40c2caf1030b04bc0c2c77d030b11ac0c2c353030b2bbc0c2cb15030b001c0c2caeb030b13fc0c2c1ed030b2bf40c2cae7030b114c0c2c3b9030b18040c2c6dd030b2a040c2c4f7030b266c0c2c3eb030b268c0c2cabb030b049c0c2c74d030b20240c2c5cd030b05140c2c829030b1b340c2c5c703090ee657583b982c60ee655d851086a72ba41a9c5c906a71df41a9caef06a7001c1a9caeb06a70f3c1a9c58506a709ec1a9c09706a721cc1a9c80906a704d41a9c5d906a72aec1a9c63706a7064c1a9c8f506a71aec1a9c4a3098904be577812f95d204be578812f800e04be482812f844604be2ec812f812e04be574812f800e04be482812f844604be1dd812e844718dc111c7e3044703dc424412f922604be482812f95de04be575812f810a04be2ec812f901204be300812f8dba04be07b812f896a04be536812f8c7a04be4fb812f949204be09782238272088e57a822395fe088e14c8223930e088e10582238b4a088e036822384460d4e30683538e5e0d4e58483538cda0d4e57683538ada12f2130caef04c32c1c130caed04c313fc130cafd04c3001c130cae904c309841a9c0f706a718dc1a9c08506a7) (ReplayFast.packedGroup 6 0x11e01a804795da011e0a480478936011e403804680b7244c21440478a32011e12580fa806b001c01acaf7006b016c01ac263006b09a401acaf3006b2c2401ac035008f0f3c023c49b008f09e4023c0a3008f2e845834035800e00d657b803595d200d602d803584c600d6579803584d200d65848035806a011e023808d960e02364e6808d84f2023619b808d8eee0236524808d95fe023618c808d95d602360e9808d95e60236584808d94ae0236567808d8502023610b808d86da02360f3808d848a0236347808d876e023628d808d8ce202361d9808d844202361d7808d94020232023c007008f2bdc023c05b008f098c023caf3008f011c047c08f017f09a405fcb09017f02fc061c5fb01872b9c061c777018700d4061c34301871e24061cafd01870abc061c417018710e4061c291018716cc061cacf1531023e023808f806a023a023c05b008f00d4023c04701871994061c2450b31011e4eb8047800e011e57b804795d2011e02d804784c6011e5798047947a011e57f80478ed6011e13480479612011e14080478766011e1d4804795d6011e02380c39512030e53c80c3884e030e1db80c38442030e1d780c39402030e501808d894218fa023c047011b0df4046c035011b2144046c43f082d011e1be8047800e011e57b804795d2011e02d804784c6011e13480479612011e1408047806a011e1488047923e011e544804794f2011e57e8047811a011e51e804795fe011e0618047842e011e10d804793f2011e2138047800a011e110804793a6011a061c1eb01870914061c59d01870e84061c397051d023e04780c38936030e57480c38cca030e28980c38e0e030e0f580c383da030e3be80c395ce030e2bf80c38186040657e8101855e04061508101811a0406147810189f61462054cd491521016e0038806806b050c01ac15d006b00d402dcb0700b7126c02dc08f00b70a8402dc05b01530df4148405b82b6016e2fd8ae6806b056c01acae7006b016c01ac03503d9016e0038802806b00d402dc37d00b7001c02dcaf700b7057402dc14300b7023c02dc2a100b7040402dc49b00b7047402dca7100b72bf402dc43900b713b402dc4b900b712bc02dcaf300b7052402dc15f00b7056c02dcae700b7101402dcaeb00b729e402dcacf00b7126c02dcae900b715c402dc91300b711dc02dc5ef00b719c402dc79b00b7178402dca4900b711c402dc93b15fd00d60038035806a016e575805b8632016e3bb805b8036016e02d80a984162c2202dcaf700b72b3c02dc0a300b72bcc02dc11d040d00d6003803595ee00d601a805b959e016e02d80a9849202a614080a984c602a657980a9814602a63bb80a9863202a656780a9814602a64e680a994ae02a642580a983a602a61e780a9829202a60af80a982b602a657380a9880a02a657480a98b9602a62b880a9938a02a63a780a9949202a605482ff8bde0bfe57f82ff84760bfe26282ff8bc20bfe11082ff8c1e12f2124c007100d016e00385a2806b2c2401ac5a3000f001c01ac49b006b2c1c01ac249006b00d402dc97515d100d60038035849200d60bf8035894a00d620b8035893600d6583803595ba00d61e78035806a016e3a6805b8c12016e4a1805b813a016e2f8805b80b60bfe05182ff95e60bfe0f082ff8a1a0bfe1a582ff93c20bfe1dd8ae880b72c2402dc2ff00b713cc02dc355104100d640d8035835e00d60d88035835200d620b8035901200d6576803586ae00d6249803581a600d61878035892a00d601a805b8d86016e0cd805b95fa016e196805b95e6016e086805b87ae016e1a8805b963e016e02d84ba8493001c124c4a5049305fc124c20104932bb4124c1490639080624d8201960e080600d8201863208062538201894a08061e78201813a0806124820182860806100837786ee0e7e247839f873e0ee626683b98cb20ee64d383b98a2a0ee604283b987660ee657483b995d60ee64898486873f126c1cfcb07073f0f3c1cfc48f073f0eec574437789360dde5838377813a0dde2528377879e0dde584837789e60dde17883778a920dde1cf837787ba0dde2f88377883e12ea124c81b0493105c124c1a90493254c124c8d904930ccc124cafd04930074124ca2f15d1001e00382498fc20926124825486db19041b6c21706db079c3d7435d89e61462124c00704931f84124c35d04932bb4124c14904910d76574835d8e9a0d76124835d82b60d762e5835d95ce0d76432835d86fa07b212ac51904ab13e412aca4904ab2bfc12ac70704ab092412ac15d04ab056c12ac2a104ab2b9c12ac8d904ab16ac12acafd04ab095457441038326040e081833c8493092410b4007800e2baa19acd1f066b348419acd17066b195459e42f996120be625782fe83331e0457841019612040625781018202066617f8af482db00fc0ea4101810e04060bf810195de040657581018fb60406578810189360406080816d95fe2922080cb0902032bc4080c49b02030be4080c4af020304040b6c4e902db18940b6c4e702db113c0b6c43b02db2bf40b6c37d02db2bb40b6c8b302db26540b6cae702db0d7419a41019612040657881018b320406278810193ae040617c8101820205b65cc816d82da066621d819988720666576819989fe2bf20b6caf102db126c0b6c4af02db13b40b6c37d02db)) (q (ReplayFast.packedGroup 6 0x11de23b8481960e12064a1851888ef2bc423bc49b0a310b8e1be82e389120b8e24882e387e60b8e1f382e388220b8e58382e384fa0b8e47c82e385460b8e1e782e390960b8e28e82e394ae0b8a239cadd0fe111ae2358473882211ce583847395a611ce56e8473961211ce244847387e611ce1f38473892211ce28a84738a520a8a235c46b08e71044583446b86fa11ae232846b88d611ce2568473839e178a235c17f08d7266c235c4f708d71c4c235c3e708d70a74244434d8dae0d361a684c888cb2734232c8f90911118618d8490839f10440e7c1cf0ba90d2656e89e6839f05fc0e7c4ff039f2bf40e7c1cf06930d24230cadd08c320a4230c27308c30164151441186fa10462cd877c82ff05fc208c41115e9116e2aa845b88e62bf2214c087027d104611f84118fc210460038af0880b2b4c202c74116110f7e279851882db2bd40b6cb0902db13cc0b643d787ae2bc21eecad707bb2c241eec4f30551097e57b825f95da097e413825f84be162a1ebc49b0e0d0f0657683c1867a0f062c583c18876277a1dccb070773178c1dcc91f15d10ede0438ca0847f2bac043423186be08c646882319a7a08c61c882319b5a08c66d482318eb208c63c182318f2608c62b082318f0a08c63b082318f8e08c66d182318e8e08c611f823087530df41d4c5f90781031e0638af883c32bcc0f0c26303c3078459042498d4a09220b3caed02cf198c0b3439f8882269a1cbc49d134d0dde33b89b486e7098c151416782ce1b321b3c37d09b90d5e20f835794ae13a217cc2f908290d563ca83558f160d563aa852686a32bf41a8c8c50027013c009c01315d90d2e2bc86aa865b26bc583431d879e0c76578831d8cea0c76203831d970e127a11bc3a5046d0c6643d86e285030a0436742ff87421182157c6cf055f127c140c7910bdd092632f824990722d8210dc4eb0437114c10dc1a90901081e2e187b683d72bbc0f5c8a703d718cc22941c7882a00fa08ec7e113b104065748101882204062f480ba81df143c2f740e382be038e33a80e395de038e515885681c31d4c42440c38722030e4438366817f177c5af40a9889a02a622580a995da02a64838afc814715c4363408f95ee023e1348806811b0e446a4407d806a0a6202dc77d00b724b42f74047810a011e04180478c16011e57380479416061a01ac95915e100262888009800e0026004803582be00d60a4803582b600d6576803595ce00d62b88035875200d607c853e80131444004c00700131464004c3b30013206c004c8090013092c004c0850013002401ac1c7053500260428009876600260778636800f001c004c2fd00132bcc004c5a300132c24004c0470013002401ac07d006b016c01ac3cf006b126c01ac035011b1cec574405b800e016e288805b80fa016e401805b80b60fb203ec00700fb201c03ec15d00fb129403ec51900fb092c3554047800e011e4038047960e011e2cc80478496011e023807d82ba1aaa023cb07008f275c023c49b008f001c023c803008f0fb402d4009800e00264018009819e00260048047806a011e24d804793ae011e1f6805a8013001c004c009008f201c023c803008f0304023c4a5008f1464023c511008f092c023c3ed016500d600380359c2a00d647d8035801200d617e803595e600d60708035994200d663c803595d200d6354803586f200d62a88035884200d628380359a7a00d601a804795da011e32a804795d6011e68a804784ca011e1b380479b5a011e2b080479b66011e3a480478732011e3b08047813a011e7b480478b46011e584804794ae011e023807d900a01f6538807d8b6e01f6489807d877601f6734807d86e601f634c807d811201f620a807d967a01f6322807d9b5201f63a1807d872a01f63c9807d8f9601f602d807d870a01f66d1807d8e0201f61c6807d815201f63c6807d956a01f603e808d8ab602ca03ec00700fb002403ec69900fb105403ecf0b00fb168c03ec80300fb3d2c03ecf7900fb0e9403ec3df00fb3a5403ecefb00fb023403ec2a100fb01f4047cb4b0c250236004808d81c602ca02dc00900b71a6402dc41500b7146402dc4f90165011e0048047800e011e0238802806b001c01ac803006b00d402dc00900b7129402dc44300b7144402dc3ed091100d60038035801200d64018035910200d657e803594e200d60a4803585fa00d657980358b4600d6584803594ae00d601a805b900a011e1e780478eee011e30a80478a32011e383804787da196201ac3e50ef900260038009808e00265838009801200d656780358b462c22004c05b0013001c004caf7001300d4004caed0013006c004c31900131294004c3cf0013011c004cb0700130524004c08d00132bf4004c7ef0013023c004caf300132ba4004c8070013168c004c28100132c24004c2790013295c004c9bf00130f44004c0090147244c051c7a9014719c4051c38901470ebc051c63f0147080c051c21304d5023e00382fc811b016c046c3cf011b011c046cb07011b272c046ca710bc5016e574805b808e016e583805b800e016e01a805b95da016e0a4805b900e016e17e805b8b46016e140805b95e6016e584805b94ae016e567805b906e016e57e805b8fde016e046805b8ed6016e3bb805b898e016e3f5805a811b0524046c217011b091428c4047800e) (q (ReplayFast.packedGroup 6 0x2ba4096c833025b181c096c12d0a890566043815982fe05660d081598276056625a815982720566584815981d605663a68159903a056602e8159889e056627b8159948205660c28159909605663458159887e05662198159859e05660f08159891a056657a815982b22ba20c2c23f030b021c0c2c13b030b290c0c2c17f030b13dc0c2c0f7030b0f3c0c2c139030b2c240c2c0eb030b1d340c2c05d030b295c0c2ca55030b2bcc0c2cabb030b10040c2c9f7030b19a40c2c0e9030b13340c2caf5030b06141b9413b81d604ee40e813b80ba04ee227813b8276073e21f81cf8882073e1dc8afc827708fc09dc17f027704ec0e7c669039f114c0e7cae7039f15040e7c01b039f2aec288413b827204ee584813b81d604ee3a6813b903a04ee0bf813b834204ee02e813b889e04ee0e7813b84de04ee583813b8bc604ee129813b8be204ee529813b854604ee57a813b82760b8e0db82e3886a0b8e5388afc8547113c151c3b905470b9c20a413b937204ee09d82a3847e0a8e04382a395ea0a8e3e482a38f9a0a8e30c82a38fc60a8e22c829d810a0a7657e829d96aa269a137c23f04df05fc137c05d04df09bc14ec8ad053b017c200426f824e14620e7c0eb039f20740e7c17f039f01740e7c44f039f006c0e7c1cf04df10cc137cb0704df04bc2f141cf810e073e11f81cf82fe073e00d81cf81d6073e40e81cf80ba073e22781cf882a073e57a81cf84de073e2ec81cf81c6073e57f81cf8256073e01a81cf852a073e49d81cf839e094a137c17f04df006c3004139847e04e609c826f803609be1e7826f81d609be40e826f82fe09be0d0826f80b209be1a288c68273021c09cc0eb02731d3409cc17f0273017409cc13904df2bf4137cb5504df1104137c9a704df0214137c3a30c6d04e609c826f84de0a761be829d94e2139a137c0eb04df0174137c17f04df113c137c1a104df2074137c26f053b112c14ec34315f909be583826f8bc609be25a826f948609be105826f84de0a76579829d80b21342137c23f04df2c4444c413981d604e640e813982fe04e602c813883c308fc0f0cabb0ff504e615181398a461462095c087025718dc095c5d90c0103ae04380eb82fe03ae075812b825604e65838139882204e614881398a2204e628c8139949204e61d9813995fe04e645e813995ce04e60438139876604e631b813988a604e64f58139824e0512075c08701d708fc075c12b01d705fc075c1a101d70174075c44f01d720a4075c34901d71074075c51101d72924075c40501d72bc4075caff01d72bd4075cae901d70564075c0eb02732aec1cf412b810e04ae09c812b95ce04ae09581e195e2078624d81e1960e078602e81e1889e07860bf81e195d207860f681e18b9607862b881e1920a078648981e187120ef209cc12b02732bc409cc49b027305fc09cc1a10273260409cc01d105104ae11f812b879e04ae00d812b8a8204ae573812b80ba04ae073812b82fe04ae0d0812b905204ae095813995e604e609c81e1960e07861a481e195a6078658481e184e2078630081e18332078627f81e18bb2078622981e195fa078619481e1933e078629a81e18a2a078628f861e8273021c09cc17f0273025c09cc27b0273176409cc60b027318dc09cc21d027304e40e7c05d039f112c0e7cab715f904ae0bf812b834204ae414812b803604ae02e812b839e04ae584812b95a604ae583812b886604ae1e7812b83ee04aa0e7c17f039f006c0e7c1cf03c32c1c0f0c08703c30f3c0f0c585027d073e11f81cf8036073e1e781cf80ba073e21981cf864a04aa0d0c815034309cc0d0c17f03430164151416782fe059e04b8a4882a3021c0a8c23f02a316c40a8c619063d04ae57a811d847e047624b811d8702068202ec23f00bb04ac02ec17f00bb054402ecb0700bb05cc02ec1cf00bb2bc402ec85100bb0f3c02ec49700bb025c02ec15f00bb059c02ec74d00bb078402ecb0900bb2b5c02ec11d00bb20a402ecaf300bb017440d41e182fe078625981e188522bca0b3c08702cf08fc0b3c15102cf2c1c0b3c17302cf2bc40b3c17f02cf04ac0b3c85102cf09ec0b3c09702cf0d1c0b3c7f102cf2bf40b3caff02cf17640b3c5b102cf18dc0b3c13902cf24ec55b415182a2059e0bf816789fe059e57e8167868e059e1a4816784e6059e02c82a282a32b740a8c34702a313fc57e412b825605462088151960e054656e8151868e054627f8afc8257021c095c2e302570df4095c3e702572bfc095c29d02571044095cb0702572734095c84b0257107c095c5e30257140c095c17f02571d34095c82902572bcc095cae9025707b4095cae7025713fc095c5b102571724095c77d02572bf4095c151025707fc095c1d7025704ac0b3c13102cf2d4c0b3c37502cf02140b3c46b02cf290c0b3c8e102cf29340b3c29902cf2bd40b3c5f302cf00140b3c1e102cf17dc0b3c57b02cf17640b3c45302cf17440b3c99b02cf12540b3c28d02cf0f640b3c16704df09bc239c6cd08e71fe4350446b810a11ae0f6846b95ce11ae3fe8af087cf0b8c1f3c41107cf2c1c1f3c9cd07cf140c52442e389120b8e20882e386fa0b8e13e82e3879e0b8e1f38510853b11ac14ecaf1053b0a74171c17305c72c1c171c47300390a76578829d86fa0a760bf829d85c60a7614e84778e26) (ReplayFast.packedGroup 6 0xfda097c23f025f0f3c097c7e102e103ae11f80eb879e03ae3f080eb949203ae27b80eb95fe03ae0ab832880bf2bbc02fc23f00bf021c02fc3cf00bf1f8402fc01500bf0b7c02fcaf500bf03ac02fcb0700bf03dc02fc63700bf021402fc80900bf072c02fc05f025f06c4097c8ad025f138c3c440eb847e03ae00a80eb85be03ae57a80eb8fc203ae1e780eb89fe03ae075812f8efa04be004812e81d708fc075cafd01d70054075c2df01d72bd4075c7e101d72abc075c57101d72b9c075c45301d70a34075c41511b10056043801581d6005600a81678272059e0bf816795d2059e482816782ce068619481a18446068600d851082cf01740b3caed02cf04e40b3c15702cf17640b3c16715fd03ae02e80eb802a03ae09c80eb81d606861be81a195da06860bf81a1960e068638281a18826068604b81a18712068625b818a81d70684075c05d01d72bb4075c01501d70df4075c0eb039f0f3c0e7ca8314b903ae02e80eb95da03ae0bf80eb8b1203ae07581cf82fe073e0d081cf95fa073e00a81cf8272073e24d81cf812e073e09581cf8bb2073e0e081cf822a11e20d0cafd034300540d0cb070343247c574415782ae08fa0c6caed031b05240c6c0851011062e043818b8bde062e0ee818b944e062e0e08636822b021c08a4139810e04e602e813995e204e600a813982fe0202096caf1025b085c096c519025b26e4096c1e7025b09143e640e9874203a6253851080e7021c039c04f00e72ba4039c91300e724141de401582fe005602e801595da0056074801581ee00562c480158766005600a8073832601ce027877c802b05fc00acaed002b162400ac809002b206c00ac01500e7113c039c44d00e71144039c43700e7110c039c5e300e7123c039cb0700e72bf4039c1a500e72c24039cadd00e7106c039c0a700e7191c039c27700e72b9c039c86b00e701cc37c40e9810e03a602e80e995da03a60bf80e981d204b657e812d883604b6573812d8ba204b6042863681d708fc075c17f080103a602e80e995da03a616b80e988a203a607480eb95ce03ae0a5819281d30174074caed01d30b5c074c45101d3064c074c08701d30174074caed01d30b5c074c45101d305fc074c14d01d322f4074c63701d32bfc074c08501d30cc4074c1cb01d31254074c11908bd0176043805d82fe017602e80e9889e03a607580e98e9a03a640e80e9825a03a657880e9827203a60c580e9831a03a658380e990e603a609d80e981d206860d081cf96aa073e4d381cf810a150a0d0c15b03432b9c0d0c143034314640d0c65903430d040d0c9950f6106360bf818d80ba0636227818d81d6063640e818d8e9a0636096818d95e2063609c818d8316063621f818d8896063609d818d82b606360a1818d95ce06362cc818d8cb206361a0818d932a06361998afe83170ecc0c5c0f70317275c2f14139825a04e65788139831a04e61d9813993ae04e611f8139810e04e60bf8139834204e6096813995e204e60c68139831604e657a8139838204e609c81cf86fa073e07581cf8e9a073e40e81cf80ba073e22781cf84a6073e38581cf839e09be137829d95fe0a76151829d922a0a7614e8926854701643ee426f847e09be043826f898a09be4e7836a83c30ecc0f0c4190a29073e57881cf81ce073e07481cf826e073e4f78216831706340c5c3b3031704e40c5c12d031703ac0c5c81d031701740c5c44f0317073c0c5c3b903172bf40c5c4410317021c0c5c05d031703ac0c5c12d03172bc40c5c81d031704e40c5c44f031705fc0c5c18d03170ecc0c5c1cf03170ee40c5cafd031710d40c541cf95e2073e24d81cf87ae073e4ea88ac831b021c0c6c23f031b04b40c6caf1031b03ac0c6c74d031b05fc0c6c05d031b04ec0c6c0e9031b18dc0c6c085031b273c0c6c9a7031b2bfc199413b810e063209cc087027304b409cc0eb0273207409cc74d027305fc09cc1a10273017409cc0f7027304e409dcaf5027704ec0c6c947101104ee043813b847e04ee1e7813b81ee04ee0e9813b8276063625a818d95e20636074818d82860636150818d8b7a0636385818d8e660636277851882770df409dc29102771a6409dc3bb15d104e60bf813981ee04e61e7813986fa04e607581398e9a04e602e8139827204ee148813b8d3204ee1dd8ae88273021c09cc7fb0273021431b412d810e04b6075812d903a04b60bf812d834204b602e812d827204b609d812d81ee04b625a812d825a0636399818d83a606360ac818d831a073e3fd81cf810a150a0c6c13b031b04b40c6c37d031b0f3c0c6c05d031b0a440c6c435031b29c457e4159810e05664fb8af4825b04ec096c3cf025b0564096cb07025b04b40c6c41f031b139c208412d847e04b60bf812d80ba04b6075812d834204b609d812d81ee04b60ac812d960e04b6219812d830a04b657a812d896a04b609c812d903a04b63a5812d8d1604b6254812d831a04b609681cf869a2bca0c2c087030b1fec0c2c0850c6d04b6075812d903a04b60bf812d825a061602c8372825b04e4096c1a1025b04ec096c4b5025b03ac096c81d025b12a4096c68b025b0634096c3cf025b2bd4096c511025b021c096c0eb025b0174096c159025b2c1c096c44b025b2bf4096c17f025b1d2c096c73d025b113c096c3a5025b2bfc096c85b025b)))) (q (q (ReplayFast.packedGroup 6 0x7040e8c41903a307440ebc63d03ad074611f81d1810a07463ed81d18552074657a81d195fe074605581d18b5607460e8820195ce080620a8201809a0806086819e821708fc085c38b0217042c100c0ab0403067c100c10d082d042e462810b82160806072820193220806184820186160ba20ebc23f03af189c0ebc589071104f60af813d829204f6578813d832a04f609e81d7829a075e21681d78252075e11481d78ce22ba20cac357032b1e5424f4139802a04e6403813984c604e657981398ce22ba2094c84d025314942304115802a201a039cafb1a91018e0348063836a073202fc23f00bf075c02fc05f00c72bc4031c17f00c70454031c13900c701cc031c50100c71d34031c19500c70eec031c82300c718b4031c12900c70804031caa500c70b7c031caf300c72c24031c9a900c70274031c54900c717d4031420182520806039820182fe080609c82018a0208063a6820195de080602f820195e208061008af4825308fc094c05f02532bc4094c17f025304e4094caef025301cc094c50102531d34094c1290447095457a4129847e04a60438129827204a6577812980be04a60bf8129822a04a603981298a0204a63a68129832a04a648f812995fa04a61dd8129922604a64828129954a04a616f81298e1604a6470812991c604a64db812995e604a6584812987f604a657f8129810a04a609482239122088e152848a83af08fc0ebc08703af017c0ebcaf103af05fc0ebc11503af04e40ebcaef03af01cc0ebc50103af1d340ebc19503af244c0ebc90503af0f3c0ebc25503af03dc0ebc9f715e9065602f819595e206565838195893606560bf8195827206564118195822a06561be8195832a075e57a81d7945a139a0cac139032b017c0cac073032b05fc0cac501032b1d340cac23f032b2bbc0cacb07032b2bc40cac49b04a906360bf8058822b04e408ac17f022b140408ac073022b017c08acaf1022b063408ac1ed022b1df408acae7022b1afc08aca07022b04542f1418d80be0636578818d82fe0652031caf300c7018c47e413980be04e609c8aee82ff05fc577411595de04560bf811581ee04ea039caef00cb05fc032caed00cb017c032caf100cb075c032cb0700cb0194039c91f00e72bf4039c11500e70634039411595da0456578811582920456228819280cb019408acaed022b017c08acaf1022b052408ac1d7022b178c08ac3e50ef90196043806582fe0196576806580be01965788065829201960eb8065960e019603281158efa04562e4811587ca0456404811588da212a032caf100cb05fc032c91300cb019408ac18d022901960438065847e0196576806595e201960a48065879e019610b8065923e019657e80658fde0196032822394da088e4898223920a088e0f3822382fe088e2f78223809e088e0c982238206088e40482238892088e44a8223810a088e26582238c6e088e305822391c6088e10e82239246088e57a8223882a088e341822393fe088e12d822391da1bba0ebc05f03af2bc40b941cf8666269a0d0caed034319d40d0c74d079905de0438177909205de30081778bb21f8a0b8c087100104761be811d89da0476273811d88ae285a075ca0b01d7013c075c4c115cd017e11f805f823a017e075805f8fc2017e577805f802a017e280805f80be05c604b81718d6e1df202fc23f00bf1f8402fcaef00bf005402fc0eb00bf140402fc11d00bf017c0b8c6b70ef904be11f812f82be04be404812f9576144202fc08700bf08fc02fc7e100bf03ac02fcaef00bf005402fcaaf00bf04bc02fc05f02e305c40bbc63702ef02140bbc9cf02ef2bfc4b441718766144202fc23f00bf1f8402fcaef00bf005402fc82300bf03ac02fc6dd00bf180402fc05f02e32c240b8c08702e303dc0b8c63d02e31ed40b8c74115e9047611f811d825e0476075811d8fc204760b8811d95de047600a811d90460476557811d847e0476043811d86fa04763f0811d823a05de2258177886605de21f817795fa05de481817782ee068627381a1945a068657a81a18ff6068620b81a1830a068604281a182be068607b81a18fc61e1a0bbc23f02ef021c0bbcaef02ef1f840bbc27b02ef025c0bbc5d90fc50476248811d90a204762ea811d945a0476082811d823a2bd20b8c23f02e304bc0b8c0eb02e31f840b8c91f02e32bf40b8c9a302e32abc0b8c05d15dd04be11f812f81d604be3f0812f960e04be0978171923e05c61dd817195fa05c65778171802a05c65578171891205c6220817182e205de02c838682e308fc0b8cabb134d04be11f812f810e04be3f0812f81d604be583812f84ce04be425812f84fa04be02f812f961204be521812f879e04be0f6812f89fe04be2e4812f95ce04be57e812f83fe04be3a0812f83ae04be57a812f810a04be4db812f91c205da075c23f01d71f84075caed01d72bbc075c0eb025f1624097c12f02e31f7c0b8c04f02e318c40b8c18b02e30214404412f847e04be3f0812f95da04be577812f81d604be2c4812f960e04be09781718efa05c61f285e2825f08fc097c7e1025f2bb4097caef025f03ac097c589025f0164097c387025f2aec40440eb95da03ae09780eb82ce03ae0758b0682cf0df40b3c3cf02cf11340b3ca8310a104be043812f847e04be3f0812f95da04be0978167879e) (ReplayFast.packedGroup 6 0x134060c0150183042c060c49b0183125c060caf101831f6c060caf501830304072410b809a042e00a810b900e042e08580ff810e03fe0ab80ff8a3203fe2af80ff95ea03fe27c80ff93be03fa085c3b30a21042604b8109896e061a060c087018308fc060c7db01832bd4060c0dd01832bfc060c0c1021313e4084c1b102130bfc084c157021302e4084c519021304cc084c15f021302ac084c63f0213127c084c3eb005503fe07280ff903603fe24b857881bb0e9406ec3f901bb156c07240b9847e02e63ed896c809b021c026c04d017310ec05cc0dd017302e407fc01501ff201c07fc27301ff2ba407fc0ff02130df4084c11d02132144084c41f021312bc084c4b902132a24084c91302132c24084c22902130ebc084c109021718fc085ca490217055c57f4109826e0426101812882070ecc28840ff809a03fe21d80ff820603fe0a580ff95ce03fe07f8109908213b2081c43b0207040c084c10d03a5040e21d810389da040e31881038f12040a026c43b009b0354026c0b9009b0054026c807009b09cc026c49b009b2bc4026c04d02132b9c084c10b02132bd4084c08f0213098c084c1c102132c24084caf3021304e4084c16f02130434084c10f0213042409ec491027b2ba409ec13d032b1df40cac5c9032b27040cac4d3032b18c40cac5e9032b17840cac3ff032b06540cdc087033708fc0cdcafd0337282c0cdcb0903371f0c0cdc37b03372b3c0cdc351033711c40cdc0ab084904f6043813d95e604f6574813d961204f61be813d875204f62d9813d8baa04f62f7813d884e04f6544813d8bca04f62f08470827308fc09cc0150273013409ccae70273126c09ccaf10273042c09ccaf50273070409cc8070273098c09ccaf30273023c09ccb09027310ec09cc0dd027302e409cc27302732ba409cc8e9027317bc09cc77d02730df409cc5b3027304e409ec13d033702140cdc06d03372bfc0cdc1cb0337092c154413d810e04f60af813d961204f600a813d900e04f6139813d8c7e04f62ab813d838604f209cc08702732b9c09cc3890273066c09cc63f027319d409cc6850273070c09cc671027310b4111410b847e042e24d810b95e2042e026810b95ce042e1e7810b8fb6042e2c4810b847e042e24d810b95e2042e3ed810b81aa042e05c810b821604e60b5813995e604e63a9827a8217126c085c43b02170c740cd404d89360136578804d8876013606a804d817201360a5804d8216013657a804d82720136579804d82d6013625c804d833e0136026821395d2084e57e821389ca074a0f5ca33047d04e611f81398fb604e63a9827a8217114c085c0150217201c085c26302172bcc085c08f02172c24085c14b021710ec085c9f10217042c09cc41f0273295c109410b810e042e00a810b900e042e0a5810b8382042e21d810b81ba042e05c810b84e6042e0858139842604e60868139833e04e60278139809a04e6318813995d204e62f7813995fa04e64888139827207ae4f5863e8217021c085caff0217126c085caf102170054085c8070217098c085caf302170354085c14b0217023c085cb0902170704085c3cf021710ec085c0dd021702e4085c2730217137c085c4d7021708bc085c45b0217067c085c157021704ac085c409021705bc085c86b02172b0c085c63f021707ac085c7a902172b3c085c9cd02171da4085c249021704e4085c2750217042c129c80b12bd084e22d82138baa1e220e0c25303832bfc0e0c0150383201c0e0c263038309cc0e0c43b0383084c0e0c255038307440e0c1c104cf092c133c81b04cf052c133cae904cf1df4133cae704cf013c133c8e904cf15cc133c10f04cf2bf4133c37b1189084e05c82138876084e00a8213811e084e58482138766084e403821384c6084e579821384e6084e06e82138426099e10182678a2a099e09482678496099e20f82678b66099e52b82679036099e3e1826786fa099e57482678296099e19d8afc84ab023c12ac2291611094e11f8253802a094e403825384c6094e1398253811e094e5848253928a094e49d822995e608a657482298ce208a621d822981aa08a605c8229959a08a62f78229809e08a61d482298d6608a60b783c08273005409cc08f027310b409cc139044708a40944201810e08062af82018c6e075e0038af482171064085c1d10217042c4dc41d38c62067a0e8c3b30a29042e11f810b879e042e08581d18fca07460c881d1831e07460cb81d18832074600a81d195d207463be81d183a2074e57381d393e2074e57f81d383a6075e0138afc83a7013c0e9c45703a7219c0e9c55503a70ac40e9c78903a70ce417441d1847e074650581d181560aa2085c087021708fc085c1910217065c085c41902170054085c80702170df4085c1c10217070c085cae9021718a4085c91302172bf4085c70502172c0c085c49b0217125c085caf102170744085c55f021718dc085c2a902172bfc085c0ab0217042c0e9cae703a7282c0e9cad503a71da40e9c68703a719d40e9c69d0fdd042e57a810b86fa042e0c8810b832e042e314810b95fa042e489810b9606042e24b810b88ae042e026810a83a3021c0e8c19103a3065c0e8c01503a32ba40e8c62903a32bf40e8c37d03a3244c0e8c70503a3126c0e8caf103a3125c0e8c45703a32c0c0e8c1d303a3)) (q (ReplayFast.packedGroup 6 0xbbc107caff041f0c9c107c2d3041f274c10743d980be2ba21ebc17307af0f341ebc14907af00741ebc7ef07af0bfc1ebc4a507af2c1c1ebc81b07af11741ebc99f07af2b741ebc05f15d10f36576801d82e60076583801d802a00761e6801d87ae0076569801d95be007600e83d996120f661d283d985de0f6619983d995ce0f6652283d988060f661be81ec87af017c57443cd95ba0f360bf8a0c85ff0f3417fcaed05ff052417fc17f05ff202417fc2ff0a210f3620e83cd80be2ba21dbc3b706ad0f061e783c195de0f0600a83c182fe0f063a683c195ba0f0641383c1960e0f0651683c18f12139a1dec96515e507267a581c98506072645181c98a6e07221dcc14f15fd0ede56e83b794fa0ede15d83b78bf60ede57e83b791022bb21d5c3b307570e941d5c2cf15fd01ce1c78072875313cc28d42f7856e0bda1d1c3cf06cd0e0653f830a8363125c0d8c44310a100ae57a802b836200ae27c802a86032bbc180c17f02550b060b982c18e9a0b0657782c182fe0b0656982c188220b0610d82c188a60b0633482c195ce0b0604282c18582192a10dc1b1043706a410dc8ad0437124410dc8510437175410dc1050a2d0566167815995ce05660ac821b8436124217bce8505ef1b6c17bc30105ef3c3c17bc54f05ef1f0417bc74505ef1edc17bc85f05ef0f1c17b43318f6a209a185c05f15d1088e02f8ae882b310cc0c240f182fe03c6078815983a605660948ab681b315dc111406395de018e0da8063889a018e576806380c6036606c815986622bfa031c06315dd01ae521806b80d60566567815995ba0566534815996120566403815984e205662a9815995d2056657981598bd20c2a035ca4300d70564035ca6f00d70e8c035c80700d72bd4035cae900d71724035c38100d7130c035c70f00d71d4c035c06b09550e8e00a8aee82b30f3c0acc159074727341d1caed07471b4c1d1c0f7074729241d1caff074701b40844159948605664258159873e056607b8158873f07fc2e4438195ea0e0629783818986094a1bfcaef06ff1ddc1bfc3cf06ff0d341bfc0f706ff056c1bfc10906ff2b9c1bfc14f06ff2bfc52442c181ee0422118c6b30c9d021e1db823080e3021c038423f858208fa077c0ef047d0dae1c0823e86af150411f42dd876e0b7219ac3b70669040604381008103021c0404351876e11d20ecc1d9047d037e06f823e80f30edc03c417b847e05ee1db817a869b100411f4349924608fa05bc0b7047d01b6036823e81e3021c07840f9810e03e2024c049047d08d60438234864f021c193415582aa08fa132c23f04cb0edc132406b810e01aa05dc087017508ce1db8232868b0edc2fe4341876e2cf2183c3b7060d0cee1db85508663233c11f4325864a08fa185c899047d009e013823e852b021c14a402b805608fa17fcabb047d0ba6043863685cf021c31b40ab815608fa171cad5047d0b7e04389b685af021c47042cf810e22f2162c957047d0ac60438a26854b29dc11f42a3810e27da14ec0870abd04fe043813e84fb186c11f4277810e239213ac087121909be04388e084cf021c3f142558e4a08fa129c70b047d0926315823e845f021c2d84229810e1682111c597047d084e4a2823e83a7021c31e41c3898a08fa0e0c0870c71067e49d823e833724fc11f4195927208fa0b7c941047d053e2d5823e827b0d1411f413b8fb608fa091c087024504e630e823e8253186411f411d8c2208fa087cb77047d0436043860a8217021c31d4109810e18da081c0870c7d03fe3cf83aa81bb2ba406ec6710bdd01860308af0818302144c840b995d202e62bf82c480ef0dfc3be404d858a2ba2023c23f008f021c023c015008f201c023c04d008f011c03bc44d00ef124403bc0770173030405ccaff0173037405cc0ff01730ecc05cc945017324ec05cc5110173014c05cc4970173237c05cc0b902072bf4081c5b1020709ec081c05b02070474081c04f14cd03fe04380ff82ae03fe31b80ff81fe040e24b80b881bb021c06ec23f01bb2bfc06ec15701bb005406ec15f01bb277c06ec0ab01bb10bc06ec11101bb04cc06ec05301bb146406ec63f01bb157c06ec09b01bb00ac06ec3eb093d030622687f080ef2bc403bc49b00ef042c03bc10301b9011e04380478182011e02380778b6201de0868077879e01de087807780ee04260a78109893604260848af080ef08fc03bc04700ef043c03bcb7300ef2ba403bcafd00ef01dc094c15f0253052c2ca4077810e01de0238077821e01de00a8077818201de2d8807795fa01de08e8077900e01de03b8129809e1f7a03bc23f00ef021c03bc93b00ef2dcc03bcae900ef09cc03bc2c500ef2bcc03bc27100ef098c03bcaf500ef0a5403bc13300ef106403b411d95d204762bf8186821f021c087c0c1021f011c087c1570c6d0436043810d81820436023810d821a043e0ab8636821b0ecc28840dd95e203760a4813a808f2bfc023ca49008f2bfc023c0dd008f0f3c023c0c1008f053c0234077821a01de03b810f910a180a086c077021b076c2924047810e011e5748047808e202206ec49b01bb0f3c06ec12b018308fc060c04d0183030406ecaff01bb042c06ecaf101bb1f6c06ecaf501b9042e043810b8936042e0a4810b800e042e288810b95ea042e1d9810b9252157a060c23f0183) (q (ReplayFast.packedGroup 6 0x2bca021c04500870504021caf100870034021caef008705fc021c033008700a4021c02500870084021cadf008725ec021cad900872c1c021cb0900870314021caed00870a24021c44d008722c4021c0db00872bfc021c2b300870fbc021c3f500870b3c021c9df00870bc4021c21500872b9c021caf500872bcc021c04301971d4c065c33d019705a4065c17d0197087c065c49710d9031600780c58ede2bf2022c05f15d100360068045960e011656e804580be2ba201fc0cb15f10036006803f95e600fe577803f844600fe00a803f95ba00fe5c2803f82aa00fe584803f82fe00fe413803f8c5a00fe389803f8fce00fe01f804595da01163c48045808a031625780c5881e031607985d4808b2bd4022cb09008b0114062c497018b1054062c16d05e1011657a804587be2c2201fcaef007f05fc01fc015007f209c01fc7e7007f2bd401fcb09007f00fc022c3df008b2c24022c4af008b2bbc022c7e7008b2bd4022c713008b18b4022c173008b2bc4022c17f008b125c022c415008b203413d403f95de00fe0bf803f802a00fe413803f8fce00fe57a803f8e2600fe316803f961200fe54b803f881e00fe022803f807e03160d480c58232031622380c58baa031627480c586fa03163c480c5892e0316318825e808b1f9c022caf5008b1944022c499049d0036577800d8446003600a800d970a003656e800d82aa0036584800d801e003657e800d82fe0036259800d904e00361b1800d838a00360ba800d818a003600680458b16011622180458876011602281c7819611e2022cb09008b12cc022c58f008b0904022c54d008b1c4c022c045038f2bd40e3ca97038f12640e3c1f30ca100360ba800d801a071e2c781c78f4211e20e2c223038b2e140e2c155038b2b740e2caed018b2c24062c4b3018b2bbc062c015018b05cc062caf1018b05fc062c789018b209c062c363018b139c062c153018b0f3c062c499018b03140e2c849038b1e3c2f3415595ae088a04fc17f013f1ed404fc05910910116316804595de011638980458fce011646a8045952e011657a8045874201160e3865080232364008c2931341003e008800f95fe003e022800f8066003e014800f805e003e010800f82aa003e574800f80be003e0a0800f95ba003e46f800f95da003e1db800f801e027e574809f80be027e0aa809f95de027e56e809f819e027e46f809f95da027e569809f9612027e0a0809f830a027e00a809f9c26027e68a809f878e027e7bc809f9e16027e6cc809f82fe027e117809f98f2027e0e2809f9ed2027e141809f813e083e57a820f9bb6083e13e820f82a2083e094820f841e08de29c82378f5608de16e8d48841f025c107c27b041f1adc198409f8672027e584809f82fe027e3a0809f8b0a027a0e2cae9038b017c0e2cadd13450556583815582aa07161bd81c5889617520aacb0702ab2ba40aac44b02ab0dec0aacb0702ab05fc0aac14102ab21440aac3cf02ab21240aac3eb02ab26840aac17f02ab08bc0aac05f02ab2bbc0aacb8502ab2b5c0aacb0902ab00540aac49902ab12cc0aac4b102ab16fc0aac82702ab2bcc0aac62d02ab1c4c0aa418d879e1d020c2caef030b0ce40c2cb31030b34bc0c2cb6312a5060e1e38183914a2c22022caef008b00745784011808a00462c8801195da00465778011874a00420a0c01d15dd0116022814195de050656e814195ae05065838141961205060b98141874a05061ee814195e2050657a814183e201660bf805995de016600a8059970a016641380598fce016656b8059961201661e78059878201660208aec808b017c574402d82fe0612008c02d00230074008caf100230044022c339008b0164022cb07008b0edc022c0cf008b2b74022cad3008b2b9c022cb09008b0a9c022c0450283020c0a0c3fd02830c340a0c1f1028318140a0c3cf028306cc0a2405995d201662258059846e016612e805992fe1df2016c05f15d1004600e801195e2004602c8011831a0046573801191e6004619c8011810600461538011862e00465ac801182820046019801180520046012801180420046008802d960e00b6067802d95a600b6201802d961200b6057802d802a00b6091802d83e200b6092802d879e00b6182802d83660c0a008cae70023020c008c04500230a9c008c3390023112c008c2f500230b24008c011005b00b40c1c15f030705140c1c36b0307044c0c1c1c5151901665788059828201660bf80598c9601661e7805980b2060e1db8183960e060e225885080b305fc02c4141867205060198141805205060128141804205060bf814186fa05061bd81418bf6050602c8141960e0506573814195a605064798141854e050604181419612050618b8141802a05060f8814196b205060918141879e05060928141836605060a08183860a0c0a00ec01d030705cc0c1cb0703072b740c1c05f15d100761eb801d95fa007600e8183879a060e0a4818385fe060e2528183879e060e0b98183960e060e4048183810a060e2b78183889e060e069818395ea060e1078183869e060e15d8183864e060e0c18ae6841f0f34107c01d041f0bfc107c4a5041f0524107c173041f15bc107c0d3041f2bd4107c809041f0214107c3d7041f2bf4107c01b041f2c1c107caf3041f0f64107c2bb041f14ec107cae7041f) (ReplayFast.packedGroup 6 0xd420bccd1f02f334840bccd1502f305e41a041b389362c1a0c7c43512e505563a9815582aa0b120c2c44f08c905f600a8aee82ef007457741759b3605d61bf8d9882e71ee40b9cf0f02e73d2c0b9c2b702e70bdc0b9ce8502e711ec103412595de04960928173803614420b6c3e5091d05a6489825282c7347c69f4125803a04960b08125824a200a0b0c13b03ad028e57680a38cea028a0acc21d021904964788125875602be3fe8ae6810f00c4577405d84120176106805d8486017643d805d90fe0176727805d9c9a017614c805d90c20ab2018c087006304ec018c37d006300c402ecaff00bb292402ec3a500bb0f3c02ec01b00bb1c8402ecae700bb0d0c092403182c200c60b48031810e00c609d8031806201761be805d8f1201760ac805d80ba02be58380af82da02be0c780af85a202be52180af815e058e10981638fca058e2f18163891e058e402816395fa058e41f816381e6058e0678163883e058e573816382c605ce055817382e605d6139817584e205d609e817595e605d600d81758ea605d61168175805205d64a581758dca278a0b9cae902e72d4c0b9c37d02e70a6c0b9c15302e70fa40b9c8ef02e70a540b9c35b02e70214302416382da058e3c48163960e058e521816386fa058e10981638fca058e41f816395ce058e04381638276058e52481638106058e0b1809682c305a40b0c03102c30df40b0c78902c305640b0c05d02c305840b9c26902e713cc0b9c29b02e70f8c0b9c3e902e7102c0b9c3a902e7107c1da416d810e05b609d816d86fa05b63c4816d82b205b60b9816d900a05b60b6822e82e700c40b9c78902e701740b9cb0702e713dc0b9c3e9100505b61cf825282d300c40b4c37d02d31e240b4c15902d301740b4cb0702d32c240b4c48f02d313dc0b4c3e91005058601881618f1205861be816182b205862478161879e05865838161810e058602e81618a32058627b816184a205861f4829a810f00c4043c789010f0564043cb07010f021c0b0c4f702c30fa40b0c03102c3017414b408795ea021e583808786fa021e2478087900a021e5848087883e021e07a808789e6021e205808787b60bc202ec05d15dd00c60188ae880432bdc010c17f004100c63c48031960e00c6018808789fe2bf2018c78900632bdc018caef00632c1c018c05f00632b74018cad300632c24018c3c700630074018c3b700632b9c018c0cf00633c2c018cf6900633de4018c283006305fc018c37700633664018ce1300630b84018c33900630dbc018c3750063237c018c99f00630614018c1df00632684018ce6900630a94018cd150063119c018c22f00631104018c2d50063159c018c031010f122c043ce4d010f0cec043cd07010f0064043cd1f010f0afc043cd39010f0d04043c47d010f0d94043c161010f0634043cddb010f021c6a441619b32058642481619a9205863d3808682b31e240accb0702b3113c232415586fe1e1a092c5c115f9048e3cb81238f96048e5328e5e82332bb408cc5870d85044e5638ae881f3077c57e400f9612003e134800e81e720c442240e189e603861c98532817b09ec05ec7b5045d02be10980bc808b0ecc0e94043894a1442018c655077900be489877c80531d4c014c37f0f0d00965788025864a00965218025934a009607b82a280431fa4010c73d104d003e279840a801b2bbc006c00d001f0114007c015001f00c4007c043001f0504007caf1001f003c010cafd004305fc010c033004300a4010c02500430084017cae9005f15fc017c4ff005f1df4017c37d005f062c017c903005f2444017c085005f036c017c0f1005f09bc017c2df005f2bfc017c7d9005f0ccc017c123005f100c017c311005f0494017c0af005f0c14017c02f01c30384079cae301e707c4079cae501e70f3c079c48501e706cc079cb391291038629b848c805f0034017c045005f0504017c031005f2ba4017c00f005f2bf4017c4ff005f15fc017c17f005f1df4017c18b005f0214017c903005f036c017c911005f0b7c017c0e1005f2bbc017c015005f0084017c029005f010c017c26f005f2bfc017c37d005f1f64017c123005f0494017c305005f120c017c333005f0c44017c403005f02bc017c0f1005f11e4017c033005f0094017c02f01e72c24079cb8f01e71234079c69901e7044c079c47f01e70c0c079caa901e70844079c70f156d038628a80e184ae19a206dc17f01b71df406dc18b01b7021406dc37d01b72c1c06dcaef01b72bd406dc17701b7176406dc80901b725a406dc3cf01b703dc06dcaff01b7146406dc15901b7058407c40c595ea03161ef80c585e203161e780c587660c02018caef00630114018c141006305fc018c0c500632c1c018cad300632c24018c03101b7063406dc4f5007f0ecc095403195d200c6007803195fa00c60228031828200c6578803188f200c601f803195da00c65698031961200c60bf803195ea00c6065803181c200c60cc803195e600c61f5803182ea00c2065c14101972bc4065c17f01970f3c065ca43019707e4065c9a501970b7c28840c5801a031657680c5801e031657e80c58512031657f80c595de031657680c582ae031622680c582fe031657480c585ce031619480c588f2031610980c581ee031609980c5833e03161fc80c58ce203162c480c5874e))))) (q (q (q (ReplayFast.packedGroup 6 0xce5748033960e00ce067803382ee00ce57b8033832a00ce09c803395fe00ce0c88033837e00ce33f8033923200ce5768033829200ce403803384e200ce5848033885600ce4c58033855200ce460803395fa00ce2658b24800b2bc4002c00500672c24019c14108a90016574800595e200160bb8005900600160e380058422001609c800595fe00165788005855200160bb800588aa0016046800595e200165768005829200160bb800585fa001657b8005823e001620c8005800a00ce2538033894a00ce09c803395fe00ce1d28033930200ce1918033899600ce037803386b200ce0b58033964a00ce2848033867a00ce15e803380ae00ce182803380aa00ce15c803380660486181812186660c52046c1c1011b3da4046caf1011b3de4046cb07011b0f3c046c177011b0644046c139011b366c046c4a5011b2bdc046ce15011b0014046c4a7011b26f4046caff011b0aa4046c1c7011b0844046ce81011b31e4046c259011b159c046c33b011b0224046c307011b05e4046c2fb011b34fc046c3a5011b045c046c11f011b0754046c08d0243369c090c45502431edc090c74502430454090c26d02430bf4090cddb024306e4090c20302431064090cf0b024311a4090c367024313fc090cafd024339a4090c32f0243077c090c40302432b9c090c571024317bc090ca4d024304840f1cd4903c707cc0f1c14903c7237c0f1c4cb03c72b3c0f1c60903c709e40f1c65d03c705ac0f1ca0503c708e40f1c1e503c7078c0fac28f03eb0a840fac89503eb029421841f3827207ce74b81f384b207ce2b381f3867607ce18381f385f607ce0bc81f39a7e07ce1b481f39b5607ce3ac81f38f0607ce3c981f39cbe07ce73b81f39d1a07ce3cf81f395fe07ce58381f388d207ce16581f3873207ce3b081f3824607ce3e781f3837e07ce0c881f3830607ce68a81f3868a07ce57d81f39b4607ce3a381f38ef207ce3c681f39cb607ce73981f39d1207ce3ce81f38f7207ce78781f38a9e07ce17281f39e1a07ce1ce81f38db607ce74281f39cde07ce72b81f3956a07ce3b881f38e0207ce11981f39b6a07ce69781f3966207ce13c895282431064090caff0243393c090ce4d02430b1c090c2cd02430b0c090c3d3024301bc090c3d502430c44090c3130241075617e8af4838f2bc40e3c177038f071c0eac2fd15e9071e57881c78382071e58381c78402071e04281c7887a071e0e081c7960e071e57481c795e2071e09c81c795fe071e0bb81c78646071e57681c7874a071e0c881c7837e071e56781c788d2071e19981c78b6a071e28181c788de071e22a81c78806071e2e581c7944208f20e0caf1038304e40e0caff147900b621a802c831f05f40c7c263100d05c657e817195de05c60dd8171837e05c60e18171867205c651d8171946205c60b8818f95ce063e229818f8346063e0d7818f8382063e112818f8206063e042818f831e136a0e0cafd038320b40e0c65f038303cc0e0c0850383228426d4171837605c60df8171838605c60a781718cce05c6112810281c32bd4070caef01c33d2c070c01101c30d1c070c99f01c31aac070c44101c3114c070c0e102e3037c0b8cb0902e31edc0b8c96b157d058609d8161832205860dd82a2827306ec09cc1bf0273070c09ccaef0273071c09cc1610273081c09ccb09027305c409ccb070273070409cc20f02732bd409cc4f30273075409cc17f02732bdc09cc35d02730f3c09cc49702730be409cc80d0273096c09cc77f027304e40f9c6970205075658481d5960e07560e081d5841e075657a81d589e607560c881d58376075611781d5869207562e981d583ea07560f981d583aa085613d83a8841f06ec107c1bf041f070c10641c184e2070613f81c195ee070657a81c182fe0706094822e82e3081c0b8cb0902e3071c0b8c1bb02e306fc0b8c1c302e305c40e0cae703830b3c0e0c17f03830704107caf5041f09fc4034171840e05c65848171838e05c60dd8171837e05c60e1817182e2083e576820f841a083e57a820f84fe083e403820f82fe083e0ab82e682e313fc0b8c171041f081c107cb09041f2bdc107c271100d05c657e8171837605c60df8171838605c6107817195ba05c646c8170841f017c574417182fe05c65778171832205c60dd8171821205c60b8820f810a083e26d8af4840f071c103c1bb040f06fc103c1c3040f0834103caf5040f081c107caf7041f098c14f420d832208360dd820d82760a8a0e0c1bb038306fc0e0c1c3038304a40e0c13b0381081e103820d95ae083602f8ae8840f2bbc103c1c7040f075c103c161040f06ec103c1bf040f070c103c2cf040f2b9c103c207041b2bd4106c20d041f2bb4107c15702110836577820d83ae0836043820d841a083e577820f8212083e095820f810a083e1e7820f89b6083e148820f8d32083e1f684f6841b200c106c373041b022c106c20d041f017c574420d95a608361608b06840f06ec103c1bf040f070c103caef040f075c103c191054507060a781c083af05fc0ebc13b03af2bdc0ebcaf503af098c08a416195de05860c88161837605860df816182ee05860b081d785fa075e05781d7846a2bd20e3caf1038f05dc0e3c1bb038f06fc0e3c1c3038f0bf40e3caf5038f04a40e3c103015f0214057c14f015d071657681c59a2a) (ReplayFast.packedGroup 6 0x9e576802782fa009e013804982fe01260658822807706f4024402795de009e5838027803a009e1e7802795da009e3f3802783f2009e0328ae8803b2bb400ec01d004f1134013cae9004f0504013c17f004f1804013caef004f0194013c589004f009c01dcaf3007707dc01dc13f00772bd401dc5d90077206c01dc181007704ac01dcb090077043401dc32900772b5c01dc18700770fe401dc04f007721ac19e4027801a009e574802795de009e032802782fe009e57680278326009e02780278c62009e1be80278316009e2ea8027958a009e0d88027810a009e58480278076009e0e6802795ae10ba00ecae9003b050400ec17f003b2bc400ec849003b2bbc00ec065003b2bb400ec589003b2c1c00ecad3003b2b7400ec17d003b0074013cb09004f2204013caf3004f2bf4013c005004f11e4013c91f004f04d4013c631004f064c013c44f004f2014013c1ff004f009c053caff014f0e940f84097872a1e4a00ecaef003b007404bc17f012f0f0c04bc13f161101f636f807d91a201f66d5807d8e9201f63ac807d9b6a01f66d3807d8caa01f61c8807d9a0e058a03acaf100eb2bbc03ac14300eb085c03ac07510a501ee030807b95ea01ee4dc807b825a01ae08787c480d32ba4034c91903d9018e52186008097015457a40398f6a01aa01bc1d3006f0ecc288400d95de00360068037806e00e6576803990b200e60bf8039861600e61c080398b1200e654480398c621f7a01bc00d006f216401bc30b006f2b7401bc4ff067d00360068ae880432bdc010c021006f2bf401bc0b7006f05fc01bc849006f180401bc22f006f09bc01bc7b5006f092401bc827006f1adc419400d80fa003657b800d86160036569800d96120036090800d8702003656e800d818a00360fb800d95e60036259800d9346003657e800d82fe0036300800d82be0036544800d801a00de3ff803789fe00de3be803781d62bb2006c07d001b2bdc006c30b001b2b4c006cb09001b0484006caf1001b0e04006cadd001b0314006c1f7001b2bcc006c4b3001b2bbc006c0a7001b268c006cafd001b05fc006c601001b057c006ca89001b2a1c006c00d006f012c01bc285006f00dc01cc1cd0073018c01ccb0b007300e4034c4ff0fbd018e0d58063836a018e4c180638846018e1f98b18806f2bf401bcaef006f00dc031c07b00c72c2c031caff00c7018c034c069012f22dc4bc407d95de01f6090807d95e201f6023807d822a01f6576807d89fe01f6139807d8f1201f657e807d934601f619c807d889601f624a807d827201f61e7807d827a01f6584807d959e01f6502807d80fa025e0ac8097880e025e0958097812e05ae0cc816b95ce05ae1d9816b8bb205ae133816b8b8205ae109816b856217220accb0902b32b3c0acc27302b304ec0acc1d702b32bd40accaf302b303d40acc6ad02b30884212413989da04e620f81398a6204e65848139959e04e6502813993721a2a090caef024305dc090c49b02432bdc090c29f0243011c090c27302432bb4090c4ff02431e24090cafd0243268c090c3390243112c090c495024313b4090c41f024314c4090cb0902432b3c090ca0502431a2c090c711024304dc090c7f302430804090c0af15fd039e0028af28133384c04cc17d1c2901565788055827601564828054811b05b43be407d920a01f61df807d94aa01f6023807d8d1a2a62037c19b05610156489807c806705f4019c271100d001609c800595fe0016002803395de00ce037803380660156185805595ee0156023805595da01560718055800a0156046805595ea015609d805580660156106805580aa026607b8600811b01bc046c30b011b063c57b405781322bba019c06f006700cc02bcaf700af017c574403395de00ce5838033827200ce57f8033800a00ce1d2803389ee00ce019805795da015e0c7805795ea015e09d805780ae02364e3880880672bbc019c13900672bfc019cb0700670014019c3a5006713dc019c08d00672c24019c0e700672b9c019c1df00672bf4019c03315d1039e58380e78272039e57f80e7800a039e1d280e789ee039e09280e78e42039e09d80e7831e2bd2046cb07011b0014046caef011b04e4046caff011b0e94046c4f7011b0494046c06f011b2ba4046ca2f011b2bf4046c5c1011b2b9c046c721011b0bc4046c13b15e9015e042805680df04e4037caff00df01bc046c08d01cf2bbc073c3dd01cf2bd4073c3a501cf2b5c073cb0901cf0014073c05903e10236037808d95de0236002808d95ee02360eb808d822a023604680e784e2039e1d980e79612039e28880e780ae039e1cd80e7959e039e2ec80e796ca2c1a046c005011b063c046c16115e90066598801980320b72037c13900df2bfc037c33300df2bbc037c00500df2924037c48900df039c037c1cf00df0214037c1d700af05640844005800a2bba02ac19100ab06ec02ac2df13ad00ce5838033923e19f2002c139000b2bfc002ca49000b0704002cb07000b2bc4002c139000b2bfc002c191000b06fc002c00500670654019c0cf006705dc019c4a500672bdc019c03300ab115402ac11500ab063c02acb0900ab09cc02acaf500ab10ac02aca9f00ab197402ac33300ab123402ac31b00ab050c02ac80900ab0214100403395e200ce1e78033838200ce0028033894a)) (q (ReplayFast.packedGroup 6 0xecc288404b808e012e5c2804b803a012e0a0804b876e012e583804b82fe012e167804b8212012e57f804b810a25a2023c05f15d1010e22086b0805704ec015c253045d009657a802595de009606a80258ab60096565802596d200961d98025893e009604d8025810a00961f580258056040a005c01d0017010c005caf10017002c012c025008f057c023c83d008f2bcc023c047009704ec025c08f15e9011e1a68047879e04fa012c00b004b0074012c043004b20f4012caf3004b0b14012c08f15e9002e576800b803a002e023800b8086002e578800b960e002e574800b95ee002e584800b8096002e012800b8c02002e3bf800b8276002e577800b95ea002e0c7800b95e6002e005804f897e013e3ab804f8296013e573804f809e019e033806d959e01b646f888280cf2ba4033cb0900cf2c1c033ca5700cf118c033c4c700cf17c4033c5b900cf0df4033c91300cf0eec033c23b00cf113c033c48900cf26cc033c7eb00cf16bc033ca3500cf28a4033c2ad00cf01fc033ca9b00cf0a1c201404f95de013e0a5804f95ce013e574804f960e013e09d804f95ea013e0c7804f95e6013e52b804f829a013e042804f80da013e060804f955a013e57f804f886e013e0e7804f8552013e07e804f959e013e3f5804f906e013e1e8804f86aa013e083804f86fa013e58288c4804b012c012c047004b2bb4012c01d004b010c012cb07004b0094027caf1009f0f3c027caf7009f013c033caf500cf04ec033ca4900cf2bfc033c06d00cf03dc084404f95e2013e521804f879e013e574804f831e013e579804f95de013e0a6804f8296013e25a804f9596013e072804f95ce013e21b804f809e019e56680678ce2019e1be8067923e019e1dd8067960a019e49a8494809f052c027cb09009f2924027caff009f01b4027c277009f1654027cafd009f0ce4027c8df009f185c027cacf009f281433040259612009600e8025804a013e1e7804f900e0d2a012c047004b2c1c012c043004b2bc4012ca43004b0f3c012c01d004b2ba4012caf7004b2bd4012c13b004b0094027c1b9009f26e4027caf3009f00ec027c005009f0a64027c905009f1df4027c6ed0339012e584804b8086012e578804b808e012e00e804b95ee012e576804b82be012e027804b95e6012e02580678eda019e3b98067803a019e57b806795da019e0c7806795ea019e02380678086019e0258067879e019e4dc80678372019e297806781de019e0ce86ec809f057c027c043009f2bc4027c00b009f1dcc027c067009f03dc084400b9612002e023800b960e002e52b800b8086002e574800b803a002e57b800b95da002e192800b88c6002e57a800b95de002e0c0800b90ae002e355800b835e002e0d1800b810a002e027800b898e002e2f8800b8b72002e005808186fa0206489808187760206227808195fa020608b8081823e02062448081892a020651a808194360206514808180fe020620180818716020604880818cc2020634080818556034203fc3b300ff0e9403fc10300ff197c03fcaff00ff13f403fc22500ff03cc03fc88f063d013e023804f95da013e584804f960e013e574804f959e013e46f804f95fa013e48f808c80972c1c025cae900970014025c08d0097063c025404395da010e021804f82922bba021caed00870074021caef0087010c027caf5009f0bf4027caf3009f02dc027cae9009f011c027cb07009f001c027c9a5009f02b4027c1c3009f2bfc027c2ef009f034c027c08113e9010e00e804395de010e5768043808e010e58380438086013e027807f907a01fe584807f8b6e01fe42b807f810a01fe100807f81ee0232027c9a515e5010e0538043803a010e57b804395da010e0278043900e010e021807f80fe02b657780ad848e080203fcae900ff09cc03fcaef00ff0ecc03fc1c300ff2bfc03fc33300ff0bbc03fc0fb00ff2b9c03fc24d00ff01fc056c515015b0784056c4cb015b02b4062c403018b0df4062c77d018b2704062c8e70705010e053804395de010e576804395d2010e0238043960e010e00280438532010e489804390ae010e04280438402010e1d980438426010e0e880438086031657f80c5899603164f880c5964a031657380c593822bf2053c01d014f0474053c0b7014f2bcc053c2fd014d02de57480b7837e02de0cb80b7808e02de58380b795da02de56680b78ce202de53880b78bde02de1d68afc814f2bbc053c0a7016f106405bc2a9016f2bfc05bc0af016f04cc10040a7803a029e57b80a795de029e57680a795d2029e40380a784e6029e02380a7960e029e35a80a79012029e04280a78402029e1d980a78086029e28a80a78996029e59280a78232029e0ce80a795fa029e0d680a7923e2622027caed009f011c027cb07009f013c053cae9014f2464053c9c1014f1df4053cafd014f114408d406582de01961d88afe809f2b9c027caed009f2bbc027c981009f0c8c027caff009f0214027c16f0401002e005804f8b72012646f8afc808f2bb4023c01d008f2bdc023c04715dd009e132817a803b009c00ecaed003b003400ec01d00930f3c024caef0093059c024c0d7009318c4024cafd009327a43ef4027960e009e5778027804e012657a80498092013e584804f95a6013e0328ae880930074024c3cf0e81009e5838027803a) (q (ReplayFast.packedGroup 6 0x3662010c00b004300cc010c3cf004100ce0198035960e00d606780358bc60272019cb0700672464574402d82be00b633a896080431dbc010cafd00432ba4010c021005b2c24016c033005b2c1c016c069005b2464016cae7005b1724016c02d006b04ec01acaf5006b2bbc01ac035007b0a3401ec453007b0ce429e4035961200d6583803595a200d648c803595ce00d6196803593e600d64e6803595e600d65218035938a00d64258035800a00d614c8035883e00d605f8035826200d601a803d80ca040a01ac019006b04ec01acaf5006b2bcc01ac263006b2bbc01ac085006b215c01ac339006b266c01acacb006b051401ac453006b278401e402d95d200b6583802d923200b6568802d8b9200b601a802d865a00b64e6802d95e600b64e2802d800a00b6016803f810a00fe4f9803f948600fe1bf803f853200fe09a857a806b2c1c01acad1006b2ba401acb07006b005401ac919006b0ce401ac489006b200c01ac261006b0fc427b4033801a00ce054803390a21e22016c06f05d10086010802d827600b61058af480432ba4010cafd00430084016cb07005b270c016c20b005b00b4019cae900672c1c019c91900671724019ca4300672bd4019c101006700cc579402d841600b657a802d806a00b635d802c806b005401ac155006b1154579403380660062016c09315dd008600680218c4a008620f8021896600865798021804200b600c802d95d200b6134802d8aa600b605a802d95ea00b62f4802d8bba00b609d802d82aa00b605d802d8d4e00b6485877c80430064010c11515dd007600a8e1480332bdc00ac047002b005400ccadf00332b8400ccb070033007400cc9a300331dbc57e40158032005600a8b088033012c00cc741003331e400cc0470033050400ccddb0033016400cc0990033366400cc03f003305f400cc021003305fc00cc82700331f9c00cc27d003300d400cc01d00332bbc00ccd490033012c00cc0410033345400cc04f003314e400cc05f0033003400ccf6900332b4c00ccf7900330a0c00cc3b700333c2c00cc02d00330064021c04300c713fc57e40438086268202fc00500bf1eac5744059809e01660258059828201665788059803a01660438059960e016625984e6809f00fc027c021009f05fc027caf3009f1f9c027c17d104d012e01f804b879e012e0a0804b803a012e192804b95e6012e002804e806b00fc01ac047006b2b7401acad7006b012c01ac059006b2bb401acb07006b126401ac3cf006b05f401ac021006b050401acaf1006b05fc01acae9006b16fc01ac325006b209c01ac27b006b00d402fcaf300bf18b402fc4d900bf1f0c02fc00500bf054c02fc28b019901660258059807e01660a0805995e2016619080598096016601f805995e60166002804f82fa013e010804f82fe013e413804f879e013e0a0804f86ae013e573804f95e2013e577804f806a013e05e804e8097011c025c17d009700fc025c021009705fc025c04b00b32bb402cc04100b31f9c413404b808e012e0be804b807e012e010804b82fe012e0258059808201663f388268097011c025c14100972bc4025c087009705f4025cadd009700fc025c02100972bbc025c17f0097012c02ccaf300b3001402cc4e300b32ba402cc44f00b3068402cc82700b3016402fcae700bf027c02fc03500bf08bc027cab701f1012e01f804b82fa012e010804b82fe012e3f38826807f2bd401fc015007f2c2401fc141007f2bbc01fc17f007f1d0401fc2f1007f0f3c01f401580420056577801582fe005600a808a805b0084016c17f005b05f4016c3c7005b022c584402195de00860238021970a00867bc8021804200b6025802d95ce00b600e802d903a00b6709802d9a9200b60a0802d9b3200b6578802d82fe00b663c802d809e00b6583802d9ed200b656f802d95a600b627f802d9e1600b6584802d850600b657e802d878e00b64d0802d83be00b646f802d808600b6016805f9a2a017e57a805f9bb6017e13e805f841a017e0a8805f8032017e089805f8d6e018a027c047009f0504027cae9009f2e14027c021009f0074027c00d009f268c027cafd009f03c4027c57f009f11e4027c0db009f07743be4021876600860238021970a0086010804f809e017e583805f808e017e5c2805f8096017e573805f95de017e0418968809f2bbc027c01d009f011c027c141009f2bc4027cadf009f2b4c027cb09009f021c027c333009f1234027c403009f0f140f84021808e008657f8021842600861d980218042013e583804f89ea013e57a804f84fa013e7b4804f9ef2013e569804f82de013e584804f9bb6013e5c2804f8506013e0cf804f8226013e027805f95de017e023805f970a017e1e3805f8282017e00e805f9e16017e025805f903a017e709805f9a92017e6cc805f9342017e46f805f8086017e68a805f98f20062027c01d009f13fc57e402195de00860238021970a00860a0802195e2008600e8021810e0086025802195ce008600680218042013e57a804f8436114a010caff0043011c010c21300430b5c010c1bd0043013c010cb850043268c010c19f004305fc010c04700430504010c01d00432bf4010c81d00431804010c6b90043008402fc62915d1013e1d9804f879e1442025c01d00970504025c35700970f3c025c04b009f) (ReplayFast.packedGroup 6 0x27e067800c80ab0c9402ac0e700a902461a0809e811f0094047caed011f014c047c1e9011f051c10b403f899e024201ac9cd006b2b3c01f402794e6009e56680278426080200ec01d004d006601a8172801f003c00c4015802a023a05bc18f003102d607a8018815b00d40e440ab802a168a054c1150031029e00e81a68147005422a409f803a0caa04dc01d1569026600a80aa812f09cc00c4093806a1d12048c01d05b5023600a82fc8117047c00c4083822e006203bc263003101a6138801880c30054403405f803a017e72d805f9ce6017e72b805f9cde017e745805f8596017e023805f8f8e017e68a805f95da017e03e805f86c2017e018805f899e017e050805f8486017e16d805f9d1e017e28280fe80a703645734051879e014603f8051974a1cda01bc051006f09dc14c4025806e00965748025801600960348025804a014e3488053810e014e57e805395e2014e2bf8053836601da012c015004b0064012c037004b01a4012c00b004b2ba4012c18f004b2bcc012c08f004b2c24012c807004b09cc012c053004b1754012c5b3004b1abc012caf1004b1024012c02500bf0b6402fc10500bf0c3c02fc0fd00bf2bf402fcaff00bf15fc02fc0b900bf008402fc15700bf229c02fc87500bf067c02fc95d0205009600c8025802a009601b802595de009603480258d5e00965788025831e0096579802590a200961e78025864a0096032802581ca009620b802589f200960af802585520096055802480a70064029c01500a700dc029c18f00a72bcc029ca5d00a706cc029caf100a70194029c06900a71754029caef00a71224029c06300a71244029c94d00a7206c029c10500a7057c029c9df00a708fc029c02500a7014c02fc309015500de01b8aee80932414024ca5f00fd00de00a8037803200de0058037831e00de01b80498092017e1e7805f802e017e534805f94fa017e578805f8292017e403805f8efa017e030805f84e608c2024c019009300dc024c08100932ba4024c05f009309a4024c0f500932c24024c07f00932b3c024c91f0091017e00a8806806f005401bc019006f020401bc18f006f2bcc01bc03700bf00fc02fc08f161100de00a8037803200de0058037879e00de00b803795e200de0a48037800e00de4038037811e00de139803781ea00de02f8037806e020e3598083875e0c7a040c185001501e603c84e6807b2bc401ec9d3007b07bc01ec03d0541003600685e280ff0034402407989622c1a038c371160d01be2228b0680db10e45834069889a2c1a033c499160d019624b8b0680c7086c583405f86da2bc2004c00915d1017604e800a805f00bc574402980521c3202cc9c115d1013e20c835880970074025c3990ec1011e00e80478eb61d82021c379067501062b3833a8073007404b4031803a1e8a015c01d1619004e0098ae880432ba4010c5dd08f1005e5778017802a005e00580178072005e5218017801a005e1e7801789ee005e07b80179492005e04e801795fe005e00b802195ea008609d8021805600865798021800a0086401802187da008616780218452008657380218b6e00864788021873e0086425802194720e5a00bc3cf002f292400bc99b002f005c010c13b0043095c03840178016005e27f8017802a005e4018017803a005e01a80178032005e00580178072005e00680178042005e04e8017879e005e27b80179336005e56580178086005e57380178cea005e5218017831a005e524801795fe005e25a801781ee005e020801795d2005e2b880178d96005e0a780178aba005e0c480179cd2005e57e80179bba005e6a4801791f6005e1d0801783b2005e2b380178676005e0ba80178cb6005e46d801798f2005e0448017838a005e3b88017956a005e18380179a2a005e36f80179a7a005e1c880179b4e005e03c8017871a005e3c680178596005e00b80319b5600c63c280318ec200c603e80318f0600c63c98031824600c610280319d2a00c601880479e16011e5208047823e011e08b804783da011e08180478bde011e13a804794fa011e18f8047885a011e02e804782e2011e13580e080870054021c01900872bf4021c4530087010c4874039802a00e600c8039948600e61e7803995de00e65248039801600e657f80398072011e57a804789ee011e0c6804781ee011e25a80479596011e04e80478082011e401804795d2011e27f80478146011e57e804795ce011e2298043851a010e0d480438346010e0d780438542010e21a84d480830064020c00b0083063c020c0410087237c021c4ff15f90106584804195e6010652b8041801a0106574804182ae010604e8041959e010619b8041906e01064e280418776010657e80418c2e01060818041940a010633680418daa010613b80418d66037201cc4b50073005401cc13b007300e4020c4f70083200c020c3ed00830eac020cae7008323c41cb4039802a00e600c8039808200e609d8039879e00e6524803995fe00e60058039948600e61bf803989ee00e64cd803981ee00e64018039875600e6114803995ce00e62db803991e200e62298039845e00e62bd803984ae00e2015ca4300570f3c015ca4900572bfc015c9a5005501061e780419492010657f8041833e058201fc00d126500f60b28b50806b3da401ac00d1ed500ce6cd8033824a)))) (q (q (ReplayFast.packedGroup 6 0x376c001c7a70007001c001c0030033145400cc25100c1000e1d98003874a000e57f8003815e042a000c00300032bcc000c01300031d8c000c765000336cc000c385000300dc000c1b300033524000c27d00030104000c42100032344000cdab00031d24000c2cb0003012c000c6550003341c000c6a9000331e4000c08900030cd4000cd3f00030e44000cda700031d0c000c0390003048c000c34100033de4000c3cf00030274000c09f00033c2c000c04900031294000c4a7000300ac000c0a10003000400cc01b003300d400cc3a30033014400cc91f0033244c00cc0b900332bf400cc20500330a6400cc8810033345400cc0730033368c00cc70100331dc400cc09b0033082400cce5d00333a3c00cc02300330ecc00cc3a500332bfc00cce950033007400cc87b0033007c00cc79f00333a2400cc47d00331e7400cc361003300fc00c40239cba008e48f802395fa008e44080239a2a008e1dd8023891a008e34c80239cd2008e7a580238142008e7bc80239e16008e6a480238a2a008e1c380238806008e32c80238a56008e08880238106008e04580239662008e3db80238166008e053802388fa008e04980238356008e0d28023815a008e166802380be008e74b80239d2a008e4c080de803700dc00dc1b300370f3c00dc09d0037027c00dcb090037006c011c37d00470eec011c023004f1454013c403004f14b40304023806e008e1d98023874a008e57f8023815e0a7200fcd31003f103400fc7b3003f037c00fc2550ff9006e001801b95e6006e01b801b8366006e009801b879e006e04e801b80fe006e3ca85c880270184009c037002706cc009c0130037000c00dcaf30037145400dc4190037027400dc4a500370f3c00dc0970037094400dc0c9003701ac00dc01b003f00d400fc051003f0eec00fc699003f196400fc1b7003f050c40d401b8a2a006e04f801b9612006e296801b8036007e1be801f8776100a00dc00d003701fc00dc1ed00372b9c00dc7fd00370bbc00dc08500372bfc00dc027003704a400dc19f0205004e1d98013806e004e1d2801395fe004e057829c800700dc001c1b300071294001c4a70007006c001c3cf00070014001c0a300070234001c0a900072c24001c09700070274001c09f00070e8c001c0510007247c001c9050007244c001c3bb00072bf4001c2990007000c009c013003f007c011c3b300470e94011c29d004702bc57f401f9612007e05f801f8806007e035801f81a2007e28a801f8792007e058801f851e007e052801f803e008e2e580238286008e32c8023959e008e510865c803f2c2400fc6ab003f132c00fc1ad003f0a8400fc659003f278400fc435003f2b3c00fcb3b0861004e57e801383ce004e02d80138ae2004e009801f95ce007e3fe801f82b6007e042801f8432007e14e801f803e008e011803b876600ee099803b886a00ee176803b880600ee265803b814a00ee058803c806f0f3c01bcaf1006f0c9401bc31d006f04ec01bcaf3006f2b9c01bc849006f180401bc005006f057c01bc99d006f176401bcaff006f043401bc12b006f0a5401bc7bb006f084c01bc05b006f1aec01bc029006f015401bc39f00fd00a60308029812e00a65778029806e00a60348029802a00a65798029818a00a601d8029827600a63a98029805201163e680458bb2011609b829c8077018401dc037007701a401dcaf30077031401dcaef00772bc401dc07b00772b9c01dc03b008b0df4022c1ed008b1df4022c059008b2bb4022c353070500ee030803b80d200ee579803b818a00ee273803b8a46146201bcaef006f00dc01dc03b008b2bc4022c07b008b2b9c022c04501330264065c20101970ecc288409986fa0266148809995e202665778099810a02660a78099871202660e5809980ea026657f809982ba02661508099824e026628e83a4808b2bbc022c03b008b2bc4022c037008b01ec022cae7008b011404cc29d0133021404cc323013307b457640458766144201dc037007700ec022c3b30a2100ee01b803b801600ee577803b8076011657e8045808a02663128099883e026609d80998196026614e809983a60266042809990120266288809980c2026604b8099818202661d280998b9202662928099813210b2022c37d008b2c8c428403b827600ee1a1803b83d600ee0228510806f033401bcafd006f06cc01bcaf1006f04ec01bc061006f025c01bcaef006f032c01bc03b006f0f3c01bc0c1006f033c01bc601006f176401bc02d006f04ac01bcaff006f070c01bc213006f00dc069c52501a7076c2a340cf819a033e57e80cf818a033e57980cf95de033e0d980cf95e2033e09d80cf879e033e03080cf95da033e3e180cf8456033e2c487ee819b0184066c097019b2bbc066c0cb019b0314066caf3019b0014066c03b019b2adc005406b80d61f32065c4b5019726e4065c0bf019706cc065c3b301972bc4065c29d019704ec065c5d901971dec0e940c5879e03160d9832480770f3c01dc1b300770c9401dcaf100772bcc01dc13b007702dc01d40c196460d1a05ec511017b292405ec3b3017902fe20c8514817b0ee414e407b80c201ee04b807b95de01ee229807b82b601ee126807a81772bc405dc13b0177005c05dc12f0c0102e6482816881232bcc048cdb301231954048409f9232) (q (ReplayFast.packedGroup 5 0x2e747800b90d2002e1e5800b80160036524800d81c60aba005caff00173a5418c40098002002657a8009804a00265768009800e0026043800980060026004800b82be002e40d800b80c62bba004c00100132bd4004c06100130094004caed00130024005c3cf00172924005c51900172bfc005c24b0017114c029400980060026000800995ea002605b800995e60026003800988f20026012800995da00261a18009810e002609280098afe00263bf80098f22002657780098d960026031800990c60026334800988a62272003caf1000f000c003c1b3000f0004003caf5000f0094003caed000f15fc003c061000f1df4003c37d000f1464003c4f9000f0914003c217000f057c003c0070013023c004ca4915fd0016000800595ea0016012800595da001648b80058afe1df2001c00100072bd4001c003000b0014004c3cf00130024577400580ba0016000800595ea0016001800581d2001600580058a2a0016178800589f2001620c8005961200162888005800a0036028800d87460036489800d87760036201800d81a20036030800d812e003605a800d8496003629280b28017000c005c3b300170e94005caff00172bbc005c0af0401001602e80058002001657a800592320016006800580fe00165688005883e00165848005801e00161f082f080070004001caf500070094001caed00072bbc001c08100072bc4001c0170007000c002cafd000b002c002c011000b1aac002c15f000b1dfc002c013000b001400ccaf30033114c00ccae7003315c400cc6cb00331e442f740138002004e57a8013804a004e576801395de004e001801395fa004e00580138022004e229801395ce004e2b8801395e2004e00b8013805e004a005c00100172bd4005c02500172bb4005caf10017005c005c00b00332c2400cc035003302dc579401395e2004e2b880138cea004e02d877e80170004005c0ab15e9000e000800395ea000e012800395da000e48f83428003000c000cae70003000405e40038006002e578800b8002002e288800b8766002e14e800b810a1ff2001c00300170004005c0bb0249001e428800785221fda001c00100072bbc001c013000702f4001cae700071464001c65b0007001c001c1250007056c001c003001701d4005c8530017085c005c09500171bf4005c071001701e4005c1270017095c005c1fb001707f402740078032001e57f800795e2001e09d8007845e001e57880078276001e0098007800e002a00cc0011491004e00080138a22004e042801387660a72003c57b000f1eec014400382b6089a000c00b00032bbc000c0370003004c000c0010007) (ReplayFast.packedGroup 4 0x3633a82e280170014005cafd0017000c060400980060026578800983660026002800995fa0026348800996462142003c003000f0e94003c001000f2bd4003c025000f2bb4003c009000f1444003c1b3000f2bc4003c02d000f000c003c005000f2bf4003c001000f2bd4003c3a5000f1444003c1b3000f2bc4003c065000f019c003c0c1000f127c003c3eb000f0aa4003c55b000f13ec0034009874a00260018009800a002657e80098d220026000800995ea0026012800995da00262b8800981da0026573800980da002603780098ab6015a003c001000f2bd4003c025000f1b3c003caed000f17bc003c281000f031c003caf3000f01dc53140058002001657a8005804a00165768005800e001600280098066002616580099e1600262bf800998f2002668a80099bba002605b8009802a002657980099b6600261a18009961200263db80098042002602680098d52002632a8009808e0026488800984b20026021800986be002668380098306002604480099a3e00261a080099a7e00260618009871e002632280099b4e00266d180098e8600263808009805600263b880098136002610480099cba00267bc800981260026004800b9126002e577800b9a92002e048800b80fa002e15b800b8062002e745800b8246002e050800b9656))) (q (ReplayFast.packedGroup 2 0x3e229800f882a003e032828c8017000c005c00500172bf4005cb2300171a44005c8510017002c007c001001f2bd4007c009001f02dc007caf3001f0094007caed001f15c4007c675001f0a0424f400d800a0036000800d95ea0036012800d95da003615a800d85d60036179800d95ce00362ba800d81e6) (q (ReplayFast.packedGroup 1 0x60018001800a000657e80018d2200060048001800e000657f80018002002e57a800b9646002e19c800b892a002e006800b820e002e005800f95ce) (ReplayFast.packedGroup 0 0x574800195de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010010010010000120021002000000001101000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010010010010000120021002000000001101000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010010010010000120021002000000001101000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 48, 56, 60, 97, 108, 113, 125, 128, 148, 160, 172, 184, 252] 0x1000000000000000010010010010000120021002000000001101000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
