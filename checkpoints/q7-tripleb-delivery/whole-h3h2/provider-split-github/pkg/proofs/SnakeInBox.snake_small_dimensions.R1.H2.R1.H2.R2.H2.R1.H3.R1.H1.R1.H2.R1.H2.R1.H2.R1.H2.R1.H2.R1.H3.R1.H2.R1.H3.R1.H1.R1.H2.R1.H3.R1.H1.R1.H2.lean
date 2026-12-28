import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x111197) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xee19c2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x2023fc60881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb8569236)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x19a32c6284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f42e83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c456831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108a0f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10c145) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c63867)) (.fork (leaf 0x10d18f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc157b2f4)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ce394718c3)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c17827)) (.fork (leaf 0x1622a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2744a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x122894)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842c821) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1d239c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1181df)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x121812)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xee19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1101a1) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4d82302)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22e454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x123896)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842f85d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021e43a869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043e861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239454869)) (.fork (leaf 0x1a625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xca58d240)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b232462889)) (.fork (leaf 0x10a163) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c434851) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466891)) (.fork (leaf 0xf61bc3584b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e6394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a452889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd619c31823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c456891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10f1d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x72064)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c71867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xbf57723a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8d9)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xce595242)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da344668cb)) (.fork (leaf 0x1ce19c23827) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x19222424809)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc6d8623e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1962ac45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb6565234)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd5da4246)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e638c59873)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x106a0b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1b23542c855)) (.fork (leaf 0x15a2ac4682d) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x13625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d232463889)) (.fork (leaf 0x1c61cc35863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235462895)) (.fork (leaf 0x1021c436851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11218f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61b43584b) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10ea1b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb155b2b4)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4688b1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xd159b244)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac33863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5d03a)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11d80a)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023846f8d1)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b63346588b)) (.fork (leaf 0xce18c23827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62d459893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1322240c809)) (.fork (leaf 0x16629451883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f88e)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1ea394718c5)) (.fork (leaf 0x19623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb5563234)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd4da2246)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842e821) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf61cc35863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbc5712e0)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21c434867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1141df)) (.fork (leaf 0x2022043c861) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee39c6b8c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe618c29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcb58f240)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b234464889)) (.fork (leaf 0xee1bc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12620c09803)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x15623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x105603262))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c456891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xde19c2782f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x79072)) (.fork (leaf 0x1c22844f821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce38c53867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc05792f0)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x107169) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xcf597242)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43685d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c62ac51883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc78881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11b806)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1161ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc71873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8d6a236)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12e25449883) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x120810)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b232463889)) (.fork (leaf 0xe61ac31823) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd0d9a244)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1de39c718a7)) (.fork (leaf 0x10f18d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbdd742e6)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023846f8d9)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121892)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10c17b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12222408809)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11f80e)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778df)) (.fork (leaf 0x1be27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x15623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb4d62234)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd45a1246)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbbd702de)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21a433829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232462889)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c434831) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x11718f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f2fc)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c234466851)) (.fork (leaf 0xf61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639471863)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd259d338)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c456831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1111d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce38c63867)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x104169) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2844f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8a1)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f63cc6d8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xced96242)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a23346588d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a85d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1722dc5a8b3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a473869)) (.fork (leaf 0x16228448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xc758723e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023fc7e881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xb6d66234)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10f1ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd5da4346)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334628c3)) (.fork (leaf 0x10aa13) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e634c59873)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x10a16d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb9d6c236)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba354668c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239464869)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc9d8c240)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a232462889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac3184b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10e195) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10615d) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b454831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x6a054)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d88a)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023846f8a1)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x15222414809)) (.fork (leaf 0x1c629451883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15626c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb5d64234)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1cc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842c851) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44680d) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbcd722e2)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a433849) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x116a2b)) (.fork (leaf 0x20220438841) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762d459893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11a804)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x123816)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b448831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109145) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844e899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de39c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x15229c52889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x122814)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43683d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc31833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62cc51883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc70881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b45588d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc69873)) (.fork (leaf 0x10d197) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x124818)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc864398918863b0c7419082c488d33c9c79b439d873a361a233c39d1b09118e1ce8d8288c30e746c0445d873a35fa18fc31f1939116e18f8c9a88b30c7c64c4451863e325a225c31f19290cae1958c8e88870cac64644418656322a21fc32b191110f61958c86868b0d146384435868a31ba219c34518d910c61a28c6a885f0d14634442d80163182215c363181110a61b18c06884f0d8c602441986c6300a208c34717cd0d5e1ab8bd6881f0d5c5ea435986b22f221b3c359178d0d065dc836706822eaa206c367174d102e54285e488132a242cf43e7951216721f2ca890b350f2e544859887932a142c8429d95060a72020ca8300810f1e05183c587fa04b21e1c491056a0c3a1ddca99101a26cc4bf43af901a26cc41843a98596175c43f85ce874b366415b8d9a873b35ec0008d7c86f31e2c3c6878f0f220b1c434886d15510dde0e88a9083172a1c0c4818a86b7021c040435597be2f841a9c5e115250d1663282cd18cd0cae6418c8503132a440c486dd15350c9e6398add18e90c7e64882ed1925035631680d51529047e6288c4f18462b646124119823230ea005c00b189630ec184800b06be0d8c625811f17f2302460d800b06c60d1c625811f189a30c46198c23184a305c603837717ed0c266068ad7181d047e61d8bef15962fc2005c379023e0d8c605835f17fa0d6c5f6835717ba0c9c18f832b068a0d4c184800b1e6a3ccc5b6400b80162dea184c30917110d4e1a98b92868b0d145d0432b86562ec218fc31f17810c9e1aa8bce823f0d8c1af834706ae0d6460f8c21181a303c6048bf917f62fbc5f48bd71792047c1a0832717522eac5d28b9903322e5a08fcbb91766047a1bcc36306be0d1c61a8c37184630941ba8c1b18122fec1bbcbe717be2b1c5f04375984a308c6068ad3181d0d9e1b38b9505922e5a1b3c32717310d8e5ff82d918010d7e1a3835b17d50d1e1af8363068e0d041938bbb177a2ed45d48bab174a2e640cb8b9686c70d645e5435f86ae2f621adc35b06b20d545e6435b86ae2f6a1accbc300062f121abcbd105962f4a1aac31f068e2efa18fc32b063e2eba195c34506562e7a1a2c353068a2e421a9c35306aa3ccc7988b6a86ab002c5bc435386122e1a1a3c31f06822eb218fc32b063e2e72195c34506562e3a1a2c345068e3cc47978b68868f002c5bb434586122e121a0c31f064e2e6a18fc32b063e2e32195c32b06823cbc7968b668683002c5ba432b86122e0a193c31f17160c9c1958f2b1e522d8a195c00b16e10c9e1848b7e863f0c7c1938f2d1e562d92193c00b16e50c7e5c08309950e2df2005ca8316dd00260048b1500150c1e0048b1300150c160048b1100150c060048b0f00150bce0048b070015001e0048aed001500160028ab9000d0bb60028ab7000d0b660028ab5000d000e0028ab3000d00060008ab100050b360008aaf00050b2e0008aad00050b260008aab00050b1e5448a8515490b165438a8315450b0e5428a8915410b065418a87153d0afe53b800a857b29d400542bb94da002a15cca6900150ace4f2800a8557278400542a593be002a14fc9dd00150a664ad800a85272564005429192ae002a147c95500150a364a9800a851720bc0034289905a001a143c82b000d0a1641480068507209c00342818ff6000a13fc7f5001509f63f9800a84eb1bc400342718dda001a131c6eb000d0976374800684b71b8c00342578d7e000a127c6bd0005092635c8002848b1adc00142338d6a000a117c6b3000508a630a8006844b184c003421f8c22001a10ac60f000d083e3068006841b182c00341fd8c12001a0fdc607000d07e6302800683ef180c00341f58b92000a0f9c5c70005073e2e18002839b16f400341c98b76001a0e3c5b9000d06fe2db8006836f16d400341a98b66001a0d2c5b1000d068e2d78006834316b4003419f8af2000a0cec5730005066e2b68002833315ac00141978ad2000a0cac0070ace00120c7c0070aca00120bdc0070ac600120bbc0070ac200120bac0070abe00120b9c0070aba00120b8c0030ab600020b7c0030aae00020b3c0030aaa00020b2c0030aa600020b1c0030aa200020b0c0090a9a002a0afc0090a96002a0aec0090a92002a0adc0090a8e002a0acc53d0011055e29d800882ab14dc00441538a6a00220a8c50b001104a6253800882471294004411588220022081c40d001103a6205800881cb102400440e385960012070c2c900090376163800481b70b0c00240c785820012058c2bf000902be15e8004815b0aec00240ab85720012054c2930001029e147800081230a1c000408f85060022044c281001101fe13f800880fb09f4004407b834a001203cc19b000901de0cc800480eb065c002407382ce0002038c163000101be0b0800080db057c000406b81620012034c0af0009019e056800480cb02ac002406381520012030c0a70009017e03e800080bb01ec000404f80ee0002021c06f000900f60358004807701a4002402f80ca0012016c063000900ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c3454746578e0e2a3a329c70f151d19463848a8e8c9f260c54c4647860e29aa004c00914f119163e08a948c371d6454945cf92f22a6226ac4d5153908f611e8a94847f08fc54a458f8596173a2a2c7c31529113e3de8a9488931ee454a443380121512213c449089e2a9a1acca99139e15e42b5403f807e163c547430988660c2462c8c51189e109c1848c59023e313c6288c5b0d1a30ec61f8c2906b2303406a8c0e884f2a2c0a143098c36109c61d83090c8e186c32283591856304420c85bb06aa103c1b385e3081a2e8c55e8ba48c8f186c5458c25185219141ac4309984630a418483588c8b303405e8c0e807738ec01d8e3c837b06f4547464385be0b94160435f9536140454d818706bd18f606880cd058118ee54587cd0bbe12d231aca9103020dda318c913169e2462316c27300a604b228ec0090a3a1512311c8e911de2aa22f1c5e3176d109e2138c428b8b171477d46218b8a3be230dc42718890d561aa8be28b7716ec5f946199526177430aca930f1e1d72191cdeb064637b2309cd230f263492308ca930f1a1b2c3b0460f9c76238c71e440384f2100c33a812e8c1b217c42e89cf0b1a2a3c01f8a8a8c170b9c17089148c13001416246079ac209e46af46059a62348c5758d248c072a2c0858acf021117fe00083330b6d17ee31c87b88bdf0ad422245e9892615ea0ebc1d71521179613c8a91093a01641bb459983062a422bdc47515f211b2216c8df11b62aa2214c49908f110462c1885684f309e454843b18412081c1604375836e073442a43638762238c54b435f893a16621a3c2c90af50d165498761166a1d72197c6c90eb10cae36c878d0f010c9e43f887b05850c7e0988ac9026d04661c9838f154d045e6f5832f1bd9037e48b8b531225002e19385e5063e0cac1ab8c81068a10a4208800b068e0d7c1b18c61189e318c6068375022e303c6068c51189e2f7c5f080df0c8a2a2a08bcbe717f604646068c4f17de045a08ccc0917ee301c60e8c310232311a208c411182e10b408f8c2c885310b408f8429186231240058c628bcb327c6544327997a32ec2f28cab064e32b22f2c35718fa110c22d8435993e329a1abc4350bca109c6248357085230ca2f2cc5f084e310c61d8c5d18a22b6c627442786ae30bc616837506b30d0460943578682104460c4341884e17942f4835706b2178c1a045e986aa2f922f2c5bb17e9178e5488bb500b62eca2f0cd6d000e35ba2e6cda7000a36a22e5cdb505ce36da2e4ce6907fe39aa2e3ca991d9a274476545c595323bdc2bc8ef48b873c5c1838f1888573c7c0048f208853104460e842b0b760d7c5fc44118852170c1aa84108b8716ec5fb435597be2a4c5f08355098e2a2a2e0c6d10eb116fe5488493009a13042dec17f03ba075a026ca9103c2013425e45bb97de02945f841d3989e314435486a3058d074641a892f0b02215a03aca9103a201d40e945b9925e162c41988568b6f0abc16f82948b6b17643b145b38ebe2a4a2d8c6d10ebd1136757844d1d6116be54c897f169626022d6c8ab152d167e3ab8a928b3b026c16244d989b22a722cdc381015e0e1a2ccc2b50875164602a830e8af328a454942b98d0e0b1a14cc651151509fe14c827f05722aa22bbc0bf01860b022bac42308420b022b9c47d09022a9a2b8c86710e20b1a2b7ca9711622d2c459456d915a2a5a2b5c97b153115a635286a71551159e4da89b1135e26cc163869f0d422aa22b2ceaf136e3ac22b1c8ed11e60b1a2b0c91b165e24722afc2e708e511be23a8afb08dd157654a826d047d156e09b82c7000a12922acc6ab0d5a2aa22abc71b0e422aa22aaca910a361264283830f03a202b42a9c0750589154639c87370a9f20cc16145418fa61eea01dc8e711ca0b1a013cadf03a900965488027004a150401d851a8a9b33646774541804e00ec01285408a971054248846c8a9322d454b4547882a124c236454195222bc4284423984722a5229fca9103b22b8425e453d8d8e1b0229dcedf06023b8229cca9504ce13e229bce3b072e38f229ac2c7101622d2299c33509b114c67078e248a5b39d41798e768a333c0428c452b882a134a294cb0109b5146e24c83128a0b141478545198a0a3c2228ac9b1135e2aa2289c9a91535091614082448a231e343c3450d902a2a62285c6190b9d142624c83148a0f2a4424c84bc8a0b3c141828f0689cf139c54544ff95161f4c30e864a89fb189432544f9952a080411b41d983b22a42277c9cf153113b610f825d058d139e3258b290c91091612282c289cb2a2c3e984c8847708ec54a4285850a2a5a26fc80710ad08de11b8a9489a30c5c5798312899f0c1428644cb89ae2a72264ca8b125e18ac32542cf85aa0b3c16044c7811a178c54b44c59522061c249837685af0b6c16b44c3830e10ea11fc23f15d208ea260c39507220b1225ec1d3152112ee54a8521040e08da25cc2810586258c54c44b58c9e2a2a258c41509ee134a256c93d12822aa2255c8dd09550d46494892115510d3e1a7835105810a1614288b10957238416344a98ca62a2a16bc2d70581129e27b84f90f05109620a8a9b084a2a6451384a0894b04ec09e82c4894713ec26944a1901e26cc4be448f90ea21e4161448b89a6121e1a5834905810a1654b88ad050a22c2242c4e50eb111ae19f833d0581) (ReplayFast.packedGroup 6 0xbb4260479d952e175c51381128f3718e454587cd0d0a176449784b48f332a6451388110d3914f637a853c82272a5c40881128f2f2a2c2ed86850969144636c85108f132a643278663101a1b3c16342878cc60a1c2b5477b924624b428a440b8d9e1a92046ca97011a102a3bbc96112c60b0a3bac8070d3d1dc62f6878f0edf1e1c59b87828edb079c0f684c08ec326cc4da82c6811b02343afc35315151d7613c82670d15009e548802709791d6e01980c5006101be037806d09a51d6654e84fb09a61d5e102820305811d560ee81e109811d4e12382530d15107620f841d05811d3e0ee81e105891d2e133824704811d1e2bc8a988e8b00d401843e387c624dc54b42e985d20bac16047439c8a391c29b8e2f1c263872089ca97124e15b2086ca8b02262b1408646e99d1e3a92230ce851cc21182372ce3f1c9d10fe21f8e308dc7386471846e19c3238aa36fcdf11c0d1b761d28dda8dab371c6ed45e19b8e37822e5c5e10b951b4e6948d3e8d8f34a46a246c18b8a344a303ccff1a25180667f8d188b87170c677442f885e332a2f3ccb11995178e2178cc48b9b32c4662445d887e1b94716443f887e1b8c70d443f881e1b84704440f881e181c6f9440f874a17346ee43a5874a103c21f845d1b210e961d28dc8881f171c20786df1aad171e2e386dd1a81171e2e386d51a55171e2e286d31a2917162e286c71a0117162e186c119e1170e22585e319b5112e217844b198d0d6e165801308d60d6a217c43d085e32ca0ffc3ff1291020616580bf010e07fc04045ab8fe216aa2d4c94f0b51169e4ec85a68b47292444d452f94921802203ca670b4509ee53285e6832709ec0c94045880e011212cc52f04b10d061a086e886cf0d0461f83670b8e315a21ec341087a170c620453b8a7617122e4c5c90b891d067568ebc8e7f3ab475d473d9d563aea39dce8b1d351cd67458e988e67396423347319c72392a394ce371c951c7671c8e488e3738dc72447199c1e389a387cde71bf91c366f48dfc8e1737a46ff470988b2374a1cecd4b07391c1e6a6839c8de7348469a46f19a3e34d2377cd211a6d1bb667b8d0a8017002c67346eb80163392374cc3f08790d06374834118291ba66088c2a88573c3c215445b9e1a10aa221cf0f1e2510d67868f1286130c24667440d86123332005c309001633421abc40d19690c26374843508b6110c184835718fd1ba62068cb88dcf103465b442b9e2210aa282cf030a09171677885c48c433bb4310453b9d9214ea2e4cec70a7516ee76185ba88cf399c23344639cca118a296ce630a5a1724737452d8a5a39ea372ce170dc73814370cdef0c0f37642e6c3a51b8911666cb845888a3365422844419b2611022e5cd8f087d0e9622e85cb0b9a36341d28d9c8b9b17346d545cb8b9636e21cecd5d073910c66ad84308833356420c45e19aaa103a22ec6df08ba17846a986071ac517862f08d708dbf34f436ecd270dab3444369ccfd0d8f33b4360ccd70bc7330c225c42f195d10f662a8366885f171c2f1844b087a31dc629842e8bc7327c65045c7987a170e6088c2686ab2e941aa446997460d52215c4690856170c78e442b88563c92234c4690b8e170c78d45c788563c8a29dc53b1dba171c769453b8a763b9a2ddc5bb1db6171c76845bb8a763b92233c4670b9239ca233c52d1cfd118e23185c91ce1118e2968e7c88c311842e48e6c88c314b473c445988b211841d28da488c317346d944598b963702228c45108b20e946d144598b9a36c2228c5cb1b7d11062208451074a3682228c5cd1b5d11062e58dbc887f10fc22083a51b3d11062e68dac887f172c6dd439d873a10fc3038d6a887f17846bc443188ce10c43038d68886317846bb441988c610643038d66883317846ba440f88c2103c3038d64881f17846b9440d881a11641848c7b0881103664f8ca486cf0d9c228843f086231e21b3cc9f19450d5620c85bb06aa103c1b3840d0bc51afe3698a928837106c54d896515311af676a849b1dad156e2fc80a50be2156a245ca9d09ea122a0b4c2cd030205a22f7ca9b09ea17ba2dbc0010b6d1aee16580b5013a020229ec2cd0a7915a616580a10101159e4d789b10ad2159a35cc2cb010e0cdc04046b7859a060c0b4450b8596142a1a6ca9d069a128a1d7c005075d12c62588a9c8d6b0e1c57a83888d6718fc39783a88d630e2c56483848d5f2454596891c89bb2a4c3b08b210ebd135e54e84dd15d2135a059c2d90165136e26d8a9c89a7134c54e46ad89ba2a7221dc43b15351aae3ae8a928d4b1d6c54946a18ec22a4a003c0070fed0dae1b58a968d3f00043fe43018602279a34ec97d15311a6e4d28a9a8d33269c54d4697860a294234ac00510611a4e4d18a9a8a8726ac54d4307860e150a087c10f1515192e3258a8a8c931924545464d8c9a2a2a345c7bf15291a263dd8a948c2f0b6430b468191662a5a33fc8af152d0a5600082948bfb029454485fc8cfb0bcc4ae467b859a05a21b4c369152d0db61b68a9686df0dbc54b437386e62a5a209c2f308250dc61b88a968cf30bb4379467785960202084c1091515044e0898a8a8217042c545410d821a2a2a088c111151500c6164803083ab07545484445888a2a6a0e2c1c5151d07060e08a8e8387070c5474675859a1b02339c97f1531198e4c08a988cb7))) (q (ReplayFast.packedGroup 6 0x1f3e3e789cd0c8d26260528384930f14344b7498395de0dba4c0c5db058d25fe54d84930875115622a89b7153525f6320863f058525ee0968acf025d25e6498892706dd259654a864112c925c63e5861a8d7f2a6435f85ce870b0e1c578838482db05b434e496f952e0dcc562836c8a832a543db854085e70bcc554496582ce058c4b28a9492db1f943be496b83062a424b4c0590a35257e4af8a98929f2a444a789679522014424c83130086141a3afc7cd0bbe192a263c4c70ebd25963e587b70d11257e34e8b330c9d25760c1843a92b7206c34f495986560b1a4abca9103aa2afc0eb49558c56254e4978914929f01642aa477590661dd24a4c931124e0daa49cc27306ed1396545858b09c924de14481c09267028c09746338262018c09642898d7e2a620e3c85f038e0a2416345f58c6617d2494c13b013204ca451ca9d0402128a342c3fd01460e0215cc6850571223e09f8141154d038e07182c48d73028435c4369887a22aa1acca99100e0d62047ca9706d22bfc1b5407d811e01f425e482f85da0b1a415c645165e151235eca97114619fa234ca990d7a3aa43a088fd10550f8e35e83e3111e37ec7068df5105d0d5e2348cc115222a3c656888506ae332466e47338d7a20aa373c3e30e65118644783e308c114b61f1852c8b9711a437343a590ee172a1aac46910ee0d541d28de0888321dc220445190ee1142384c8770e111036234840c924b11a41ab442f86aa11a4217430988d20c2236ec35508d221dc36e46c188d20d54360445d86aa21dc234845c881f0d542348877081e381a2f1c35508d2178a2e3c46906aa171a2e1c46906aa170a225c46906aa112a21ec46906aa10f208fc46906aa047a2e2c46906aa171468c46ed80161bb221fc46910ee0d5421f45c98d7a172229dc6bd0a7516ee35e85ba8e77223c39d4735911e1cd2231c3e308c5119e1f18e5b08cd24864478e86923b223c7444185830a19ea488ccf91a05243615a838082232a4c391878f0689043e0888abb021d242e249818306ed242624c846c898f131c549490598a21a346274891952e385429b889092072a54480c267047923f675b8eb90aca3a7c75148fb951e15fc47cc7d70ca123de75788b11d6123d67578eb1137e271425648ef86aa11a466085c291d320d4493891491cf120c23948e59bae37e46fd88df8646377c46dcdc31b9523666fa8df70646370c36a48d38a0a22e6310851911891ce63bf8b3b0ef90d063f2873906811cae3958a9288af26dc22b8a9a8dd71f2c549400b88d21bac4698cbf119a22e400548d3881a002a466c8851955223e740841b1d0511a66398a990d7e31d21aac355111e2a2c2c6846887c7397c72e83e312762a2a462cf15085522e61ab8308916b18cc2f9858e89a315c4268486995360ad4248843a849b0934434861a91672a5c2ee88f30b59012e0258025006122c64e489c7058d22be549878f0c2a07dc3c148ad87b60f84553455d952a02e42ae47c38f862a621c8c2ad07221ac2455cc510286313a145ca99101a217c14585ce91530f541e646378c6618dc1614813924e204a02ac055114f00cc018478995320b1c3c4880d0516217a1a9c3530bbe0dc23fdca8b0d0e161c3fd88a5963a19323fdc7fb1515228e58f85488817228458e840a8093009402480308a1717cc285440b95261e3420548a195261e3436785b28d23274454c428390b20a0c42b425d8fba08ea0c8c61b04ba1aaa01bc0370061025604a8082808b01140c8468f8d221a3c554482f9c16388c719882e90e321c442f489d864a0b12040c09d0101226e54a8267046d2006400869e9133334c0f88cd4912b33042e6489395261e3c2ee8366912338747178e4086cf2a4c3528b310d550d062f9877c823f0d0408f836690d3091c4348a92911f11a401f83549113334c38b8cd4805f043c017810a910b334c0f28cd4874f38ec1d38e3c8ca72a3c36587170ca5220e67d8d028adb09b411d45639c76158c71e425b8f06096c3be42158a9208542b648139026071a16ec2e305ba0b02130c261047521f604b80b290ef36242868d8a87c739741f18e5e905f1cc43a187331caa1cd4231882e90931e2c424487196362172436c6cf136a173a3e0c78d0f8121a63688a8e84c7098c2d9484d84da04b2424c791155121167198e448107020c33b484185c21fca41cca9504da08da418c0570eb513e613484f8837f19440df8652905f1cf4744882b1d2a20b67538eb686c70d8c162482b8b9216ec2828621086a146422d455d952a091c2ae48298f1e0b1a413c2e305ba0ec2412c71f0cad208e2eb858e9043124c236481f8bba22da40ec78f0be21e0a000c0010585202e545858710b21fbc0e68b1d053120162b582630c9d1ffe2be83468ffb20440e3c857038e217a29aca97050a12ac2ee85348ff7161c34382988ff32a5c4088a270ad91fde2c589cf10ad17d62fa858e8feb2a2c49a858b1516177c3eb864a8fe7126423647f1952e177408947ef839a071c32647eb8c36083c2d947e395161a142ec84b48fb32a643b08788842708441098376818b030406282c08fa32a643318761036e07260e486568f871b3c4e485ce8f831b643c247bf88922ce434547bd8b020d1a3ddc3f501760f323dcc54715211ede37b86f505851eb61128229000d1ea62c183468f3f) (q (ReplayFast.packedGroup 6 0x1812254c4ed04e907a63b681e9023109d625a8b190951098e13a826289db186c27686aa954333a43958cea953f37ac4338dec951b265c75346d38da60e924afca991366257a543c389159a0e2a542c2e70f792a0e54a826901a608da540c269048e02e42908240889729ec61d88ab089529fe348847094fb0ff402c8a7c8d3f0b0c4ec869e94fb1264169830e93bb0b9c3f9443d94f610f44ee4a7b981a303c05e453389f614ca53cc927064e1aba53bc4631bc529d654b89350bbe16b2539c0a107012416396872f058519fe54b85ad16a619fa21ec43d023e241461d49f38b0220d4497885c92bb2a5c493854891db120c238483d9536107415a895c8d6f107435b482f907a20fc32543a18276051c4f9413d874223b44174039951604f401c4685856a14043424a71872a026435a4a6f81460e0a536c4191a5a350a199c33305811e563ca8678940f0cd4503438387022bfc1c14a0789820e441c38099058910c64958430923b185448e44318bbe22da20cca3908310e7651c86ef1a3a0e7469887091a8e1c3c218853108c61c6c6f189fd1bf21cf47068a070e650e9651c83a494d728e4218470794721c1a534ca3907391b7651c86dc881f28e42074a67952e0b14260829b06e1299630f892f123d20be41782c494c30344029803094bf13842718a12949b2a6c15a85ef00f210ea183c4e3060d043654a8521149900e654580390219296e19c8881152d296620a84728aa320d42a842178436085c1bb4a55830e111a032c38b00ca0e02529c58b151d294602c884c910734c430286131105293e02c831e88af115422b82c4949b2a544818ad111352606669871f19a922767468e908d372a6c3498b5d0d35045e6f58ded022e2272142ca9713020a1235eca9711ba1af24bfca9b030e25fa525c097026d292618c8ac1062928fe6f585711bd928f624e8059061d130e54d849d098528ee3c88780947335441298d4e86130c246608cc8946f380c700833911022a5a518c6270f790ea631283a8945f2a643688a2d902228ae2e78b5d0ad525e605580af06e1036e493893112f2036c1b542a7854e0a52261ca9b09ee130a514c9a106b5287e54c869d1692198a50ec05907f20c3a509c1e303be2a9a503ce211d6e38cc7538e451416265a4d5c3271355274619a89ed13562a5a4b3ca41001113e627c8a94923b06441634877866a04641c446e19c82390c3078e290dc11af640786bc83df201c3fb41e983d207bc2604841952a08e456a823c902b149c42046f394421a5a377c6f30dde348c6928d1b15d6343a3eec5210aea134a106c64d041a192a3cfc44f0a4a2a7239dc0bd0d111cd66f5886f1bd915e63ec8a990ec215e459a8a270ce60eec40a82c70f3e0dca373c6e70e75119e233873a8883119c39a441988321102206c40d19c10c261848ce28e77247439d4459923a3a5a228c45110ee11646ea47db88a23742231c4511b9d036672b846281af035c06c42538fb62a4c3ee825315151f6e54787db152515564b385548c5f0ba431748a782ea281a43ec02110f920ae49a8a128e8b20ac54a4055816e0152205c40b152509763e6825c8beb0b6c3a244a189422a621adc00d06b517ae02988a688a7222c2fa444d9d5e3ac422684528ba3274454a458f8e4e17442f5858e8f7f1efc54a4a1b8e5a1b1437a86748bcf172c2f34a1984f21f9411f49199256187c48c4a018e4e280250bca9d0aea135250ac2430ae5284e2ef8a0e9423161c42e4a0f9022289c45b4a0d882a2a6a317c2e7124e246a064c91b0ac208ec31780c91515282e72a8462940f281c54c4a0980ae00c206cc0d90581281e3b086cf0d392816364867494072a6c4d988190d31167e549859f0c3528062eb89d493ff0fe41e6432192560c8206ac0cb019e0b0205ec0bd01aa2a2a099c133157e04d24fec6e70e69229e05b88a680b7016c54849fb9256246209bc133158204da14ec50d05392486720852d9242394429649f98fa627c24dfc9bf1d6127de493860a93eb334c2ab8cd493e72a2c25a8b17053123f64f48402918b314462781468e832a647468e911d521d042e48505118a146431088fd0b7527ae4f68915125627aa4f8c44f16821a22196cdeb065a37b24f7cded065237aa372c329065a2a9a230c6e508c122e61fe805902691ba67498ea90e823a342e486e90a0a3ae445c49ed91020cd454b448d954e12340f184bc917316ec45c49eb866a2a5a2a7c8350a9d27a602c8a9093cf2a7426a8b0309b527964c58a908f932a543ef87c90d1514962928a631529278e0a186a315150da61b4862f181e047c61d89050172308c21e43699516309405e8c0f06d1278631285d30e4e2752087c10f1515167e59d859e93bf343c3098d171a5923e6547858b11f127765458c2506d116f62de8a9092a718bc4a9487d894a21f2308ca930fae18424ecc88711160b0a4eac88b0bee163a213c5990bc9047608e810c827f04fc0a084270949181669986051a1e345a4e8c23d15a208da4e4c31515e20c4a4e1ca8b0fae26b24dec0cf006115fe160857700610d1e2bf834688a7114c55349ad951624bc2c5864c935724ac48a49a98196268a4d3c45f097926964d0810c9347027c33b49a1816a02dc160499b9c8a3adc72a8ea708c6265e48e8e94932b0ad4358498f81460e124c5c49906ed) (ReplayFast.packedGroup 6 0x85610a81c70a912c9624c8a90935f02e45924539952a035c29c462d939626bc327402b805618b25afc0bb13fd2bbe3ed8de28d772bbc51f4307840a1aea0c8c5df0f9a0642128c251060d0d6e21084230aea268404f835a96b7108c2ba89a3890e268a470c5750b6d207e470881e92cf29744a28966964f2c9c3c34b598eee1dd41614b3f8c7a27fa4a8c441167d16ae2d589508ab331442ac8c4e916f1a4424181d08bb7176c47088b696ab27f45844b4d94d62c3a1baca8b0b0e0dd414c4b4b85861ddc364856a968f1d1c4f344dd8e4620a426e4b458bbe1f342cf4ab98c02054a361c0b5157119d639188290ec5116e3618674886b10d422d4b4393fa1d0c5844b3f81b22c1a539c4fb14e5053606a814c9677212451a87829667277c0714b31951624d42c0875e96172c2c26a4b2d85a227fa197ca930e5a1f341974b25848e0532591c11f0b992c866fc8a6a9203240454a4b1f941e02941cb838495ff370c55b4ab9813e04d2521ce351c8900265218008956f178455e8ab59bae1b52340c92712ba2c843404a2988b21d0241ec013001e20f235bc20700261ada383c013002a28a2312c1630c491146383845094d329a422847098e0e1c22282ca690e11110e2828442886b141421a4719956a1c62542cab51c4529ae55a8e20881b103455c430986122ae2523cd4914d5188666f8ab68a07140c5238a9a895312a4545436786ce1882314c62915091f763ee8a9c95bb2b7454a45fb8bf62a52130c2611515251e05e8946950308045404ab395662a2a299c53315392a261ff80590625229e0bd88a690fb007c43e425584a60952485caff15291c9e43f87268d4b258c352489d913a2a5a13ac27515151cde4858a908a7b1cdc4b186db0a790f9e02d83e687cb016c1f2459780b62a242cb43cb80b60f2a565c88f15962a9a58ec86510c6212258dc6db12db17e44b64b178ace19f428a4b159516159c3b085db04e90a8e1518294937326e47584aab828e2aaa589cd3901c51f1639187c4962334b4363469589561d8434a82c68ebf1d7c5454b0f8e3638cc4fe8e451613282c583ce9d15362a647468565159d20b639e882c960b12ac415454d8a9a1802218ca2708612c0654a8269040208da541ca950a46080454148d191aa234434d46959032203c34a40398072130255dc99d13321ce20e1c1c3157607021abc357156d2af66fb8abc95ff18743f28adc95cf372c57341538c2634b20a8c15302a22a9a57eca911982221420742ad855a1ac257ccc510292313a57ac3fd15a918960b78624829b09b4120414b989e052c0a64af38ee21f041634af18e8e1ab2577c2ed022d2bb604389a295d70714144856a8cc309cc096429185220afc33081fe8e4b013c08545fb8fca17ea204c05b08111a9639286a4836f06dc32548b5995a2a3c5488cc1110a22d2573cddf15b12b96534870908312b86198811907152b7e6a38a6a88af3abc22b8eb095bb1c8c3e6868a95b7337455b4ad586962b52539c34b14e51c9e2eb872695b337d455e43c784e60f1a45ac5cd0a990f061ff83c10ac1189631289aa8e4f1c9c45a4ad785521ac256ac09f07011b6636c89b50d9e19e63c6867895a715346824ad18a9a181a479c4c10b391cd66f58ded0e6a21ac554413d9c7638f41d388f302790c966f583251bd91af635e8abc883338a468d88831a8e29ac2318d171a5a1c346f18d431bf2106455a8dcb0e32377c1f145c7932e3bac2e3459d87160e1c154859c81c7350c20c40658716019407145c79d4e3adc2dd88d2829b053455343a58b8e0e92066c0cd013e04b2567c73d132e20b64168732959b161c42c42579d5e095c75846a58db62812099c099026517d602980b70be9188635586a504a61882565c265026116de2db82c09593028c4bd4ac7832e0b0a36ec6dd081e1b7c562c3231b852b0636a86de957f1c9439382c28b832a4c51385c0902f348c3c98d249003205c4004ab1952a034c41c44a38686128a2d6c8110b5929ee53d8a9293a30d0c4e84aa1911e0c7a53dca27146f1b442cf49478c5613e20dbc1b709690cbe2ef8a27065d24661d884d291b324ac325489d8bbe2ac235ecdd71b9a377c46c4009928e00222eac2d90e9d142e2ea850a850b1af4142404785b20b1a012c025008d188614481c284c318a42c0864a84872a5412182608b6f121c2db45198c421462302c87312862462234c60508b2227423446e98c0a1ba21ceca370c0a0e723a0c6050e8128e6302846887c728dc30283e291df2a8453d88ee8e67181439946df946e1b7a1aacaa114f628e41aa4719946e1c62298ca370a6110be53d842e8dbb29ec55086dc8d8329ec55086c088bb28dc5508a7b147211722f1ca7b0bc5171e53d8aa10b8d170e53d8aa10b85047e53d811e8a9b2a842a645c5954229ec2e246ed95421bb2005caa1001633dc686443f946e2a8453d8a39087d141630285048a33181428c4abd946e382a55ccaa119e92ade5508cf2956b28dc7064ab3926a16343254ab1926a1fe2023c04700612abe54e86ad15ce1352556c61d05721952414c78d10512aae04b812e881f2a8451b8a7b1bae103a469c6050a76234a12bc45705b222c2119c23304ae15aa552c6070d8f1b1c20c4aa387f610ca3b6c81112b918163028a9b1dfa291c77f46059dfa140c77f44ed9a3a)))) (q (q (ReplayFast.packedGroup 6 0x54e0a980e28dd7131c375861a971b00bc260455393420b04029831e8087010c2a940af971a25bc06e80af14912f065488493072201345dfca910e9e0b140bf8956977b2a2c0ee874f094a2eee045810e975b190c5d64bb982fa2eba5b6c49905a6239a041c09301052bb63fe82c6827704ec5b6487d813e1c1a2dfc9a10bd62bb4160422384f216fa110c87d0442088c5534bb78d2211ca5daca950f8e1f7c3454ba383aa06240138b1d8fca1ce2435ca91093221aa57bc4991521098e3f58263058d295654e8525155d2476548849900b2295247ec8fd0d15137657b831086f313744318378829f2a4c3558b1d123901ae545808b07b6053c084406980d201841c3406380d6018c1c342cf85820b3c5044983952e260c1b64ba18b962a446608cc917412e5e6818d1d11052e1600f8019013213041c34a3795261f5c51b4b5f9516177c49584b48d6b0e5404c813b0165171604c86b500d604ba0a9c43d0b96332456d8d050b8a054c5494afb9d6e1e762dd879c94c3162c4e78710945f0f545af45db926a176a4d3c47d08e124a6173885c91a707e43b7417782ee161c5564133827604ca330c09d0cc1070e0e18a8e91630b041748a60913330ec45585e28f3b14ec469851914c610d218bc31115f60c5a336ca9710fe1e72335ccd319aa2a4444c866a825b0294336812c90df13044b7486b83c20144013482392522a62404c4f5056a2bd432144dd909221941bc413f952604fc169892705ce1f2c54c86d1144e273c3fe828b09b91f1631c87c48c93273c5bc45c1813e190a2dbca8b126a162c32443c387fa0f0a28ec86b10dd04de25282c5012604da23bc65309790fde1fb84f30a390c4e18980ad061d0f063e98b8485e309e45d142818a7a2a6a05bc0b7006104fe54e8a930e4611dc54c8a93144e1b443e585c10bae1edc404813f08362e5a09fc2f1176e2a4c3e58a990b82177c545849908ee11b428b850f0dee175c51387b710121b4423986910ad61ddc37a87eb05022a6c1e085f5027d0f0602c83c1153104fe54d805909320ff42f78a4d107a16dc09f86c288ef2a645498a2708ee10544118a9a88ef2a644e78a930e462a4c3e58a99144e1b443f58059145e126440888230b9e2ed43228477134e06fc45844779532204423b49a784f211cc0d989a6976f2a4c54c8a27153a2edc20a882315351f163f287c4976f2a4c5178a9d0c721f9439187bf176b14843f9480f9532203c4af431d863a0b14154831a97670ffc1fc80de87af0f5c1a78b5e976309dc2194b8b88462e2a5d7c74f03b52eb602a82c0975721cc5d34ba98c661552517ca9d145e105454d8a931532289c4114b2b911226041634a7b85ea2722517ca930f96298c54c86d1144e29ec17382d3124e273c3fe8a2e94f712642364a5584e618d2517c28b09b9286e17389270ac103ce079813894030adc50e4929944e208a47dc6db1435224e2ef85c090e323ec161407f83061cdc03f81d485e30bc454e48239532273c51745278a4e11c20a4caab0291204e28082b514a919ae0f582c483cf079c5534411906a1042178c2f105ce0b4c335473b813e25ea335c92715261f2c54c8a270da2273c145881309b90bc61fe805910e22c34549850d09322a6451386d10cd61bdc37a8473064e1a442b585cf16ba2a6c15a831b0e46224c17883c08cd72a4c391866b07fa0164438852114c62a4c3e58b870c8a1cec545827912521552335c8710a42147c5318a930c72280437b86f5064e29e4318854f0e5e208c33587be940318e443885210a3e298c54987cb16561e7c396872f0a9e037c53c86710f5121c6549850d10e2106c54c8a270da2273c2b548718a1a11de24c8a9308ee152c54d4477953211dc51386d11455131613984c489a318fc50043c19526289c49387cb0e4629ec45085d70a9e0f042688870974f250c31c8630974b2a2c2ef84e4974706241bb47458f961d125d0c8951683233456d4a4d953613d45264ac980b209cc564486f90de2aa22d5c5ab03fd1dfe3bf8b410f0126fe4df8eae973f190431f8b588d9b2a6436689b50ce52e762a787f6956b2ad436f43158e8e15aa055c0ab018e0c525cdc05706ed2e662788aa690d32a6c27a8868972f273c2b54aa389e22a8a458c8b10bdd2e565138b4a97271f2c48286889723249c2a7891a8853120c21448958bce225431043c1924e153c1e0483d953613d441e4a4b8276292a23bc9d308ed2e3e05580c706212e3605580c714912b261fe8ac89717126423649b993723aba5c4c3f307992ae667c8d0315722a4a595c6891656191239dc2350e752e1e3e68b858c561a225a2cb4515252e0e6968a469703047c21e8c3b1216309258dca4516352cc60ba86cf0ce91a1e54585870d0e1932313ca8b0c4e2cc20a4c1490589223e4478aa704ca04e25b9ca8b126a2dca5a8c5870c99112e5458c2508952d0e7468e291c661cc45a14a7596a229d25bfcdf90e311b0654986c10c261b4a5bec52115392dee348848316f3204442b4b6584a6091c5b2826096ef2a5410480cb046d2dd63a3840a96e709841934b71822e0b6451f4b6f81c61e1e68189de888717b43c3442b888610aa5b6c09902692dae1d889ae96d3345c56d8d0296cf1cf470e87331c6a266a5b2c5df151506460c88a9296c7176c3b0414b829631425b0ca4708a1) (q (ReplayFast.packedGroup 6 0x11b40e882e7158627a62c0880d0f6a216416381a90c51150e6268231046a30a46068c49045a02f462980b901a62a2c2a1892f188a223434c88cf0ef922364f48bf88a8702e40698a9b046208d4614822d017a089c2a1849b15162a642bd846d18220b9c4978c2f01921e8444684d515261ebc3a3880b0fb1150e118823518523034629822d0a862a4402c8bf898a72a6454d8235185202f405c80d3151624bc54889dd185e2a2c4978a5714ba159c25a8a9298a30b842a54c4d846208d46148a9d09f614a2625c7cd0f5d31263918a92987f27dc2a5425b8fca17e412d4b7596ea13522a8cc3f18522a6411a8231045a02f405c80d301961542623ca91187b01646214551951624bc61e8551188a311c3218c4915362a4402c8c42987b30f45494c49981a1f045494c478fe62a42622c7ab185e2a4417387f28aa31ec42a88c2e98872a440c18c41893a0dda61fcc3f151602e236bca8f0b16195a151ca9d09ee14a214bc2970545116e36b845a987f08d46148a9d046230fc27d8528987f2a645498c3d952e289c44e881114e930e60f28717151d3026161854f181130de02d818913c930d665581b3195930ce40682c69863127c219464f8c9e2cd43394c2f922e2d5c48a4c2d8da21c42561c92f158530ae2ba8a9c98532a74211842101a9309e34887d897bf2f7c50244ff8b1613fa610ca970982260a60fc5d904e930762ec82c698372a3c3db8aa7939e1b4447c41ed83da2a9a03dc5d30c9501e603d807903ad014654881e100a11b1654786f50d8930662e98452902f162c32846c791de33e4303843d112a2ae454988170d8d2bae1698a91093211b2514ca0b0a5a119c51445d58b0e163416385d515d52f8654b808b17c107360e682c6982f1b444844c1599f22a4c3008b8111692bee753873f15f52ce659c8656898b2a4402984c4965314842928a950c721efa31bc6371587153c48b45ef9536124420a85ee8c930cd4260838c8a5713d4295403785b600da0fdc78503f61df22dbca8b0fea1f5c2ef8b290b6d12562c1864887ef058c2a787a884d709ac24a83f68d97190c3f946798d9619e230bc5dd0c2d2706321846c806b030c01a8a0883af2a440eb8ac303b11d163918744808f2224023866a91d708043c3ca9319f21e1a34bca270f2223ac4e08696807700ec00183629827193c348847098231a4424d8474981f1a442374c0d8a0614a2605ca9319f22a92604c9d913e12a96687861315490e4627a8335072119de2478b0485d70bac0124093810a024c33b4c0785d617aa000ca9d16fa0002602c2c7000a1d3a000c62b151626bc104820700022a6c321854a98072d2442e47af95261764088434f88460d3a000ca9d0a421ebc3d98a990c7e19043158777151609b402c805517f22a4c5b58a0500012e365c6836e947b0ff415a8a3c96f3249c5bc4c0185c2152a5ffc13f07c22a3a5fec615058d2fee7468e350e622f245aa4bcb9c3a1cce71a873113fa1cf45e5873297f306244f24bd58a6e39025e8c2e1170d1ea637b87a896172a7458584d8977706240c3877c944713ec05182730b3604bc03182c48167051c0594909951e1edc32847d585ca2422323c935144627343ea86468ad7124c20a8474846708cc2b5824f0d112e66476813f151d2e1e19d8a2e96cb09cc02c81da96972a2c2528bbb05892cc62e9827496332c6442f4ae389d22e622cec4fb0b39012602482c0912f080c10286428fa71a2c548827900b20dda206c58b0fa6195211cc2530f9a08e21ebc40d19a60c244928cad19562b8c66a4339952e0ce444b40419516163402043c9951600fc1e442d185a20f5a0a4c68d0291170e5a58a9882a7170c0a9417782ea05da03fc07f15212c9e4938b649437065459844c5898a2a424f8c96112b5204e24e881293af0b8450d43c187822a52214cb8715290f86169842884a30f8412849678fd2259a316c62d153121b64368a988edb1db454b441f8936275a0c2c41f04060612294ca9d0a52134a227c44f152920c619f8bd48d6b0b9c5e84083816a020a05fc08b0d6902561a58209017e02523f6cb270f0904b613c812c8d6f27c454a42e385c620c202ac2e500a900263f680088d03003c35b436386c638ea21dc01d003219aa054c023003e19aa053c0a7015210ea33ec9230cf90c663408a96805b0c64016830e97ef38cc38d895097eb051c16249519d1a25425f9ca93120a2f1c30d4bf195161f4c0db4b9397262a525f7c2ed007525467148743112225425f6c2e7093211b25f5ca950f6e2e4a5f4c3b314252f9e1e983cf14250e9e286836a86c738f41d3836297cb2dc456046158c2a2a4a50ec2e11439014602884bc97c72a44136804c943b126450e46c5951e1b1447c4b3d87f2016431942a7852e0a9a58ccb1910b518562ec8614889f113c59e8448896b1f3432684b50b0e17643b04be1872a0dba5efc18906ed2f7604389a889bb127402c84dd14790bd617a847097b72a541d88bd981aa20e25ebc4230af52f56043830697a70ff40974bd1856e0c3a5e7c8490e461dba5e6ce350e6227f439e85c9085614642dd8bcb9d6e3a9c4cb8a0b179314dc7224011802e004424384fb0701274e4e98a98978f1d1c5574bc587fe0fd448b4bc38c86152a140c41505022a624adc80712b52926545892f0ff5117e232845f1491) (ReplayFast.packedGroup 6 0x2a3a36fc09900c604ba36ac6df0d821b524a4c92f0c5630ba256c3f90959024e04982c4909725f440d8b9e8cc320fc4258560880b09dc2028c30895b0164330435186a212b42b046098c12074a24bc85b10b214344a4401d803a1292219c497080210ca639c49708651b8637186e0968b0f545a24c71804600721e3c059078d16b651385ac934b250c2b0401f9516008400f84a5134921be54b833510dd31be7148890934f269c54e4c6d8c8a2cbc2a24c6b880e0f9a48cc91915392f5670a8a970dc62f52634c41b0af5319e545858b0419271e39187e50ee111567578eb1138e11540238a8f185322145484a1d943a01641e382af0c79302e5488a1312ad27b64f68a9c96732ce454a4013802e003c0098a9d0aea30a255ecabd1bae1b5259cc13f152124e65488059093a24e2261ca9b0562130a32dcb390cb52efe40382c294733a34748874114c628e25b6c17917112d3654585d909c9283602c850693f3008c00f801b09262efa452ca950c5627e2434ca0d10d11d7e545862b0ebd0a66452829895f72a643648798958b126409f8bd708d62a5a55cca8f02ce058c4e7858312112a961fc80d306760f320a8c36b06e204540a849e5952201644f245b195261f5c2d849e785a6152a4d3c415054525466eb870b0e1e2b14231401d803a0aa432442a195323a342b2899715f5064e0c982a0891312244d348f9835e11c2019c2c10c8600cc50440ad943a0b841fc8059015a146a45ac2af11691ac61c486b1014a140c3be48b585be0c3a0d3c1a716c917fe5cb8ade882f2a3c27788f886d31fac3b0423584e609b4552422d89b22c3426541d78a562c345b64179952608d46338a91093215ec20b8a9b18ce2d3411a8a99181e2a444ee8c6b046231a449787cd045a02f41b4850d101a17fc54e89e70f5e127c19a84e312a20b1c001880b01ce03bc2bb8371098207a40bc81d6902f1d1c4f34369882e2a6c6338b4d152208d44ee8c6b046231a44978dc319820f5c0058369174234243778a990fee22d468284ed0e12319c20b82851c5208c411a8eeb102e2ae46058a471d7e205472688e498d708d4118892f0f9a2a645a3881103a228ac43686c9064e20ac3d781c698d32a6454b889d168e204443d81d116e92d3654580b891cb38546eb87db0e16378c29888e51d1a2d322a8c5511545319e54e842108460352551c4fb18cd127e24f8aa298cf0cd44794c3d8aa22a425a6ca971c2a14dc5a64417892230f420b8235187a005c00a89c0987b08b45488c3d01a9319640d869e97df2fbc1b14c63866a0b041d88bdc8e171c2c6eb8de2940f13d45034c6199f22e5a62dc93f179d312602c8499061d038e549835701c622d45488c4918b6315e62b87d518ba00545894c5f866a27b444e4c5d89322702008c3fd01460abc00845cd887a173262dc52515d22e02241c4830ad5286e3e685df144e286a07fc0ff063d316627a81190d61315e007801716250386070874e87b718ac56e402980521d5a1d5ca9701160eac1ed83708d37140c34d491192220e72608cc11152d24e6548818712713126624835701c622d421e8c2300aa2a3a62acb1b13b1314e54b83271139313654c880d1366193a624c42106ae2c4a2b3c56709692c4e1d88b130eae1e1a622ccc915b523ae56f8a4711d634e2327c64f15312a964ef8b1281c72a4c67c8ab901c62a941008d388947147c2514b4585c21eea49bc9371526289c5a246af91020d0c35748d991b22a2a620c41b114528ae5158a9898532a7428f87570945152654b88730a9120f654d849d1079307e68d8d3098232a7427a833509ad2fe6173854696eb2a6433685c296af15d43f940479302011a581c57510292b0e0e8877694b724ac4f4c5df0ca925465ba87231525233e52b8646915f140c579470d9c66254215cc2b9093514ae24c82d311d9032606780c9019615d454e44378836062421b8698848b1d541c24069952e130416280691305089e2958a9c8193032454841f3953a13d429440c9846a2774118823513ce2a7440a8245152e249c11680bd044e037c06487b114b60d34269813f03e62a3a122c81506d2172c184800b153208d41188245151e32ac44a8d090dde3afc3f9813f05a638546e18a9319f21f2c3688b971a061c2454e8eeb13ce14a440b89df148e118c391828509ea1d1c29b8e4d1c523a3454c82350fd6228451f870d0a621c6c4fe8b07141639147198a6b1bf2375c6f14245846a08c44678a9d13ce14a4549872303e72a4c27a8a9b0a061d1c40a8a99046a08b405e822713ba2db460789e90f561e8452b8a5d0f8222bc561892f019202e440587d9058e203414581d1163209140f9814e95872a2c05c49e9817a245c4978a8b0171233e11a8231102f2a744518b030a510d062818189043a0d022a8c17d03ba075a285c87f0a15126e3e68c1e850b126c54b80b9151624ac439855118522a6411a846f0d220a141188c29046a2d1a142c285102e1ff44ee8a90902f2ffc548469b831208744b6460b98822a4224dc49b046208d46148a9d09ea14a22a1c817151d126e54c8543046a08c46148c4d181a31242a8822d017a02e40698a8b111a126c4978c4489372a6c4b1877d03f617dc3bb8bf9125e2b0c237869116ae233c34d849b0af611b40e882e713d2182a5fcc49915212b0e23786910af6))) (q (q (ReplayFast.packedGroup 6 0x1fe3df81fb12d62a44660835712ae2a3c65688851646214c0ee81e303c22b4c377807f06c62a4c67c84ed0a0a252430987c1046a2b4456f8a8b184a28fc3858dcb0da622ac298898b156e103c5908e1d17aa1c7471a8bc901b214b423384590dd211846eb845c86930b9c1a442a7854e311c321434993ee2ecc4f6887309ea2432153c1f50eee0b244b0896302362a742908a9512fa145c292850f08362a4402c87370582153c3328a9105620164248841700a211cc3c3847d035e077c0d58383067a0a9c62c82c5129230bc545893106910e0e1c18a968ccb1664549438397660c3a1a4c08b0c0507d602f81f512c2258c08d8a9d0a422a544be8525014a18c41ff88d709ea0ad41c1866d152505460a88491153a106c1a4852508d90d2602f866f0cca046c0528a9d12c6258431881f50c6e2d4c1a48a9682a3054454a805f0cde029454e84f507fa0ad435b8a9d09ea02942fc83828d6f2a5c4eb89ed10e60e021a4c5f9061b13d41fe82b5070501fe15a84f5066a0e0c1c283fb061a01fc08c4151953a2d7420d852102a217cc02f41518eee0b240a884f50d6e2a7429083350692121c54b83b1168e11d434888110d7e1a0454846b792320b7c4108a9082370b8408d45e58bba07f449385ac8b332a3c4e78a86847b1434515415189262a4208dca9d0a3e106c4108a90821f1ab454987470da225c202fc05f147a2a4202fc939133a266411e8a95021e1cac3be8a9104f21f942f285990c86017c02e83c4821f25844b1823d152a25f416f82e505c20b9c35b8a8f146e2a743d885250a2e28b413c87e5084e16f40288a910f0e190c404805903be078c61789491262249c5458a97010e2684383846b021e04dc08d8150945b24e455d8a9282a32e3c0a847b19272106c3d882e5084e122a3d8cabb152508f620d823d153a0b9416f83b10a4207ca11ec96112c624e435b8a8f0f62106c54e8521181e0b9416f83b1133a26645498a9710221ce45138b7504f22c9c11e47b1953a0b9416f83b10a4226744cc841b12fa1ec45168a9d187e27b41134a2d83e62a5a3d8c7ab0f621df235bca93127228dc54e899d1332258c4b0841b0e7209e45168ac5152a25f43e585e50b321e1c0d9847514b2149432186b705961eda562c52108da11bc17282df03720ec411e8179048128b64ce893913321ce413c86d1158a28b454b8a37153a106c290846d05ca0b7c1d881f2958b2a543e58a9100b21cdc51e864305962b12516cb39153a14843688a37083613d423682e505be0ec426d8747139e28b2595c2b507fa164256ac5e50f7d2b1655c8776914b121c34245918c861644160467f8f6e22921cdc18308722b5416042299522255c605839907361d3a107c20f045219fa552c51f0a4a037a543c58317010f1602c83c4950b2044493885e946f124c54847959526177c5138a368e2726d4389879494eb162c49788588e4b124c5d745ff9a2e2e0a1acc05f0e490206548808105a62a74531852b09322a3c6558a99124a1b444e78359023e30ec2ff8081153a298c2fa82d309322e6454b88310aea11b22ffccc10a8e15ec6648a9b08362b6c4e383bb1655047e08f862119822c8a1acc08114c614ac655892506b234e44298cf90bfd0306060857494d329a454b4a6b8bce2b4c6148caa94d320445138a75113917fe37685fe948f214442986ef18ee31ea2eac5d5151d15462a88a90941b258c5ef442f98f210ba4fccdfb14d5277e6fd8a848e3337ec38c47db9bf22a12385c7db0e15262e3ed8de488c7118c38548ef88c6379244acd2f148d0f5e1eb8d0691270f5c684400b87ae002a184c3091a0d214e1848d0890a30c24005460191de1802303c8ef0c0d179e4778d04887b10f42f345cb887a172a08fc11f0bcd12d625a8a8a8d632a1c358484f8a462a923a2c74515291f3e4498a928b5b16b454b47a193162a423c3ca0d1521128e2518a9c87b70f6c54a433186622d1224dc49b15150fde51287ce85ab0d0c54e403585aa00d20b2c16507ed116e19b8bdc85b7033c16d8024845b2a7427d8205069608b220bc9f915210a6614c8a8a86d708b454e42eb92c6116a068c0d105d50d66548808106b232ac492830900162a3c3d087b514c62a742fa8cf91a0e1bbc54c86d1139e150c3288c25109e10f444a8d03172e11445b088eb13be2b1454c89cf0da22a742588a9b104628ac54b87471062285a1acca9103ae2a72040ca910102075c54e42ff90a62144328408185fe309421e85cb061232ac44a8c75151e0d645488a9d010210f42e58309195622546848cf9172d02065b085210bea1e1c575813f158a15d40408a9686b30bfc612843d174234e417f8c25087a172c1848c751a1229a456f8cf9172d0bfe54e8b9f18fe05e454882d3151e148409f8499152e0f7c236841b0842108c54c86d1082e11c417c82ff14120b3c24382cb010e1edc1ac836a98ff2a740eb8a9098fb27645d34c179066221c4f84b9f9a722e7c4858c3b023e172c1848c751a1229a456f8cf9172d2e7e4858c3b023e2e825c0ca8f0f96305a441cd3919820f5c6878b9f170229a45d088828bff1bbc2ff4c7b95be29a22ffc5ff14d1220e4418ade98f3047c2e54c779a1e184c60f4c758016342437748839a12346c4414c31987622ac2174b9f9a1e002c37886ef0c2633ec683465b8cb6) (ReplayFast.packedGroup 6 0x2e3c031874e806f1f3402d842308420d1426380d5006e0ec45ad4857953a016c214852117da2a5c31582790a0e0f843aa86ab125e143460788568d571f3432583530e8e1aaa486cd3b02f234e2222ca9b09ea107422243d186760f4459648e78286296a46fcb2111be27e246bc99b0f39230e69c8a91151e22141ab8ad3182a0e62325c37312de0db454584c712761f3432548a59b86178455b89f9179512462488b2a90371f3459843bf85ce0ffc1df891289af13a427084d68f6331dc67d8b968f1b1264236478385c2253a3c0c2e117151dfe3e689e88efb312c54947758586276440d87748ee72454173854a8ecf24bc13a82990b0227642e98b588e8309e41e28a9089cf2a644b0869c85731d1c5138c10801f003c3ab816884730ae4545404f9516131c027823909cd1b8613c87e5046d0cde3708bd48667060c19b83328e3311cc58684708e2f04fc1718a8e8e1b0b9c17089168e0f1274158456d952a02e42b646e99c2a38a42f08ab713f21c3235bc74716151a163c182f10f0110be455842f055a2b7c5c188eb1a72345c4d78cab0bcd19fe33287188a030ad428083fd14dd19e64fc86659bae377a310c035058115be15483168a87153c40082c289b713ec1a18386896727b411344958ec20b1c38b867888c31e0c178877e889f1b4454c4449951e273c2a1443d882a124c3c7878d17da15ac2bd8691125e0de442c885f0b0e30ca208c43d0c4233042e643a38f260d121ccc39915250e7e6e58ad116210e663098a6c87031d1c26c4349953220344af433d87f20c665488b3d129d0aee260836e85632a4402c826d00e90ab656d88cd023d0a5622c874084532b44466860683fb09cc49941f58c8628f20ccc2b514f905464fb8a3c82371d3c156874f07320e7c50940db92ae08a41d1874e80bf2a440f48956805f036c14a80db152e07d416988110236249c173802f02a2124402f80a5153a258c20d8163092a2a3c0fe80db152e07d417382d30236058c408802f00be258c43981990836303a0cccb7903322e4445f8319152507f627a83fd056a0e0423a8c0f13da2dec42f819906922e4415d828f03fe252c29785fd03fa07dc2b742958eee19b454941f588361244017846c81b700bc248841b08da036c02f8a9d014a0c342fb877705920b7c1d881f481b72a7402f80a5061a036c439802f152a152c46b89d681b7036c0fa423d952209b44f241f5805e106c0f940db95262a7401789e701b608f403f8151187631e467c830918ee017c54e80a5061a17dc4b1811b0a9e370c06d872b0eee0b24017899d133225842a582df07622a5469c897d15be104465680e31b96262c2248a8b184a22ac0fa423d80be2a74052830d0bee1ddc164896108362a3c2cc86d1139e2a541d882df05620cf411e829488932a5449789490b02297452b84490f4a2a443c2856b06f21a4442c4449952a1f342a28a910ece15ac2d98977116d07d670a807f1a1e054461d8c7910a2184c3788dc3061231dc3848d3915be118c298811b152a393475f8eeb0c0e07d43698ab70bc238744fc8bd50dc638d42968e470e62282c23384591471104654a86d10f961edc2a287670b6507d669c86131a1e2bf206dce1500be01fc54e80a5061a17dc3bb82c91a1e00bc0a88c3b18f2046c7268ebf1dd625d44b98e8d03ea25cc4ba872b00be2a74052830d0bee1ddc164896312c2112417382df05a60ec42088a93152a160c491892d144225943e5897d0f6e216c52e854501b630b2224c41b005e208454841f5951e32b407189e70a96047c6e181d105be214c6e58a8b184a0ec45498cf918ee22ac54a8d390c26291c56f860708c6262c3698531156e178470e89f91c6a2f243988a0b0882265c51c852d15fa2f5206dc2b304fa2aa203fc07f153a13dc017805f0836232c461854b112e07cc26d87470ed901fe54e805f014a0c3434289ed083600bc03f877705922474452407f839e152c44b8b47022500be49c81f50eee25844b1811b153a148454a897d00be029403f82a7005e2a7403f82a703ea1ddc4b089630236148454a897d0a4a21cc474402f952e113c0178723152500be19f82a70a4a14843df868b08922a3c129819f082e30bc498892f151602d40438707005e036c5a5445d8a9e2522227c33f0a422a544be8525014a09e43b98a91089e2594549444f951e1e1c2a78949185e2a2c49880b5010e1c1c5de80db8966036a153c4f5056a2bd203fc1f50eee25844b1811b153a148454a897d0a4a017c052845d054e09e40fa877712c2258c54e8521152a25f4292805f014a0c3403f819f089e2a4a03fc07f054e09e44b0896302362a742908a9512fa14940a88c3b1dd6106c2308723152511866178d0f1a722a5463c88510922393475f87bf152233041ab8a8f195a2214591885311ce3a3456986ef1b8613b42828949124e2b7c5458c251c2a118c455853102a61b046e58ab70bc2262c70e89f91c6a2f243988a0b0882265c51c852d17aa22146878a9319f2184c207445d952e11740fa877712c2258c08d8a9d0a422a544be852510e623a222ec4f507fa0ad41c089ed11d10e0e33f8a9480ff0a9c13c8d0f12c2258c08d8a9d0a422a544be8d390a4a143c0a88c3b18f221442488e4d00be029475f8eeb133a266417382d30c86370c1a48a971c2a01fc54a87231525)) (q (ReplayFast.packedGroup 6 0x3a63e6819d0b021aac21440e58c561f342c586ab17d5031e495862b0f9a239c3af40b1834606843bf4037813225ec01b812e815709e404c897b080600de0a38b5e80572a5c0158335153900ae13c803700560edc1dc83bd0fca0c62015c0c7006e09e402d802b05ce20d43d0818907862a6c05580b114c61e945f6841b153228144f087748163016c17383c3153612644e482790f42062441a893b15320fdc05887e90fc219c460c8ba70eee231c45d88c90d3226c428e8b1681632a6402d82e707862a6c24c8835127618ac13c87cd01fe0ff40308c490aaa1ad41bf82d90c6604bc3b08285028e10a4326881b0ece210c41f8777045e19ca055c05b05ce0f0c24c89c901d2077c0f18a9d0fca09e402d87a1031220d4173829d07fa106c2aa855f0dbe1204571402b8fca1f343158a97006e031c0558a6302aa1eac69c80b1127609e402d80ff022200ac072810301d204bc1bf831680571f34315806115361e9452b8a5d04f2016c1fe802b13c22a6435283cb0f4212642d4818913b6056435289e1148a232c4ec84610b0220a4406885682b3246c4f888d10586107c14f858105562162088cdc31982002c4428c3b18f2332456d88930dde141402d827901fe308c75f8eeb153a39340f181dd03c22a5c29b8e151c5204440ad815d02c203940a58a230bc631dc5698adf1666118c6e58531131619e438d8e331c8a064a088ce291b8633040058885187631e46648adb11261bbc282805b04f203fc6118ebf1dd62a747268a970eaa07740f083fd144631dc56f811102b21264237847111ca108c3218b33013e2b4c1c485e3055223143a7429d85ce09e402d859707fa16a42aa86b513b61b7c28186990d260a9415e841e845b2a74116857514a90a464f1849a80571e945318a9d0eaa18ac13c87cd00b6028c27d838d18e62a6415b8a5f045a2954615802b0aaa12645558a0d0ecd064e7468b5482af1b445304155953a24ec13c805b12262a643a387e50f5e228407f870300c23012055c0c7006e24ec315827900b6245c33880ab01d20fbc3a783ff00b615ba055c0c700b618ac01b893b122e0ffc617867104f204440ac815702aa031c0f0805b0c5600dc49d891707fe2a7461781dd0ce2288c3e6827901fe018454b8a0701621d5414887a1093211bc45a80ab08460a740c9818a852319c43e6836d0c96131c0cb82750812169c4a6829082232a5c54e875503be078c57186df07160aa43a740b1952e031c01b893b0c561f3417782f707b20f740ef81e3153a2b8c0588a630a8e2a7454b875503ba078413c81110866297a088ca991536308432586ad098e068420d834502221d843b48765082502c60ef81e3153a2b8c54b875503ba078413c805b185e245c1ff867107161b7c3a780b106e6145c5098a5f15320dc4610437383be078c54e8ae3152e1d540ee81e118e62a645098a5f18420dc626784c7074503fe07780fe81eb262c45240c784f2016c283406183462d4201bca9704f21f3402d8a9d125e00dc2428755153201843a387e508161854381874f000a0b1c0d4858701ea0dc44bc850d018e217417385088397106c60740678faa1d62030c05b04f212143f287a1152e1d541b9836f04f2072c1fe8b8f0e9e01840338bd29297106c5f6493393c21dd2489ca9d09ea1054356448584f2016c2834037806e298c2954037953a12643e6827900b612f454c8037034212143a389130e9e00142058bfc92272a5c242827900b612f43f2870389c6077c0f183ef14be2b8c28b84328b8b11b426ec41b182512163e6862b04f2016c25e8a970eaa24bc1b78373090a1d3c055cb8f01560ffc3864485898e09e402d8be100c2019c13a865d17a50fbe04c814507de04ba209c699056e29f201bc037153908ce3f3837880c70ad41fe84dc806f00dc54b862b0f9a018c0eb8413125e03d43a38a990b8a1d541b8850d122606743d384850bb2174c3a68703125e2a641fb862b0f9a124c20a83290a3e11744a4823305ce2eda381c7031535244e4978a9907ee1f3421485210d56174c194885715350ca63f3843c80c700dc54b862b0f9a016c0eb892f01ea104c3a384e309c22a642e2875506e21434031819d0f4e244c13c84f506522f02489ca9b090a17642e9874d0e05018e2e281dd03c224bc54c83f70c561f3421486ab0ba6018c42b8a9a8e071ddc5158a1f0d221d840d4885d05ce12642af8b0d08e112160ce8a99090a195438186c90346197437c84090dfb16a437e48578fce1a941bc854f10b91aae497862b04f2016c26486550cba050c05c831e8b8b09e402d850688271f3407a8a9704f2016c1b787550a0d0ca64858412806f2a7401b83290f9a03d454c8a970c5609e402d85070eaa1aac1b7850d0e8e17143e68521068a174c2d986c908ba0b845b645c58b8a10a2194c1d7153900de3e68329006e2a5c31588570eaa1aac28685c51531215e13c805b0a0d03d6497862b04f2016c26384c90caa039c07a865d063d1716497819d068a131c2e9836f0e8e16c42d9822f0df2153c37d885d080e06a41f244138b8a10041f78a128653075c54e40638a42281c5fc8bc4806f2a7442b806310ae10a401b8a9880c724bc20d8a970c5609e43e6805b161a2a641a284c70ba630dc24c8507093e28143aa854f0d560dbc28684af14be217419483ed0826) (ReplayFast.packedGroup 6 0x224714890d148e2b7c77580671c9a23945998cf91a05022661d8c791956047c4298c770f9a2a646608b23151e273c36886d707fa24bc54d8c4d051620a43b780a5109a22e41e28d390d1602245238adf1dd6039c61c82c70bb21a8c20640e784ee2a6c3b780a51c52126454b833519a607545698189046a1e1447285031c9a0e1417083d1121e27fc1c989c914ea0f4c37240678f0218f2027c6d10f9a106c3bb8c6908da174c17387f7050625d433a4031952e0cd4018841b00cd00c654b849900b61f340188027066a04bc49780ff0eaa14ac54c804f149205dc1a480e701de174c1a982e70a9e0dbc2868a7f0d920c52027ca97006205e401587cd1536126454c892f066a04bc02d8545004e03fc0e084fb056e084c1c04031825e2a5c24c802b15362a6419a87cd00b624bc027868b0a8a009c07f81c1006213ec24c8747070208b444b88f9141100c6018841b00cd00c6295849900b6009c4978a9906d213ec19a82e717da11c453f8421035e00c43ab857507021ae4343840286d30d2415b406780ce0b7c3c6434987162d241ec42b7833a2a641f284070df61be43648369143d070624c83b90a560e8c237847108460b9c32182cb02ad03fe54c8a9b0f9a2a3c2c589cf0da21b5c13e8c39029220344d98c4d01fe173a0a4c7cd0291013e54b8335125e126454d8a9909f61f341008c4107020adc3a586870fc6100c3b08691139e2d246078a7f0d3a229c211864305120b1c2b48005010a013c3a7858d03810ade54c87cd151e162c4e786d106920e9c13e8149983a2ab2097ca97093200ac54d8a9909f60cd43e6805b078e2b2405183fd04e605e40978c71125e31b445a868b00c206740338a5d077a0f2c013863500ea0ddc20d84070b5200f450e86490292062437d89db15460adc4e1864d0a261a6437c841f1192235436489cb0cc219ca224c66918b510ce52287c0882710843c64403989a12a42ec87d88473063c11c43ef9642237c54f832514da011c5b443dd9066221c4ad43d9835228421dbca99125e0e2c163880d158631321c5c1a9159907fe54d8a450e4600ac3e0881d1a1e2a643e6838b076e221424c8eeb153a15947468ebf125e18ac7268e9d0f1a29fc20d8421189a0b1c0d4858700c221642f5854f16d614f458d8d39195a30ec6608357124a2c8c4298a4715a631dc68b81fe87870804142874a877b295c52e892f0c56159a0d3c181034e19ea0abc7cd03de1edc0ab43b980b6079401343b7951e273c1d043a990622eb21d3c17502f61f621d1c05b0366009a1d0c92f151e306c362880717390e2e24c8a9d03ae15ec60d841b02e2059c403883318c90bbe41482ee8713297c50984eb09b10dfe07486d286e733e4681424d845e128433a40c9944e016c63680c904ce08041208a0d049a0b0c0cb88d886e317cc3b7436d84ce0a14120433d8a060e02145ca8f11f61c8c54c8a4513c21f0440e828b058e1d84401864e86532ee4162431f88ce0a52015c72300550c6631e84ad0581064619781910ced0bde170878c85df16d416342d9953220445ca41cb925e18ac54c80b11022289c439882b0956229c0e5886c857f1ebc15ec7470fb10ace37a845c8557193c3a383a6837b2b6435e8a9f03790a96170833c853f02f41428688853b2bbc46f428f9b9605820f6ce3b1c7a2fbc1da83ad03d90a363bb869885172a3c3db887084fb06940d08656846712645cc41ff9b86375c67c8e15152e2b4444a895114ee14c41cc8dcb114a184c36941bd83a61b020c9c53f03c2281a0a3c099028e04ba0b0c98b0cf1057649a877e80f7162c03d8bea82b730ec627812f0d82026433541598fb604420aac73d11ad03a667c8ad0805703a40158a8f0c56055432e892f106610342e98c1b1531055607482e700562a3c315827900b624bc41983fd02aa1f343d280e5153105560aa83fd0a8215542e9809907422f4a0aac1791751044654b8e15179503a654e87e5005603a43e687a5153203960728a8e82071f3467c87af1a0628fc5998ae681ff106c5e340e980562a3c31587cd00b62a64368892f0b16273c55c84490cae1e9c0d281030222147c6178917057e03a407f8860822309f4315892f178a2a641fb89cf0b161b443e680eb15361f9c07f8a2b10c22884159851d1552146c147870c82071fdc07fc6d1100e20342a088290ba61a82075c4150bd103a60d4828f0b561022072c6d1089100ae31582790f9a016c015892b01ca0b9c41a883307862a6c54c8a27102200dc32e86670efe0ea442185c281cb1f940728a9d14ba298c315802b125602c42ef827900b603a447f8a9901d6283c204828d1182169c4a681fe806f0ff401b894e81d3039454e8a630c5600ac49585df04f21f3402d8a9901d603fc5138a9d0f4a295c53185df0f9a0c9c3648763065203a207fc91b07ea033407f8421084615d431788b10eb62aca07fc78118b903ae54c8811144e177c3e685810c4e22dc063856b063e2a6c07680eb104606f4144861a81d31a9454d40e58056177c07480e50ce22994193832f1531039654e862b005624ac2ef80e9178a09e43e6805b01ca03fc54c832f064d03fe48f80ab0f0503960eb862b005624ac05885df01d22f143e6805b0c4a245448b89ab10f602ac0728a99144e204432386c90cea1d8c002828b04661d3c348860d126d))))) (q (q (q (ReplayFast.packedGroup 6 0x2a6421e87ed031208f2063c545033a0f9420386fb018e0b0c37c81ef153104be41e8808819321cc58240c784921fb421e8a98816300c427b8415012a0ad44bf40958e4600c404a84150c5624ac058802b0ad61a4454c8811005e289c32787d9132226344db881303f5025654b833500621f3407585470ad624bc173869107162a6401782bf122501be0378680806318ac015803114c62b742908a9c80632a74018849901922a6c06389c7126a02c454c8811144e1d8404a82e109ba0bda04aca9b0192031c4e38031126a02c409f8a8f00561c8c54c8a1b058e00143b080ed0a5612642ef87cd0a16233c2a783b70d22272c6078a7f025e106c2118425123605dc321828916e606740e18c6d012a1d3a063ca9d07fa1c8c018893501622a6c01587cd00b604fc24c8a8f116a14ac54c8a2714361df406381630d660f9c05284070df605c4636817914a1031e54c83fd00b60b1c3b080ed0a9e0edc6078a7f0836108c17282c102ee065c31380c70d8505de193854282bb377c0718dca820f15d4174875a81db2a644b18afa819300c401580c901da2df453187cd0f3e1a2c0ce872d0e5e153c4d540ed8a3e2a72064c031126a177c54d87cd00b604fc24c8177159203241f982e105ee29fc1898a99083631344088a27114e2ab42ea80ed020e2e241a18a9c819305dc56480310932177c54d802b0f9a2a640e0816302ce06740cb815d153a197c39180c8838300c409f8a8f09320ee449a80b1153600ac0e58a99119e289c40887cd0e5a1cbc482854f064e1ddc40089ab1056229c31682c714ba07020e5ca9d006204fc547817703462a6449a80b100561f342a283e5080e1bec19786f883831eb431141a384ce091c0bc8201048105de01889350c76189c24c80b10bbe2a6c3e681770f2e197c32c86b31532204451387610eee304c57d8b7313ad05de0188177126a18ec09f8a8f0f9a016c1fe82731556141c01b891d0e9e190c54e82a914e505c654c817112c61be20bbc03103962a6a0b8ca99033a10243b08407143e1bec36486f8806300c454e415980b606240ea410387aa03141708b8881cf3bac08840898e460222049c58f058502263c788d30935019e0d788b080c315341cc40318e4618ac01587cd0062298c290868a806300ac24c8a9b0f9a24bc01880671532022429580e700c2106c4b18b5d0f1a303c173838b012624bc54b83351536271c54c8c0f00561264044852b0f1a0b9c1c582df0faa1f341d88919102e140c4508af3076e203416583410d7e19ec62e40938a8a067437c86fd07c90186018806701ce00ac54d8499125e02242958a990f9a01844e58b49139a303c53f842305ce0b843218349059604bc48d8093033a0f9462a85a5080e168c37d833902e21be2049c54502f22a6c4e38a97066a08240818005012501860188d0f0c26019c0738cad124a2144378802b1536126449789c7011214ac6e18a990aca3a3475f8dd71d3a1f340778175149205dc1a48a3f06ae174c173854f10a6104c5c58b1b00c2031448683731c9a3bac572406180622a6c033892f00561264044852b1a1e184c0738cad124a21443788dc306ae214c63b870900c1024e1048a97066a2f8c1588092825f25142244103858e2bcc19e88a681df2a6c6268d0f0c2632b449288510de2375c54b83350a6e385407f8829058e2bcc77580e30ede10cc2818dcb014a38a41c28ddf06ae0e544298c610d761c24475870f15b20a3c2988bf681cf00ac54d8499125e2a5c19a89c7011214ac54c87cd00b6162c4e780e70da214f42a28a6101de0794283822b01fe106c5f688170506228417740ff8fb23134457838081132a644e387cd151e03942c589cf0da2067413e8761009e19cc626880710520dc460d40679d7e00c43098d0f125e00ac24c8dd71c2a3a7454d87cd00b630ec1fe8c79116a21443788a991d1a159404488850a56370c07f8179121a019c2a285051c9a06747758cc10b2e33242038adb0df6214c63b8adf12a214c40738cad0df22c8c1668ad313422ccc6118dcb051e23946ef81111c5210cc0de40ff811214ac6e18a9b0062016c54c85651d1a343c3098c3b18f2214437883fd1d7e375c54b85371c2a3a7407f8cad023e214c63b870900c204bc0ca880d13662a7c3878531034638546878613187631e442886f110a631dc3848dd70e1e14c41fe8ebf0932303c53f842305c2190c726809f109a34e456f81031dd629dc0ac41a383a2193c775841b0eee0bdc5f689e11c9a2c6471488670e360c5c4fe8b07141639147198b2114ee2b7c4758d390a520dec426412f8062016c04480ff15320ff454d802b0f9a20a43b780a5109a15140ce83e70b4a101c29786fb0df205bc12487ed0f5e17f2073c19d1532162c4e7853d0e0203bc36c804f189a039a030c52b1532126402d83fd116a3afc4978a97066a1f340d1858700c20d2432a82e70ba62e2c45485bf1c9a07fc77580e311d638a447240ff8a562a6402d892f153600ac2c589cf0a7a03bc07f8c4d12960a0a07fc92f0f9a03fc1fe849904da21343198ac5013e108c321894e81ff039c2a287010db103be0d18349081a174c2a740e790520b1c3b785d903f21032044c03100b62a6424c83fd116a30ec63c8ebf125e00ac54d87cd151e32ac072858b139e1b4408f819d04fa214c63b804f0516) (q (ReplayFast.packedGroup 6 0x172c61d8a8b18620ab44298c7710a21bbc00988eb08a2184c68788ab1d7e1cac19182d30bea0c7c119852b17ae0b4454b8e15151e32ac2358e8d1c9a33e41ef87cb0da2179c300860716221c2c29883a31a721b4c6608dcd02c203ac54d8e9d0aca3bac0888ad906aa10ec05489cf04b62f84437829b0cd50e8e1048b56825b10cc096832a873f2a5c5098a5f0e9e022c1d9836e873b248c5e74399925a0fda1c5c8c50d750e26052834886e73bac637852d08b228e21b8ccf907490da64298c6111d5056612b88f703c205641a0435b9d5e3ac44df88f7138a1a3a1a6c531051e1c744fe8b6686930cd4260838486831e3c221433d94163bac567433995360a9c41e81f4824b05fc392411d8a7e049408e432f89861d5a193ce4d07c508ce1698232864b2b4c66085e2863f14ac24c82d3151e1f2c3688a7f04f90c5e6128cc10b990c5629b8ebf1dd62442189c5f506b50a1e24c8a8f0da21f2c4e387230fca29142fc853d0ec22bcc3b7857b139e106c143864f0ea2200c2298ac712110bbe7268bfa83b7124c0ed42d589ea2a6a10ac21712f503162968bc914160c7a009c0c5002607ee24c813f151e073e4088927057d068e4088a27181e21b410a40ff90e612644a189d70b89004e54580ff018a04fc54781a31a7212641dc8cad1bae249c4088a2703f63a7454d8c2500b6184c36c8eeb002607ec54d80ff018a126409f8a8f07721b644938a27151621cc0e785350a52108421183a8802738a41778e13062a13ec24c84a305aa004c1708312862b393418a84fb124e2044513805b0fe222cc440821707090c5674685630b96104442988850aca214451f8ebf0a56370c660839d0b9a2b4a10ac92710220d345ff8bed181e0852189c41b020e304c050876111660e12177c13f151e016c120420f866a1c5c1ea80c081ff03144088a2703f62a6c5458499027e2a3c49382bf041e03140fd8a9b15160cd409f8a8f049204fc60781f7032e0f242c9840707ce1c9c3bb80fe841f19b4174841b0842108c453820f0ec20b1c6138c130d3a001417286430512121c0e1874f0105083e3918811144e17944e3820f0ede2eb44d0809f0e810ba64088499027e2a3c49382bf144e303c0fb819707921ddc2c9840707ce271c3ec42bf8352068415f852b10a90926211842104910afe295892914fd0ade4088a271536016c14584ab124e1522145c4330db209e40f2850683ef2ffc5f68c0f16f103160fb8a8f0f96273c368827d1572031454b81fb15360cd427d83811456201c482828b0836031a145c4fb0a51031e1c080c6848b2a3c3e5865318721b3437a865713b21982120c53309c6126419a802710d6077455183ed07f60e2210cc027042e09120d3c475034e27020fbca8b018a2a5c0e785290842108c1d441cf8932016c10c40c58932031209dc7cb139e30b207ac6d301e903163918a9703f62a6c545805b066a04ec54b81cf0a6e38a46eb8c250b9621443098d0f0de203147268e1503f62214120817502e628fc6608ebf0a5633247468dc315b6214c63b87090e1e14c438d89fd051629dc5908e33056d04ee54787cb139e1b4413e82bf083610842118c4d01fe20a41fe887d1342164432182c102760aa42aa804b058a09e4176876f058e07dc1a242bf8e460cd412d84d4856f39145058b071dd50a2e5458adf1a7226ba120ca9703f62a2c120828b0842108c124428b952e0cd454d86d1139e1f2c391825b09a9090654b8a8b048210842118248848330942e58cad0822214c63b88850c26343c0628e4d03f62a2c1f08241039e32b439180c51c9a07ec54d85651d3a271c3f28c250b9621443098d0f0de210444298c7707c2370c3848a971bae2a2c77585291d1a140c75f87c119f228fc68184191a7226ba120cc3b115626bc2178240849321f45d641cf8e462a5c0fd8a9b039e09242118421152e2a2c43e8bac839f2a3c3e589cf0da214f413e8ab913b2212c19a81ce84c71c8c2f8878f08c1073e522825b09aa106c1ee8c4d0eea024c16389d5039e0caa12dc747145622843f58c328493221406281fb1536184c6878e4d0aca3a7461285cb15160f8412483e11b8622146eb8e150e46291412d89c7147e172c42886131a1e1bc46608cc915b6214c63b87090e1e14c402d85f917463bac7268e8d19f2340c68b8b8314ee2c8475f8475022206cc56c8cad1bbe17341cf4249987630c445589af15b6214c63b842f048338542e58d39148e25442988dd71b8629dc7758613152e2a6c2b28e9d1d1a33e46818b331b9608d43698ebf114908d66878ad11982178a116ccf916dd030617082f701822e2210ec77b07ee1452049c9d90125086610c821d06ed03fe4e387230fca03fa062ca8b152e0cec170849907aa016c1f98b89116a2e2c06241fb83f6070420a8bed0926249c4088a2717fe12cc0f982b5044e08541a587d510da1f0c22241ff90e626920fdca97066a089a003c7c70fbe1e2c00341f991f61dd2023cad9157a2a7c19280470d81072e2e58adb198233220e0c6910ad505de6128a8b1156343c3634171944e2044402892710e61ff440f8788825f0b8451740c7943e0a1c13140b18062151c04a812f006218ac01587230a8e0b9c075892f185e297452b89e1016215ac348838b0f9a031c0158723016200c4315854705ce24bc6178a5d14ae) (ReplayFast.packedGroup 6 0x28fc66a8dd71982370c6648adb10a60da4630845108c629dc2988b210e3638cc72280ff1b863afc17082e51c9a083c5058dcb08ce377c56c837281ff2e2c2368eeb08423a3408184411c9a2c22077c0f5152e0cd40cb808d1536271c24c87e51d7e004c3958a8b00b61d8407f8dc301de2a5c29b8e291c2a126407f8dc3184a172c4288d0f0c261bc416f82e5076234e42828cf9061231dc56f84630a621c6c6eb8a7705c2393475f8eeb021e330466483ef1c6639145058467160d03be2368a7f1392106c25b8c4d0fb2193c0778af310520b1c59a8a251442143459b8a410ede1b6438987150a3a25bc32c866915520e5c33e410f9c523afc07188e481ff0b4c53d847081eb065c0468a9b138e159474e8499184a172c4288d0f0c261bc475f8013144e1c9c119813f1b8632b40718e8d1dd620440fd84111b961d84429836918c2262c07f8dd705d211442318e291bbe106c33f8c13114e0b8451f8326811b065c3f280130e56152c075856b05ce1a440ac8a97051617e404689c7148a25b44cf899112ce073c0d481a503420c0442c892d073902360cb80eb18a23bac6e18c250b96214468786130de2004c20a87d50a960b7c1d88d390a0a33e41848c7715be118c0ac8e150a622a5c6eb8a771c9a15ac75f805b011a05d40b981a5147e335459081cb18ae372c6ef8ad91c3a38d45e487311416119c234852d17aa2b043698ad1062e32ac65681b3037606e408e408d9d3e065c6128013082a1f542a582df076205643f2872b01ea1f2c636819d07ca168413d82d5152e1f9419a8869107a043c0c4864306820b2c04640f59dd6385454b87e5198203d2145c19701d6370c61285cb10a2343c30986f1002610543ea854b05be0ec469c850519f20c2463b8adf08c6056470a8531152e375c53b856b0d2231447268ebf1c5214dc38d8339138e073c0ba81a5147e335459081cb1c66315c7228dcb1416377c2338ad906e5073e017833509ea105415e86ac82b3309400981971bae03ac6e185cb10a2343c30986f1082a1f542a582df076234e42828cf9061215ac34882e718a2393424c87e51d7e1cac5138727027e249c40882e9151e32b47468eeb057e07fc74f81590822340c2f78a4d08321f0c5b840f581d6370c2e588511a1e184c37884150faa152c16f83b11a72141467c830918ee2b7c231853118a2393424c8ebf0e562a3c65680e3110a05642e68dcb1d1a2b4407a40e79c9a039a0cbca8b1592004c545805b05360bbc61285cb18762a2c61882ad10a631dc42886ef002623ac228829b1b86118c02a8197039e2a5c70a8531041e0d5415b805b09322a6c52282631dd6370c6e58e15051e159474e8e8d1d7e1cac088828b147e2b646eb8dde86ab0a6c6e180131876309454585cb18620ab44298c7711d6073c70a8055041e0a3c42886ef08a2118c2988a97032e3a3475f8e29066a14dc38d8e33025e39147268a0b08822c1c77542ef951e1f2c368813f139e2a5c13e82ef19822a3c3e586d11572273c655872b06aa0dc4017853d03f229144ec863f0bee163c19583bb058d0dc65458a8f027e314472684150faa32ac61d8177184a172c61882ad10a631dc4758dc31b96262c70a828f10a21bbc22884630a62184c68788ab1d7e152c74f8eeb1c2a2a5c6e182df076233e469c86070da62bfc70e8e3517921cc4505846708d214b45ea840f08aa3a344524355951604fc54b8c511c9a370c61d8c250b9630c4156885318ee23ac70a8cc102ee0a3c6e588510dde114423185310c26343c4558ebf1c520e4418685370e3638cc04c8e450cd6282c1b8846715fe0dca177c2b7153632ac547813f184a172c61d8a8b18620ab44298c7710a21bbc47584511b86118c70a853102ee372c14787cb0da22ae429e82ef1d3a262c4e788ab148a1264395826306aa106c3ba83bb0bee25621aac4991dd6159470a8a970c26343c75f87d508da0b7c1d88cf91a72181c3698e8d11490bbe7758a9715163afc71483350a6e38cc097871d1c8a39345058467160d0ade5e88e4c841f315c2108b12839f065c54d8885184a172c61d8a8b18620ab44298c7710a21bbc00988eb08a20a6c6e184630932184c68788ab1d7e1cac02d8a27027e073c4938811195a038c7758dcb131619fc107887309a2207c660828b056e28fc1b88dd705d22b0457f8359099a387c09782ee841f30942e58c3b151630c4156885318ee2144377801311d6114414d8dc308c604fc0718dcb131619fc0cb8eeb195a249c24c81cf110a184c68788ab1d7e0e9c1078e4d06aa0d646608370874f0ff461285cb18762a2c61882ad10a631dc42886ef11d611446e184631b96262c33f8811144e2a6c442849911563afc02d8e13051e0d5472682e106860bdc3c08a7f083612fc08387d900ba22cc1c343599b862bfc2f089de86ab184c6878b4315fe33041b841979d1a2a2c02a8885184a172c61d8c31055a214c63b88510dde004c47584510536370c23184990c26343c4558ebf0e56314420a854b038215ac7268bed18ae0b7c6e583b119f2262c33f8d39046a1b4c57f85e113be065c54b8e151c3a38d45e48731141611044cb8eeb147214b45ea8afd195a1f2c0dd81b303721e1c4ab8279030631b4321870505960d643db893109bd065e24c813f03ee073c0cb83c918d6164a14dc499184a))) (q (q (ReplayFast.packedGroup 6 0x11ec23f813f152e0cd4545808d04ee099408c80cc811b0ff402c8a990da204fc54b833509321e1c03a808c823b0a3c05f408f8e462a643688a8b0c561f3427282f905fa2924263825b011d033627282f905fa0d4a03dca8b0c56139449781650ba62efc5ce40679532014454587230da204fc54b833509320f6c4b2890b04f201641fe878700ea019c545862b0f9a075c0d98719125e0b9c0f7807a80cf019c1698719011b274c545862b0f9a13944e186d705fa131c0a381f114cd019e54584e5139e174c1d04051953a2a3c6608499151618ac69c8eeb00a20b9c54c8067011a242c524879b0a4a073c0878195058e13ec43580a305da0d22046ca8f03ae0144033849900b20ff435a82e7147a3a7454c85651d1a375c41a8613151624bc6e18c230b963304664808d10a618ac4288d391c520cd40668a8b04f20bc44a781470dbe12d440d85030519033656e8525121e0ef45f68a7f1c9a106c3278837102237b470a831481572a645458a97113a177c0768b7280cf2a643918a8b113a07ec483842880a31c8c61185cb198233240468853151e221465685cd15a613b442886ef1a722b7c22881d71b86118c75f849915161f3454c822f15323bac6608a8f1a721264545862b03f60cd4028890b14921e6c29281cf032a13ec10c805880a301647468a991dd62a3c24c8d390156149452e8a570f4a0144109824080a314dc61d8eeb1846172c6608cc9011a214c5478885195a173456984ed10a21bbc56f845103ae370c2318a8b125e3afc24c862b1c52343c59980891b96262c33f871b00a209dc132806700062be40f086c112ae2bfc1ac816b1c9a2d0c0de854680cf308c2e58cc1199202344298a8f110a32b42e68ad309da21443778adf08a2075c6e184631666372c4c5867f0112343c1fe8c3b153215947468eeb0e46184c75f8067066a075c24c82e105ee29fc2448471021e106c4058481105215e408c876f079e02940ac40679c9a03341768417147e3a746eb8ae480a3308c2e58cc1199202344298a8f110a32b42e68ad309da21443778adf08a2075c6e184631666372c4c5867f1a1e0cd41fe805918763a3477587231d7e1264545862b0f9a01443c380750f4204743aa80670312393435880bf02aa0aa41ac8b5f17ea056a055c53707fa01642b28c230b963304664808d10a62a3c4428cad0b9a2b4c27688510dde34e456f845103ae370c2318a8b125e3afc24c8e2907b609e4028878700ea04742a881e51d3a2ccc36c8dcb16e2262c33f871b00ce39344aa89fd0e7a1e7475b8ea7132e282c7228e33164202ac70a422f88521a94636852514ba295c13c802b0fca01445188c3b18a601641fe878700ea15440338b331c9a372c4c5867f0199065674e8a8f03ae1e6c545862b14921f9419a8a990aca3a3439186131846172c664808d10a6221465685cd15a621443778dc31d7e343c0ca822f0a6e38a461185cb199202344298a8f110a32b42e68ad309da21443778adf08a2075c6e184631666372c4c5867f0e36343c3098499151605ac3698cf915a108be7268dd715c9073e0e081ce83f72a64545892f0c561f3454b889d0cda189c2ef8a2716e61ddc0db824c837b060c404416b95323afc1708c01021e1ba450d82c6819b343c7468a991dd6308c5458a07017e05541ac8a1b0d822314304406787fa016424c82e10a3e033417b878108e2108403340ab8c4e2a2c315891707fe1f344d585df113e02ac11781b7058a001433a4169858215d40b58168835324fc491891682f72a2c30e817b0471064e7148192834b28cc47886f283430ffc1f980de832f03bc0cac01b147e1aec5798511072a140c4c441938e8605cc719418f9c521ca438d8e330a6e384c14741738cca277a0aec01b01de1cd45198af282b32b8c1c24155952e14dc7148e15124a047c523885318ee2b7c6e184630a621c6c4fe8e9d1536343c7758b2315a62ccc6e5828f1c663914505899706e620b457f8eaf1d6226e436089bb0ab104f668786bd15b206f4360817b071500667468a99003203bc12b813d02a9026e04d8395070904ae13a868d0271047602c849d0b7a064a07fc6a90531012616e804881eb20a434240238046008408b40ef82e605d451f401b831e065451f40198032006c08b407380262a7202dc37f1b99004e00980730932016c10940bf9d1a38a429b8b0e811b2d042084073984a172c4288d0f0c261bc40cb87e500261cac02d8499011a2a6c74e89c701ea385407785f916362914219876f163a2e8c51f8cc10f2606246648377045634e408e81a5063e33546eb81270256370c56d850506d21c3c53b85311642375c2ca8a970aca12643958a8b066a02fc0978e4d01fe106c03984bf0eea31c416584530e9e190c3a4874d14fe09f208ec013011a2a6c395819701de016c24c8a450bf22c740c48377045634e45d189c70fca10cc51f80f50aca3a743b08af31bae04742958286823b370c406810f1c2a30942e588511a1e184c37885050e1e14c47758ebf05c2393467c830918ee2b7c53b8b2101fe106c746864f0222273c0ae8ad8821f11b453f841b189903fe7758ebf184a11bc746811115b2377c6e580e318ae06cc655841081df03d470a8a97032e023454d89c7093230942e588511a1e184c3788ebf00262a2c71483350a6e03bc0ba81a5063e) (ReplayFast.packedGroup 6 0x30942258adf0bce018402d8463051e14c4719871b1c8a27f450589971d7e28e4296889115fe1b4c67c823480730cd427a805907fa0e441868995170a048409381250071041e54e85170032014415a8a9d066a105427a8a8f00b201541fe8af5072226545c2874f06ca0d841c78393099623840c1806d03b6037e0e182650ae5006654e80df003103b62008bb081bf075c547409594ae0e6200cc051151e006454b8095153a0042050c48104a1004627d8335131e00443aa80a0812b025454e8019152e01445478e151d7e03047268dc31a720d5c656892510a2184c68786f10a0a3bac4298c7715be118c29880bf051e2ccc67c8d0281830cd417183d50181025654e8a8f03ae0252050c49901be0ea204accad124a2a7467c83091b86149469c861306ae2e5c6818adf012a23bc6e58c1514d9025654d8a990aca3a747468a9d0a3e393400c8a970a6e38a470a8d391b8632b44928851012a33e418486ef0a0a0d5c5cb8adf08c614c438d89fd0e7a13ec19a809b0a2e3bac0508e331c8a282c4cb8ea71d6e3afc3ce40df83022d92050c499153a13ec19a8a8f051e2c8407189ef022e0dac52f817d16c902566e18a9d0a3e393454b85371c2a2a642b28e8d195a24944288eeb1a7238a468786130de20d5c282885318ee2b7c23185310e3627f439e8095051e38cc7228a0b132e3a9c75b8ebf0f3902565998cf91a05006600c8a8f03ae2a72041c09500e5006654e815509f6249c0838a991022289c54d849900320b9c419883514fe0b645ba85d710fe1acc19a8b1e8033126454e815509f6249c0838a991022289c00c8a9b0e46037c52e8a5701da106c31681591536041c0aa8a9d09f603b4211849900a20b9444b8643090e0ff454e84fb014229cc2cd830b0105056608c8c130f1e17b44d8868f0c2e188c3e3861881072a3c013874f010503b624c8a99153a11b444b85290345037e3918a9d09f6249c31c8a99102201441cc8bb50bf60684357815901be06a44a2821d01da29e4164819b03ee2de442e857513960de40508aa9034a0e1a0acc49915322044513871705c20bdc06081190aea0f5445980a109b5055600c8727020e2a644088a27153612640aa82e7106620d453f85c282ab126400c87270fca184c54d89c71a1e249c0838a991022370c51385651d1a3a7454788851dd634e475f811905c239340ac8a5d14ae051c237841b114e28fc6eb815482b30b847268cad124a214468786130de21f9439189270c72159469c839912162ed41ab8c2510a61c344a28dd719821734569815d15c90556656892510a21bc4775835710a62b9467c8d02828f1c8c4938a991022289c3488b7b150a21b43fe8789058e1ddc4328863033631b43e38aa914661a5a08cca991022289c53f810f10da2bb2083ca9d1536006408c84990c722c342928a991022289c54787230e4e2ed42fd810709f6126454c85250a3e0e644938639161a204455281a103521abc4a2821d10d603b453c82c903362dec5bc885d08e6272c1bc82df112e2aa451986f311e216741c280a102d1046654e8019093218e45868525153220445138a9b0e461c9c5da85fb020e2a743f28a990a4a147c1cc8639154a06a44a2821d01da29e40cd8b7913962f3c337410785ce067c4198bb70b85033639187e50ea500de04a80728033033472680511a72006401b8a971c2a3afc65689251876047c4298a8f1dd614ac5648dc3148e31dc56f84630a6202fc1478b3319f2340a01bc01904663a3469c8cad124a214461d811f10a61bbc6e1850500a22b2463b8adf08c600640668e4d151e221477580fd1666372c4c5867f031e27f475f8b071416064c57f8cc11a72184c36980511592343c5478c3b110a32b45918cf915a1006e30986d3164633e45684019951e006477580cd1c9a2a746568885187603f40eb8a9b1532159474e8e8d152e14dc7148e15195a249461d811f10a613b442886ef1a722b7c2288dc308c614c438d89fd0e7a01445648b33051e38cc7228a0b132e3a9c75b8ebf0f39006654e8a8f03ae34e465689251876047c4298051159231dc56f8a47151e2a6c54c85651d1a184c0668e4d11563a744428eeb1b86118c75f80190c5630942f38b331b96262c33f818f13fa1cf43ce8eb71d4e265c505819315fe1b4c67c823480332a6c54c85651d3a3a340668e4d1a7232b44928c3b023e214c0288ac918ee2b7c6e18a8f110a22ac3918a9d0a4a03f45998a4708c6372c4c5867f031e27f439e8059144e143c28b8b0d1dd61e7475b8ea7132e282c0c98aff1bae377c56c8deb1bda006c077801910520bb40ee85710bba0d9c61d8465020e30943e68add04f200da083cd390c261b4c67c823480330ff402c8499153220445138e9d15363bac54e8e291bd60cb45b88117003221b404c8e33176e25ec33c830304ca21dc70940fd823e2b4c6608b22819b014454e851f0686033454e8a9b05c22a6451380511022147c1a187bb01760fd40998a8f015a126417b878100b21d3c53f810714561b0c14480fd01f20712066c12f152d02ae180884880a3014454e8338811b2a2c54b85df125e2a6405585ad044a1d82030ccf900c101460288a9c80cf3134163403d893201641fe827300ea141c0fe803d11e501460288a990a7a2a2c0338525012a01ec0eb849905a604fc4e78471011e)) (q (ReplayFast.packedGroup 6 0x2a3c1f0804280a301941f04043953a019454c80110086228c100833503462a5a021c01100ca2a745478043135e081c104806c80871c8c02189c7153202540088065153a020c5478bed00022a2c52487cd125e01443da8a5d0f7a01fc40b840b058e126440684750d22309c42f808d0eed0146545804300ca004454780010f9a29240408a9d125e09b45f682f700fe245c294850300a102362e9814e808701940218a8b153a004454789af040e0824036c6430f19010e0328a8f07c22a64008806d0f6a1a940328a9d01062a3c5f68001125e1ef4629807f102e14a44d7801102f20ff4021407f840e082462e406d80ca2a3c1f0806d002201945478bed000224bc5e2808d153a00441368231040e082403f408d902e26bc0bc804281032a5c0468b5e80871c8c0088a9900021df4205801104da019424c8c0f00b20f14405863306f60b1c18880050f0e010c11e407f893201641e2864306f60c3a036ca8f002200040328bed153a27442698209040e190c3c640658022148454e404f809e07d2030ca3d188e17041e2405f8dee0d1a028c88d0cde2c72027c09f078900b60188072803313d454e4011953a00640088335027e2a5a008c04f002200b44898a9d152e138c27a849301da28f44ca80511011013e09f8018805b2a7400c802d066a04fc54b402d953a00b454b80110a1e145c27a82b5054e265402c83fd092622d4027859080a3124c027c18300bd00b609f801880232a74027802d00a200442fa8a97066a1264169805907fa2e2c575847108420c4c2ba847f08f6268425f84b7010e027c202898307260e3c447404f827e0062016ca9d0032013c0288ac9187631e454e851f1c9a143c28b8b0d15362a642b280190da23a34028801101023a743e58eeb1a7238a468786130e4604fc54b8e15198214dc19a8cc9055a214c63b8adf19f2340c599870b0a621c6c4fe873d1d7e1e7424c82d303ae3adc6558ea7005a265c5058e451c6605846e689cf0da62b44669898103d2096c23982f912dd00e64558c3b113208a2008c07f0c722a7400c8a9b10462a5c19a8a99139e1b44036803909f6370c3e580511a7212640328cc11d7e018420d84210846040c72680bf00222a5c27d83350136225c13983fd129d0046063898115b633244928cab002102fe54e8a9719f21bb466083d70dde141427d8335013612646eb8e151dd62e5c56f846314ee14c405f8b2101de045c063817d0eae08445cd4061953a0cd427d8529178e1f54101820500c228aa03fc03915920142036c039153a0064028804f1591019654c89cf0da21f2c395872d0e5e0dac2a787471456201c48287b70f5216642c183b90e21013e391806c8073375c01c8cab124a00640288a9d0e4601943f28b29198233243e58c6d0dee3afc54d89c700fe2a5c19a81970932385469c8dc30c26343c42886f10a0a3bac387853115321b444e780c11c9a02fc5908a7715be31dc429841115b630944448981125e162c02783bb0291030619a812e80ff04fc00c4065987600e4655805100ca01fc54b8d391b86184c687892510a21bc4282811f10a631dc56f84631c2a14c454e83351dd604bc7268ebf017e0a3c5998cf91a0501fe09f801880cb34e46e186131a1e00e4655892510a21bc42828c3b023e214c63b8adf08c6019470a85311c522a5c29b871b153a147c7268e8d13fa3a7454d8a990aca1cf47758ebf0f3a3adc753899714163914719828f166633e46814065827e006201cc03915362a6400c806500fe385454b87e5138e1c8c6e187cb00a234e46368cc10e021b6451f86131a1e002c37885051d7e2a747758dd701821c3c7268531017e2c8453b8adf18ee33e41eb407f827e0062032c019027e385469c8dc30c26343c61d8c7910a21bc4282888500a200e454e8cc119922b6c4298c7715be118c2988dd714ee2a5c19a812f1c9a3bac75f8065017d00e63918019153a00e4036c7e5165100e654e85250032220c6e18d39187631e44428cc119922b6c4298c7715be118c01c8e150a6238a454b85370e36147c72686131a1e3a7454d8eeb1bae29dc75f80651c6639145058467054101966608c3b18f2332467c83ee807304fc00cca8f153a075c00c402d987633045914019805a00640288a9d151e070420a84f500b201541fe8405054e01941fe805915320ad420a84f5092620441878809030620f4223802f0071019654b81f3066a02841c88a711226265408d84e1071e0d74470818300da037c3924039936e193a016c02d152e00e400c850080c31434470402d80722a7400c80511532204420a84f509262a3c15a835f1592204c03f89b70f32193c1448691030a070c2af81dd0c72149449381a10d5e29cc0328643005900e654e8a8f003200e454b80cd0c720182066c2b5152e105427a8493151e014402c805507fa0a9c54c8a271022018405e8133061e20240c184470622038420a84f509262a3c51e8339116a1244232802f0736070c22389b702d90186292806113da0542030c4f5132a0ff4028805500b20ad4287851709ea124c19c8311116a0e6c06e80da80732a742928019151e014403086391216033401c4061953a00640838e8d1c2a0cd429b8d391b8632b449288511a1e184c37885050a3e393429284f5151e221477580511c5230ec4558995023e088c42983db18ee) (ReplayFast.packedGroup 6 0x1b4455c86f518fa04fc72687a71a7201fa02ec07b0f6609b41df805c80f72a3c09f8e4d1a7201fa027ca8f00b21c8c54d80610f9600043e2829f00f614843a282790e6e013a03dc06100022a3c3e58723053e273c36881bf00b22a6c20a813f152e126403d8a8f0f9601840008723053e1f1402c8a9b04f21cdc027407b8c8a08f41368707188e11dc5e181890ab6082403d407380b20b9405b406f953a2a6c20a89a70faa0cba030c061151e04fc54b8499153a298c52e8b2f0f961b4455c89cf012a000439187e50bf201640378a450a7a305c5d180930586020c4ea808d066a13ec109825b06d501be00080610bf21f945478a9d0e46184c4a1813f1c2a2a5c6608a6314ba2cbc655892510a21f2c3688ab9139e025454d805f082a151c0758d0f0faa0b9c16f8dc30de2020469c85450a0a1bd44ec89a5124624bc612807308221734341885300da0d6c63b8adf08c614c40378723027e2a5c24c80010dfe023c0c189570e422cec2ab408f85ce2a7420a8723139e1b443e5864308d60b2c3db880710b60de42538af10b6501be66a8ad31666372c147806f15fe1b4c67c8ad081032a7411e83b10d3614a202fca9b098a017a030c0590932298c52e8b2f151e1f2c3688ab9139e0254000872300c214f460b809305860b2c4ea85f701021e94046891d04e6009c10b864318ba020c4bd810f08360ffc0474081951e1f2c3688ab900c214f40008c1705860b2c3918059027e2a5c54e89cf0ca206fc01f8099123a190c0408a9d14c61f54235825b155d02660308dd71956249461d811f10a622ac54787cb01ca30942f384ed139e1b443288001157214f460b8b2f13b21c8c09f8e1514c605dc0168099151e1f2c4e786d1037e2ae4000853d13b229143918b2f005e07e42fb858f06560eec1634099853a026424c8a63108e0bfc169856105ea2a2204ccdc31b96377c70a89251876047c42988ab0bce13b442886ef005a11444a88531148a2a5c7758ebf1c9a024c16185f7065628fc56c8e1d17f5023e12282c6811b0004522872300b2126454789cf0da21f2c19584610e720de43c887510312255c0418761058e2064406810f075e261417382d3038e0a4c4c985570155020e54785891049020605b857480c32a3c09f8a9719822a7453189cf1c9a000454d84150faa017c6eb80610f6a2bac69c8dc300fe02046124061951e2a6c3918b2f0f9600040308a9b00b209e439b83fd0e7607d2030c545050a09b4030408193c20e8203fce151956249461d811f148e214c63b8adf08c614c4687861311562a5c7758ebf151e179c599829d1b96377c0238e1d1c6a2f243988a0b0dce11a42968bd519f2103c0548039915630ec6558a8f0072103c369888917c9017e48e883100bd017639b860b12f627040c480a500ba01ee606873880df298c74f8ebf1d1a039a036ca8f0b120722032c8ab187633e41d2405f9536107426182c080a705fc0f58956802702c400940518a422daa021c3b3044100ce1558662805b343c30985fe802313cc202400d9516161c07f4001805a000420a8a9c80032a74000800d006600440168421084604fc3108a970412116a019c001006600340168a9d161a2a6c54c89cf0836010c1698499011e11c2019c02d153a0044019800c80872a2c3158a990da21f2c513880f1256177c5f886748067108421180d504da126416983c507fa016404c809f0aea0b6c158831c801b2a6c54e8001005a2a645868083050201ec02887e5008600440168421084615dc5868033001a2daa021c499005a208c54b841b1532273c62680110842108c2bb86d10e4609b463183fd00b2010c1728139016e0294051803f0ede196c414871f0979014654e8001153600b44118a97153200445868083050201ec210842304da318c00685530087108c54b842118c6014c19a8577161a126417280b701ee03ec07c80f1029a12dc1588b8c800300445478001005a2a7421084230aee2c34019800d16d500060218a9d151e2a6c01684210022108c06a8b0d04da2a643cd800114922a2c62f87cd09320164028810f058e1b640f284bc80a309b454583fd00b2190c10489a9013e131c0954043802200b454e842108460354008826d078a0ff404c809f0c86253a016c043005a04fc54b402d953a0044016806503e6082427a833500de2f0a016c043153600b44118a96805b00b403284990af500b6028802d184a00440328a9d066a228c68787231dd601b472680431532017c40b82070412317202fca9b104638543098cf90b960c2460f86ed0de232ac2088d031a2e2e0c2288dc308c614c44e786d10f9616cc515880d105233044c085cd15a23afc588811c80a300440328a9d00a2205c1158011008612645624051808601940088a9d066a00b454c807f048e1c8c26b86d10dd612640bc8ac508de09bc12f847d037622b4085402d8e4600b454c806500862a6c29e8051093215ea028c6d10f96277455c8080805b18ac0218a9b1532019429e8723005a2fb402f805101031df431589cf0b1624bc53a81ef05060b0c2e98611039a103203fc0650fe60b4c0328a8b00da2a74058862b00862a64008807b139e162c5a689dd125e05bc39686f50506202c0ab82c705d609c454d82b90b6101b640a80108087010c0328a9d1536004441e87d517860824245404380ca)))) (q (q (ReplayFast.packedGroup 6 0x44456c8ddf1b962ccc67c8d02800f006c74e8001007233045318a9d1dd6003c1ab801f0932291402c826300aa002c656892510a61bbc63b81d71b861c243918c170aca393400382e7106a2fb453f8dd7084215d402882cb1a72153c16c8adf0d4a38542318a770f4a14c42198a3f0051001e00d8e9d000200e46608a5d14c62a74775800f06ae007c24c8a4500b2098c02a800b195a249442986ef18ee075c6e187090e46159404a8e4d0046106c210857500a226840098d3908662b7c51f84631bae29dc5bf8029144e20444398927023218b44eb81ff07fe24f44248bcf0fda029445f818912f604d43b6895704ee050c0a080a103ca078c0038acb060a0d42014c0551d1a075c6e18ebf152e3854590811115b2377c6e5820f0491008e00d8e9d000200e46608a5d14c62a74775800f06ae007c24c8a4500b2098c02a800b195a249442986ef18ee075c6e187091d1a1c8c2b28ebf012a39343c6847513820b7c16580511a722b7c23180130866051c51f8e15006e14c40888cf915b2340c0108dcb1bae377a009c0b50596000401c8b2f0026007c24c8a4500b2098c60b82790f4a1f94026878700ea1a940f2813705861b6400280228037000401c8cc114c62a74775800f06ae007c24c805900aa002c656892510a61bbc63b81d71b861c2474687231a1e3afc4428e4d005e10542a381c1082e2fb416f817100a22a5c70a8d3915be118c298804f0306109c6218cf912ae10cc68181e116e200ec0108dcb051e1c744fe8dd71bbe2b6470e8e351792282c4cb8a390a5a2f5456083fd09ea0ad400d80290c91013e5318a9d00720704009801f03ae00bc000841517da05c454b8c4d082e1264522805904c61c8c5e182cb009e298c54e841517da07040178c4d165e000413c87a50f0e1a940f287750db2008a027c433058e000c1fe84f5056a027c3244029824e30ea011c7ff058d008659980e3135e34e200fca9b12722a7439180210002007c3c587ed031221a200fca9d107a33040078cad06ae00e454e8a631536151c16f84150faa014469c87230042297404a8001003e09dc132804f0016249442986ef153a2a6c2418dc318ee1c2456f8463082a184c6878e8d0ad612045f681c11d3e3afc442843d0f220de46128735150a173454b8e1515a614c45998dcb131600a44df8022809f1fb40c48868803f3304005892510a61bbc54e8a9b0906370c63b870915be118c02c854705be10543098d0f1d1a2fb40e0856b09263a7c75f8885009a0ddc3c38189035606bc3f6843d0f220de46128735150a173454b8e1515a6007c2988b3308ae372c4c58028806f3854116828e80272a74531801280470bcc22640219982002c0078cad124a0d5c42986ef00722a745318a9b0906370c63b87090c26343c746854709263a7c75f8eeb110a393400082790f561f942de8d3918762b7c0268b2308c60d8c5698b331b96262c33f842705be2f0c4d081370042008c22b80291c2629a41a68c2500ca2bfa014cdc31dd6393467c8ad10da62bfc1ac8733156a387a007c039153a298c59780010f9600a460b803702ca2414027800f009e00040148c17165e00e454e8a63006e059448289cf0da21f2c13c87a5093204fc54b80a10f0e07940f181df036606b40d88a61027611d423885890836108c3218897010e0cfc06384eb09e612bc50988ad06de0454084400f878631b43db82cb0932003c21185750c86015c23881b3004d003e24c878d08ea317416f81b5001d013e0008029182e2cbc01c8a9d14c600dc0b28a450a7a0b0c16585f700aa126402c857508ea06cc0234029939e00e454e8a631536105424984830ad6151c5f681b30e46013c38286f70dea1e945bc8a9700a6061c27b802700520a8a029ca63153a15ac0d981b9037610545f684830926273c52e8b2f012a00044ab81890fda10f41bc885b10b2201c49882c30c06131c4ea404f8072298c54d8a9d0ad606cc20a84930f962cbc02782790f0d013e2a2826d158900a6053802880732a7454787cb0da22ae40008039182e1264030853d00b231f44ec897d0c620ffc02782730429013e0008061151e1f2c3688ab9007214f460b82c313b225f43188941120a163c2fb8059148a12644e78095065611841bc804701060b1c40c88c1075d011e0ea84bd031209e439c4039951e04fc54b805f19822a3c09f8e15152e018475f87cb0da22ae465589251c9a000468786131156013c37a8c7d1876047c4298c7700ba14847758d3911062b7c03d83db184a179c599870b0a62375c14e807f1bae309461d88ab1a1e2a6c6608a8f027e385454b84991d7e32ac029803903322a6a01ccdc31b96377c0238e1d1c6a2f243988a2917aa33e401c407f99aa019435e8e1d1c6a2f243988a2917aa33e436e407b995624940008061151e1f2c3688ab9009e1bd463e8c3b023e214c63b805d0a4234e456f88831dd6276402c87230c26343c74f8cc1027e385454b84991d7e273c04a8e4d04f21e8c3ef87e705e2141c31883ff127a23d44bd8dd712a20294298807b0aae27d436b8c2502ee019414e86bd1c3a3a345e6407b946a28ea02eca8f0f961b4455c8001009e1bd44ec806118fa016454d8415198204fc54b84990f722bac1738dc3129230946eb805d1bae01840008a8f15361ee41738949184a10545758dc30f96) (q (ReplayFast.packedGroup 6 0x1cf450585c6802709e4009404d8e3621144fe833c808f00cc75b80470869012e75b842b008f16ec01340439c7638f41b183b5075a079a01ec4591d5100ee4cb873e80732144378403790a21bba019ceeb0b9100a6775853a804f3bac28c4023891a2a42010c03d1521007e2d78032803b009c023401b95d20e8a00cc33509ad005e0b18598802731b454a400f85ca012a005c64102c90026522812c800f001c004851f1539002654e80070016301c00482730176003c2108423069e15d404e830705c20fe402c80f3167d003e3c682e1000d002e547813f000e0cc454b4009800e002428f8a9c8013002c003881109320b840008a9d144e0fe402c8009001e001c17085471539003e54d8a4504c6003c493811912d229fc515886d0d9215c434a88550afa123c3fc85d70a9d003e38b8bff08460b42005c007152e00261708b871539001e00480070002006401c800904e6001c000800b182e2a74540883110d630f424c8055123a1e1c3218bad0aea11ac0f181df052e0b14252808b012e005c00d883517da157c48285170a1e003c3e688fd0642004c5f48220801f06ac0d7808b001e01ac02188ac803725246178499124e24c400784790a2e143c009839e80332a5c5d58ac8802f18e405e8a4a80270fc41d580911891003e0d781ab0211002e0048939153500260008039093201640078a4504c61c8c0108a3f1dd6375c4558a9d1a1e001c66088851c9a3afc0eb8dc3001634e4441801300123a740008a9d0072075c6e18ebf093201640078a4504c61c8c0108a3f1dd615946eb8007110a02547268d3911061c3c00b862b13c21f241ed890b003e11743f38c3b195a0d5c4b18c7901fa214c74684ed005a2ccc53b8dcb16fe377c56c8173179a387470a8a27102221cc218862d0859005e6eb80010072126402c800f148a098c3918021147e001c441870f1a722a740eb8dc31d7e3bac45586131a1e33044428e4d184a172c0e5885318ee2b7c53b8b7f002e183c5d5813f187632b436081531b9a1af41ac8ac10e3a387c71a8bc914161b9c14a852d1c8233e421f4017800200e424c8059001e29141318723004228fc6eb800711061c3c54e81d71b8634e461285cb110a072c4298c7715be29dc5bf8ebf1dd6184c6878cc11c9a385459080170bf2006c0238cad03c207742e6836319f2230c38e8ad10da61af45608e1d17aa38d40624017800200e424c8059001e29141318723004228fc6eb8a9d03ae370c69c8c250b9622140e5885318ee2b7c53b8e151642001c441870f16fe3afc77588ab0c26343c6608e4d187622641928b3300b6377c56c8e1d1c6a2f243988a0b0dce0a542968bd515821b4c67c8ad080271c3c54b8e1314d2183c5d5813f0a62309461d8cad06ae172c19286c102a6214c276802d0d7a2b041478e1d0dc60cdc38e8e351c8e14b406c84590dce28e2005c055002d002601c8055153a10540098001153a00e40eb849900b2003c5228263182e01543918007005e1054004862b0f9a27844a4892f07b61f4c22e82e7106a2fb42af827908720ccc3648bb70a2e143c3c3845f18920eec16c81e503be0fc436c848d14be15c416380af0b0e1d3c42a83b3130d002601c800700b21264007800b0002291460b8723012a250c31c8ba70bf21f942fd8c55163625b44458461008e1a2c0ce8637133e26443c881e50d06002413f83790031002e61d801d0002305c391853d12ca002c4be89d905962b54318818308720ffc3218c48803b32b420b8001153a10544418d3903ae370c7758c171bae22ac39186131a1e33044428e4d184a172c0e5885318ee2b7c4a88a770b9a2b4c599805b0cfe019435e8359004621cc30784d10e3a00744be86a50f4610cc5b88ac11c3e38d45e48a0b0dce33e43078ebf087e390429684591471008e70a8c250072184c6878cc1110a393403286bd1c3a38d45e4873114161b9c01c8eeb153a075c6e18cf91876309475f88ab0c26343c66088851c9a103c5ea852d08b228e2010c6d90866079413c8786803b12644fb88e9176e0b6200cc9cb0601003e0008a9d0072015400c8001153a001c391801d174e17e43f2800e803b2a7401c8a9b082e007200cca97144e2044439895d11c62a6c41e83fd090e00640fa82b5013e0e3200eca9b00b220f41fe801903ea1b0c04f801c803f1c8c4f082b30781006e31c87e50f7d005e2908051135e0b7c1d140138a42014416f8820801f2a6c43488c91775002e391853d12ca1edc4be8b92800f000401c8a63153a001c00f891d00aa002c21085750eae26841d48a97144e21cc08984c71345002e24c878d1382225c41881a3152d001e01c8a9d14c6330452e800f06ae007c24c81d7000229143918565195a0254726805900aa098c00d8e9d000e005c211805117da11d469c80131982002c0078cad124a0d5c42986ef18ee2a7401c8b2f14c63bac00f81d71b861c2402a8007002e014469c8adf08c6108c5f68c0f059a006c74e80010932291402c82631d1a159475f88851c9a09e43f2804d06ee1e1c03a8c3b06c601c40f28b230db22b4c51f80211b96262c5bf8dd71bbe2b644ef834d0222384c4398a8509a22e44294857107fe0df41884013886628fc6eb801309a2051a009c00b124a214c3778c77153a075c6e1870915be118c53b8b7f1d1a3afc7758e151642) (ReplayFast.packedGroup 6 0x2a4c2ef8a27003221cc50788dd0042147c2908a950f9a18ac03d81b70d9219d2010ca9300162a2c49a85df003221cc50788110042006454980648043008405e862b10722a42010cc2f11d227ec4fb88330ee622f445f8abf15360cac57b84ab14fe0dd200cca93003214840258a948033002c54980210fea32b454780191c9a2a2c49a802b0069012e0008a90806b3afc6e18d0f1846172c30980390822214c3d887091522330444280010b9a2b4c69d802d16663a342318dcb131619fc0c789fd006a282c0c98ab701d21b4a015c4b30ee5008654580bd0c562a542908839152100665498a910a3e0004558400b80322a2c025892f152e2a4c5488499004201cc1738a99001601bc015804b15160064548802100e6002c1738b8b09322fb42388421009e0154548826706da06ac3c3404f80162a2c025801900422a4c54c8a91152a1f340398833106a24144a3868b152e01ec3b586c90b661d1c299402b951e1f5c36889cf08da251c20d8c67135a1f443a3853280172a4c0258a9115160064010807305ce20d44198521152a18ac3e689050d1600ac0058a8f0eba2c3424c855f0a2e2a5c48587d3043601643c381df066a0ff45e980510aaa05142b940219846172c5488cc10086214c01b80191516012c4978e4d1c2a2a5c5498dc31c52000419a84fb152a34ec67c8e8d013614842828b97134e240c4a3802115be2a6c74e82530fc6118c6eb86bb0a6229dc75f804f0aca2a62039c92f129230bc54a80bd0a42226a026c0731515006654c8e151a1e308c2e58a930c2600e46e180751a7614145488cc10086214c3d88adf08c614c454a84990a422a2c025892f1c9a2a5c03f82e705be0b9475f80191526012c03a8a950a4201fc75f82e71c2a343c61185cb0c2600e46e18d3b0a0a2a44660804310a61ec456f84630a622a2c4978e4d152e187c4f58c2f1c523a3429b822715363a742b2804d051e2ccc67c8d02803330ec41c826d10822f6c05e895301961e1c00c8423185e27b450b87dd15363a7423a8e291d1a138c27084f10aca06ac09485370296013465586c7051d01fe548849900ea2a54290846d171610845ec407b93c2117203aca930e462a2c0258d0f1846172c30980391c9a385454b8dc31522330424c8001008627844a488530f623afc22e82e710661c24166800308e2151c3f98a7f15323a3454d84210d8a2c6c29e8885187632b42e68ad3005a118c298800f1a7209b40a6807183561e1a007cdd71b86308c5458b331b960a3c6ef805d027a27f470e803500be282a001cdc31a1e308c2e5861300722a44660804310a61ec43848dd71d7e2a2c00089e10e4618ac24c87cd161a1484287851708e634e448586890d160e0c3488adf1876093c13c8a8f195a118c02c8a991d1a1e1c442847d0b9a14c403a81e500062b4c5998dcb051e377c09e8e1d00be282c0388565189a1b6400781d316e21b543714071947a2a6a028c4e109d60daa025ca91093201c4170851f01022a5c54c80710a3e0cec2588a9b152212641708a93151601ec3c0807f04d61fcc2938a7f0836108429c80d702f600041b6892f0ff61f643b083810c9e13ac40380510096285203fca910a3e2a2c038807b152e0cec2588a9b09320b845498a9502f629fc236841b00fd0206139891d08da108431e82a480a32a2c5478c1b0ba60142005ca8b125e2a543e6858b001601845f5407f951624bc27d87fb07021f6203dc0bd0c3a226a039c58710161fbc60140718a3e2a4c5488ab100020192035c4c115ad019628f8c0115360b845458a9109320bdc3c0810f0842019454d8a45121617e406b86e10e72062411e406587f22ac402c863d125e1f343158723001209e4136868a80c32a2c2e984fc801b2a9c54740098e4604c40048291001a0b1a02fc5371485017629b871c801f1c7449089fd001d016e13982f700b21e0424c8421063218f40688b3d015a0ca202aca9501aa13e2029c8ef0cf1011e1f5804680a313fc545404f952e385429b804e80970fa4023c3cf079900fe16284c1016500f65bf867f0646236a01aca9b1d3a011a00cc26d188d003e01d8e91006600f40254007800e003c547855c801f014c4118007152a148400785d104d9003e0038a95152e12642908051006a014c00c872b040e082432186cb09de043c00d84bf096e030c02b800f141200fc02a877100b605d402e8b4f139215c442a850d10de0ac202ec01900a6001c0288a970e562a542908035093208241038643021e1b2c25f801b0186003c02b84b71412015402d81750ee200fc2778335139215c424b81010ad9016e3b88af3058e291417683890a2100d60038a950a4200d42e8826c806b001c54a820704120b5c01a801a80ab2a5c19a8279143201d408081050575014e0298a9b000e2a5429084151042089c1a5883d0c85014e54d8007152a2ba410382091785010e021841080a32a54100810c805300a40284047951a1594023401980a60064003855d10462a3a029c007152a02e454d8a9504da12ec290883904122f0a00cc007152a02e454b826d0976148441c8209047e190c02c84990496148413680b9149e127c1fe80f700e615fc2ba82af08f2006418d81231541011e39e8046800f001c54c4043919a3112013c0270855000e0f68003008501460138434809f1c6c59089fd108a))) (q (q (ReplayFast.packedGroup 6 0x2a542908a910932001410482070c8629fc4088a9b14561b2454581d118a62a54548826d093e0ff402c8335040e082441380d3109e011c12183d30046057c27084e907262b845c282a9055e1d3c02481d9058a01e403b84ce8007000c0128a9515322a2c547858b15261f34497800b00c2306a001c0051522126400180590425000e5458025152a009c54e80090a3e14944a4883305ce393470a8a971526000c03d4009804e009454a8a9d152600145458a9900120b9c17088971292393400780251d7e009c54e8a9115323a3400482e705c2001444b8cf91b860b7c61185cb1982010c1728b131b962a2c54a862b15261f34497804d0efa23dc69c8853006e14143d88adf08c6262c01e8e4d152e3854029805d13fa27843098d0f110a1cac2b581c100222a546568c3500161edc00987868023173456886d315fe387402f8a0b0076004475b8a8d1d3e00bc00e8066801f2a6c00e801880132a4402c8a9309322a742a58a9b021e0014236841b004a2a5454c80951d1a34e46e18c230b9633040218853006e14144428a8b0c5624bc0138ebf0f9a385454b872b148a084c1b4805b003a008423182c703a630ec2988587001201442f18a6b05321b6c29e868b0f921a9c656800f0fce145400a8e4c804f00945498a9500022a42012ca9d004e001410382090c8608045748a910a96006c5488057093208f415889bd019e00940c580450081009e54e800515d2081c104864315221264013857500ae11c413689bd035e1e1a013c0050412081c57486430f1a2a42010ca93000a1cac545861f149217e407a4011806616ec0148a63004d002e4e788070b71001654e8a93000a2a64545802100160044015802d14d2149429484fb003a2a6a016ca690a4a1f3439183350d6e2282015ca93000a2a64367841b0042002c20a8a9b136a287c3a38a8b002229a42928533003b2a443918a450db21f0461c82790f0d0056500869880232a4c010800115210026545892f0b0e013c026400595262a2c54c80210f9a002c0048a910a4a3934008801500322a6c597892f09320014549800b0042004400a8a991536305c5458b2f125e1f342ec849b043e09844828344800b00ac20d8a910042002c004849915262a2c54c87cd0a4a3934008801500322a6c4978b2f14ba295c02a8a69000a0b9c53f864f105e174c2a786c9143e1d1c29940058042002c0048423152212645458a93002a2a643e685251c9a004400c892f165e297452b8a9b00aa0134163880d00ca1fdc3218a8f10d60b2c54d8819000a106c5488a8b14d224bc5228a03086e1de436d8059003a302410b837703ba1d3c2c0820b010a00fc14c402b981e11b4173804d058e203462681d10fee1ddc54782cb005500665458a990f9a2a4454d89e1165e24bc00c841b0eee2fb460785810095006654d8a451522126402d8051147e370c3098c230b96343c01c8a911982010c4298c770e122a2c54c8a9b182e278460d8885006229145348e8d1d7e297452b82c7019220340328a030032206470a82e70db6273c4e5869f195a18a44f985cd0f4a1ed44318ad31bae2f3c69c802d0e1e17e42988c3b001d012e141804a80b71c8c3c785f100b21182028ca8b13c21c8c4978a99165e297452b80550f9a01340db854f0d921a9436d8a1f0f4a1d443f6401595322a2c549801114d2002c292841503e500460108a9300022a42004c02115322a2c549805b14d20cec005852505c218ac00484b1153601443e68a91123a09cc24c801100ca1e1c53f806d002a10844e0406d951624bc59f890f17ce294c02540658932043a02dca930042000454840558ace2a2a004c02115262a64005805500122a4202aca9300420004548400985c21494545862b18a201541fc892f15361f3424c878100b211b408784210c7a00244878279009a0224163405595362914170872315161f343f28a910932043c497868715e5013e030854e8097083440582c6804300845498a8b151e162c3eb8a950016149454c89cf0da22a4432b892f107209b405e80cf0196319c4e1857500da277414182c718721e1a015c499034d0086548800b0a4a2a544208839019e032c2ba826d00e211ba00cca9b148a203450181d10db624ca005c00b1526008400c8ba5151d00660058a9300422a2c00c8935009e002c54c88111526289c01580210c4e2a2c3e68019126a177c0258a9b0a3e0154534833b0c5606dc0328a931516002c2ef893500421f3428f8a990c5606dc1fb8627003221e443a848f0972241457d8a910d162c543f4805a80cb283c5b184ab0d9e229c273841b17e50156549802100022a42027c62b0c762a4400089490c0a0c8417383ff04e60164555894e8097147c600402b80162a4c0108a8b0f9a006449a85df1532289c408804b00162a645498a270042189c54587cd126a177c015804f0a463002027ca9b0c5606dc4398c17141e241446e84a8809718ac26481b70a42012c534894910e6269c421883b0bb62a6c436869480970004548402b80022a42010c01900162a4c0108a8f0b6e1fd405e83c71521008654a8019001600840158521152a2a2c134887316022ddc06789530aea0b9c592846c8057006454140219526002c00c8a99144e2a542908a8b0bbe2a4443582671202094c593859f0d92314c1fe855080332a64545800b126a) (ReplayFast.packedGroup 4 0x634414825908e211fc00b807d04a9005e0a6823b0e560824266877d068a0b3c3b084c705f6007a00ac00305a62a4424c88ec80270044210842301aa00040048a45082a106c54c8a9315160804134888d14062a4441c825d0efa004c548849900060b4c4764013951e113c4e78787001e1252008c00305a61fcc548400f951e16144124001953a2a4c54580130fae2a440008a950a42000c54c8015066a00443958209040e1f3c16b84990fe6006c25f84b705b60ac4007401195262a440008a950a42000c13680111072033c2ba82d30fe500560098a930012208c54b401380062a3c5498a9100022a54290852a80232a5410480cb046d003e1fe806b00d1002e0b3801680132a6c00180631521001654587d70b1624bc030400380120014549800315162a3c3eb872b0f9e2a62004c00b00062a4c004862715161f342ef8935000a1cac54c862b036e289c0c8400b952600240008a908013001454a800904022a72004c005152a2a2c5498003153a082410386430a422a4424c8a99144e204453f8795195a00240028a9d040e08242908bc280132a6c51586c9001239340e887f3006a106c499400995262a640018a27152a14845488499000a0824103864314fe204454d8a2b0d922a2c0048b0305ee0b2420d893280132a4c54c8003144e)) (q (ReplayFast.packedGroup 2 0x2a52000c00100062a740eb8a9080032a645478a8b001a1bd45478001001200140054007800e2a42005c00b1811001e0038a9c801f003c2908a9c801f2a7454980010012000c5458a9905a6004420d84150842108c52280d50026005454787d7089e2a4424c826d00b2273c4468a03047a0ac43c3818b001e) (ReplayFast.packedGroup 0 0x2a4c0038001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008006000008040000000000000000810008080000010040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008006000008040000000000000000810008080000010040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008006000008040000000000000000810008080000010040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 79, 87, 100, 107, 174, 183, 205, 206, 219, 234, 242] 0x4040008006000008040000000000000000810008080000010040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
