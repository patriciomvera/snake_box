import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xbd5732e4)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x10815d) (leaf 0x11b62f26e)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19a32c2684b)) (leaf 0x11e22c4380f)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1308b0)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd5da4346)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x134e624c2)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x15226444887) (leaf 0x1578fe))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12d82a)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xca58d240)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a64d498)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb255d2b8)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10c611420)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xdf5b724c)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1458da)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 3 6 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,(up h 71 [69, 67, 7] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 37 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 34 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x2023c4708c1)) (.fork (leaf 0x12a23444885) (leaf 0x151872))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xf15db3b4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc357f2fc)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13a8c4)) (leaf 0x1c23746c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1c2364688c9)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xe218428811) (leaf 0x132834)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdadae24a)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x142854)) (leaf 0x1e23b4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x13e23c0f80f)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xfb5ef25c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd159b244)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12fe584ae)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb7d68236)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11361f26a)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe55c3250)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x156ea6290)) (leaf 0x1f23d46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 9 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 36 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 15 2 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12b826)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xc057923a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xc217428821) (leaf 0x11fe38270)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19231444885)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1318b2)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd8daa248)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1408d0)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x5a09406805)) (.fork (leaf 0x1922a448889) (leaf 0x2bb))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf85e93d0)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xcdd94242)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12d653278)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xb4d622c2)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xc216424819) (leaf 0x10e615428)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12789e)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x150e9a28c)) (leaf 0x1f23dc7a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(prev h 1 3 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 45 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x64048)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x154878))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf45e1258)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc6d8630a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x128649276)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x2023fc788ef)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x109e0c416)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xdcdb2362)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x145e84286)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13a26c0e81b)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x123896)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13e8cc)) (leaf 0x1de3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x11c888)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11762726c)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x10a17b) (leaf 0x15eeb6294)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 42 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(inc h 49 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xed5d3254)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbe57523a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11de34270)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ca38c32863)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x102dfe260)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd75a7248)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x13766727e)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1201c02803)) (.fork (leaf 0x19226444885) (leaf 0x2b3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf75e73cc)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x121812)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12c651278)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11a884)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10d613424)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe05b9370)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x14685c)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 38 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 20 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 45 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x5b036)) (.fork (leaf 0x3105209411821441004) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12c828)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xc4581300)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126645274)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023e4708d9)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x107151) (leaf 0x108e0a412)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xdbdb035e)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x142e7e284)) (leaf 0x1f23d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1a624c29813)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfc5f125c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xd259d338)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x130e5a4b2)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb956b2d4)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114e2226a)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe6dc6250)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x10117b) (leaf 0x15b6af55c)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 36 6 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 2 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(prev h 48 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023fc708c1)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x10613f) (leaf 0xf05d93b0)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11e88c)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x12263d272)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1622b4548a5)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x105e04262)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd9dac248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13be704de)) (leaf 0x1e23bc748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb21240c809)) (leaf 0x3103204c09011221842008)) (.fork (.fork (leaf 0xd212423845) (leaf 0x12e8ac)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x122814)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x13d84a)) (leaf 0x1f23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb6d662ca)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x110e1a268)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x153ea028e)) (leaf 0x2023e47a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 39 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,(low h 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 1 7 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 46 6 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x7e07c)) (.fork (leaf 0x12e23c43883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf55e3258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x120810)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12964b494)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xb0559232)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x12689c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x148e8a288)) (leaf 0x1fe3e47b8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x16a2cc1a833)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xff5f725e)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd4da2342)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e604be)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xbbd702de)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13783e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1626bd296)) (leaf 0x1f63ac6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 34 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 0 1 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 43 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xecdd2254)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x11d80a)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11c63126e)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1ae34c2b853)) (leaf 0x1a22444788d)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x101dfc260)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd65a5348)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13f8ce)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15224444885) (leaf 0x158880))) (.fork (.fork (leaf 0x102145) (leaf 0xf6de625a)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xcb58f240)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13c8c8)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xb355f2bc)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10ce12422)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdfdb836e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x14ce9228a)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 38 1 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 44 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x4e01c)) (.fork (leaf 0x18a25442805) (leaf 0x152874))) (.fork (.fork (leaf 0x18210418821) (leaf 0xf1ddc3b6)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xc3d802fe)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x125643274)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1c2374688cd)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x108609264)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdb5af35c)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x141e7c284)) (leaf 0x1e234458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e23c2780f)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfbdf025c)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd1d9c336)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1306594b0)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb85692d0)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe5dc4386)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x157ea8290)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 18 6 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 33 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 25 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 41 5 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 2 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x2023fc788e1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xefdd8256)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xc157b2f4)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x12163b272)) (leaf 0x1c237c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a31446885)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x105603262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13ae6e280)) (leaf 0x1fe3bc5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x6a0940a805)) (.fork (leaf 0x15226444809) (leaf 0x2bf))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf8dea3d2)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xced96242)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12de54278)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0xb5d642c6)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x10fe18268)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe25bd24e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1478de)) (leaf 0x2023e47b879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 39 5 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 20 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 1 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x73)) (.fork (leaf 0x14e23c44887) (leaf 0x15587a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf4de2258)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc7d8830e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x128e4a492)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x119802)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10a60d418)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xdd5b3364)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x144858)) (leaf 0x1141f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15229c14827)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xba14426845) (leaf 0xfe5f525e)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd45a1246)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13365f4bc)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xbb56f238)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11862926c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe95cb252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14b8e6)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 34 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 43 0 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 3 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0xfe1dc3783f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xee5d5254)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbf57723a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x11ee36270)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1d638c35863)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x103e00260)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd85a9248)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13866927e)) (leaf 0x1fe3c4778af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3205404805)) (.fork (leaf 0x15222442809) (leaf 0x2b7))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf7de83ce)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xccd92242)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12ce52278)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb4561234)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10de14426)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe0dba372)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x14fe9828c)) (leaf 0x1f23dc7a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 38 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 20 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 8 2 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 45 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x43)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf3de0258)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xc5d84306)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13b846)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x2023fc708df)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10960b414)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xdc5b1360)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1438d6)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13a2540e815)) (leaf 0x19a24446885)) (.fork (.fork (leaf 0xd61342580b) (leaf 0xfcdf23e2)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xd2d9e33a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x13165b4b4)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xba56d2d8)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13683c)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10317b) (leaf 0x14a8e4)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,(up h 70 [72, 66, 102] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 36 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 2 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 49 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x2023e4788c1)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf0dda3b2)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xc257d23c)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12363f272)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3ec5f8bb)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xe214424811) (leaf 0x106e06262)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12581a)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13ee764ea)) (leaf 0x1e23bc688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11e22c0780b)) (leaf 0x13623c4688b)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd0599244)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12f65727a)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x11b886)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x111e1c268)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe45c124e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1546a1540)) (leaf 0x1f23d4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 40 6 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,(up h 69 [70, 71, 77] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 9 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 46 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2702e03c04005006)) (.fork (leaf 0x14e25c47887) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf5de4258)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc958b240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x129e4c496)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xb155b2b4)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1338b6)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdedb624c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x10c177) (leaf 0x149e8c288)) (leaf 0x1fe3e47b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x19231c24847)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1005f925e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd55a3344)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x1346614c0)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xbc5712e0)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x11a62d26e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xeb5cf252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x14c8e8)) (leaf 0x1fe3ec7b8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 34 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 43 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 37 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xec5d1254)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xbdd742e6)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x10c15d) (leaf 0x11be3026e)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1aa34c2a853)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1015fb260)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd65a5246)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x13f84e)) (leaf 0x3d83f0780ed1d43905606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1922a444887) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x12d8aa)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xcad8e240)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x13c848)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xb2d5e2ba)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x10ce12266)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdfdb824c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x14c69128a)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 44 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x42004)) (.fork (leaf 0x18a23444885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xf1ddc256)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xc3d8023c)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x124e42274)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1f23a46c8c9)) (leaf 0x13225449885)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1328b4)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdb5af24a)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1428d4)) (leaf 0x1e23a468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15e23c1780f)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xfb5ef3dc)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd1d9c244)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13065927a)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb8569236)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x113e2026a)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe5dc4250)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1576a7290)) (leaf 0x1f23a46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 33 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b8a6)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xc0d7a2f2)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x139842)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13a25446885)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xe214426849) (leaf 0x104e02262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xd8daa352)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13a66d280)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x9a11406805)) (.fork (leaf 0x1922a44c889) (leaf 0x2bd))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf8dea25a)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xce595242)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12d6534a4)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xb55632c4)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x134838)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe1dbc24e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14785e)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 24 2 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 11 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(prev h 1 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 14 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x6604c)) (.fork (leaf 0x12e23c44887) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf45e13c0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc758730c)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x128e4a276)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x2023fc7c8f7)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10a60d264)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xdd5b324a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x146685286)) (leaf 0x3e83f07a8f21c83505a074))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c628c31823)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0xa21342580d) (leaf 0xfddf425e)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd3da0246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13365f27c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xbad6e238)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x117e2826c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe8dca252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x14b866)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩,(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 22 2 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 3 1 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xeddd4254)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbed7623a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11e635270)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce38c33863)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1035ff260)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xd7da8248)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x137e6827e)) (leaf 0x1fe3c4778cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x10a20c02803)) (.fork (leaf 0x1922a444885) (leaf 0x2b5))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf7de825a)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x121892)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12c6514a0)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb3d60234)) (leaf 0x1ae2dc4b887)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x10de14266)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe0dba24c)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1468dc)) (leaf 0x2023e47b8f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 38 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 20 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 35 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 1 1 (by decide))⟩,(up h 75 [67, 91, 107] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x5d03a)) (.fork (leaf 0x3105209411021441004) (leaf 0x153876))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf35df258)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xc4d82302)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126e46274)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1c237c6e8db)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10960b264)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x143856)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1322540c815)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xd2d9e244)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13165b27a)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb9d6c2d6)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11562326a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe75c7250)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x102a03) (leaf 0x14a864)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 2 6 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 49 0 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023e4788e1)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc1d7c23c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x122e3e272)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23a4588a9)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xe218428849) (leaf 0x106605262)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd9dac356)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13e6754e8)) (leaf 0x1e23bc74871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1322240c809)) (leaf 0x10e189)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xfa5ed25c)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x122894)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x13d8ca)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11b806)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11161b268)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe3dc024e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1546a128e)) (leaf 0x2023e47a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 5 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,(bitC h 3 1 0 (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 21 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x7f07e)) (.fork (leaf 0x14e23c43883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xca12422805) (leaf 0xf55e33c4)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x120890)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x129e4c276)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xb0d5a2b2)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x133836)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xde5b524c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x108177) (leaf 0x14968b288)) (leaf 0x1fe3e47b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xa213424845)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xffdf825e)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd55a3246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x13466127c)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xbc571238)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1378be)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xeadce252)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x14c868)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 43 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 37 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 3 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 51 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0xfe1ec3783f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xecdd23a2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11d88a)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1388c0)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1b634c2d853)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1025fd260)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x124898)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x136e6627e)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15226444885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf75e725a)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xcbd90240)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12be50278)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11a804)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10d613266)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe05b924c)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x14d69328a)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(inc h 38 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 7 7 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x5a034)) (.fork (leaf 0x3105209411822042804) (leaf 0x1528f4))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf25dd3b8)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc458123c)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x125e44274)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4688cd)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x104151) (leaf 0x108e0a264)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdbdb024a)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14267d284)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x3205c0a813)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xd259d244)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x130e5a27a)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb8d6a2d2)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11462126a)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe65c5250)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x15aeae55a)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 18 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 33 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 41 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 2 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 48 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023fc788c1)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x10413f) (leaf 0xf05d9256)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11e80c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc216428821) (leaf 0x121e3c272)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1ba3344e88d)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xe214426811) (leaf 0x105603404)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd95ab354)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13b66f280)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x11e21c07807)) (.fork (leaf 0x1922a444809) (leaf 0x63e))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0xf95eb3d4)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcf597242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12de544a6)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb65652c8)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x110619268)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe2dbe24e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15369f28e)) (leaf 0x1f23dc748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 24 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 39 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(finish h)⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 1 6 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xf3)) (.fork (leaf 0x18e23c44887) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf4de23c2)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc8589310)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12964b276)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x119882)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10ae0e264)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x12681c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x101177) (leaf 0x1448d8)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x15a2ac1682b)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfedf625e)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd4da2246)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x133e6027c)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbbd70238)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x118e2a26c)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe9dcc252)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x161ebc296)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(bitC h 58 0 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 3 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x2023fc7c8f1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xeedd63aa)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbfd7823a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x11f637270)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x15229444885)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xe214427849) (leaf 0x131832)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xd85a9350)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x140850)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11221404805)) (.fork (leaf 0x15226448889) (leaf 0x2b9))) (.fork (.fork (leaf 0xae12423807) (leaf 0xf85e925a)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xcd593242)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12ce524a2)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb45612c0)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x12781e)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x15069928c)) (leaf 0x1f23dc7a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 1 2 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 45 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0xc3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xf3de03be)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xc6585308)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13b8c6)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x2023e4788e9)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdcdb224a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x145683286)) (leaf 0x1f23d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13225c0c817)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x123816)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13e84c)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11c808)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x116e2626c)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x15e6b5294)) (leaf 0x4007c8f61e83a06c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 19 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 49 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x2023e4708c1)) (.fork (leaf 0x12621441803) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xf15db256)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc2d7e23c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a844)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1a2334648c5)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x107607262)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12589a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13f6774ec)) (leaf 0x1e23bc68871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x12223c0880f)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xfadee3da)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd0d9a244)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x12fe5827a)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xb7567236)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13583a)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x148860)) (leaf 0x1f23d474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 40 7 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 9 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 2 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15222443885) (leaf 0x15787e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xf5de43c6)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc9d8c240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12a64d276)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xb1d5c2b6)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10c611266)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdedb636a)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x14585a)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe21a428849)) (leaf 0x11218d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x130830)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xd5da4246)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x134e6227c)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xbcd722e2)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x10215d) (leaf 0x11ae2e26e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12a824)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1656c3298)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 13 3 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(bitC h 5 1 2 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x264c67589769ba7374c6e689509ba7374c63289409ba7373c6e989309b9f37946e7891e9bcb245c48c8de380ca209423b8061104537766f08ddd13f937864f78db113e137766ee89df13d937766ec8ddd13b937664e78da913a137766ee8dd71bb6272c4e689b7137237644b1898118ba26bc6efc99d10e2267a62ecc5d132937664dc89b712b221b44ad4ddb9bae376c4b44dd79bae37344a94dd79bae31944a14dd79ba6375c4994ddd9b9e37726e9cdcf1ba624826e7cdcf1b4a24326e7cdcf1baa372c47b88f911de23c447088cd118e213c4644ddd9bba374c6eb8ddb1b9a31944da8c5d132a26cc4cf899d124224cc4a1895312d226044b1896512b2256c4a889411262247c48b891901b213bc4124c5d9bb6373c6d28dd31bae31946e68ceb18ba37444b388f712fe24344cb892112f624cc4b1894312a5376e6ed8dcd12a9376e6ed8c651289376e6eb8ddb1269375e6e98dd71249374e6e98da5121d374e6e78dd311f9373e6ea8dcf11c5375646d8da311b937466e889869bbb37746e68c651bb6375c6d28dd31332266c4c38ceb12fe31744b38955128a24d4492890f11f63746477885b11e131764c3895910d6256a675c98712de21bc4b84ddd9bba375c6ed8dcd18ca36946e78983130a25bc4b88ceb121e249449a894512aa259c4b4895912a6250c4998921121a317447188f7014e23ba62ec8db18ba2372675cdd31b9e23ec47e88f111c633ac46e4ddd9bba37346328ddb1bae36946e98dcf1b9625ac4b6895912aa251449a8923124a245c48788fb11fa23bc4728013118e23326ebcda51bae24426d2c9051b4a241a6eecdcd1bba255a6e6c9491b5e252a6eecc651bba251a632c9391b4e24ea6eecddb1bba24da6edcddb1bae249c49489171222241463289069bbb37746ed892a9bbb37746e689149bbb37746e889029bbb37746ea88ec9bbb37746ec88d89bbb315462988c49bb737346eb89129b9b37446e689009ba337546e888ea9bab37646ea88d69bb3314c62888c29baf37346e988fe9b9b37446e688e89ba337546e888d49bab314462788c09ba737346e788e69b9b37446e688d29ba3313c62688be9b9f37346e588d09b9b313462588bc9b97312c62488ba9b93308c41a8c209b7f36fc58e4dc79b7e2c6a6e2cdbf1631370e6df8b169b832c546dfc82d162536f6004888d001536ee004888b001536e60048889001536de0028887000d36d60028885000d36ce0028883000d36c60048873001536be0028869000d36b60008865000536ae0008863000536a600088610005369e000885f00053696000885d0005368e00088570005368641b882f108d367e41a882d1089367641788371085366e4168835108136663bb800a9b2f1dd40054d958ee6002a6c9c771001536463b7800a9b1f1db40054d8d8ed6002a6c5c769001536263a5800a9b0f1d240054d858e8e002a6c1c745001536063a1800a9aff1cfc0054d7d8e7a002a6bdc73b001535e639c800a9aef1cdc0054d758e6a002a6b9c00b0e6600226b8c00b0e6200226b7c00b0e5e00226b6c6f1000d35ae37780069ad31bb40034d678dd6001a6b2c6e9000d358e37380069ac31b940034d5f8d82001a6aec6bf000d356e35e80069ab31aec0034d578d72001a6aac6b7000d354e35a80069aa31acc0034d4f8d62001a6a6c6ad000d352e35580069a931aa40034d478d4e001a6a2c6a5000d350e35180069a831a840034d3f8d3e001a69ec0070d3a001269dc0070d36001269cc0070d32001269bc0070d2e001269ac0070d2a0012699c0070d260012698c67b000534be33c80029a5b19dc0014d2b8cea000a694c6730005349e2c980029a4b16440014d238a1e002a690c50d0015347e285800a9a3b141c0014d1b8a0a000a68cc5030005345e28080029a2b12740034d138936001a688c499000d343e24b80069a1b12540034d0b8926001a684c491000d341e24780069a0b12340034d038916001a680c487000533fe242800299fb120c0014cfb800612040004cf988be000a67bc45d000533d621e800299e710ec0014cf18872000a677c437000533b621a800299d710cc0014ce986d20022673c367001133961b2800899c70d8c0044ce186c2002266fc33f0011337619e800899b70cec0044cd98672002266bc3370011335619a800899a70ccc0044cd186620022667c32f00113336196800899970ca40044cc9864e0022663c009064a002a662c0090646002a661c0090642002a660c009063e002a65fc009063a002a65ec2e5000932ee171800499730b840024cb785be001265ac2dd000932ce16d800499630b640024caf857e0012656c2bd000932ae15d800499530ae40024ca7856e0012652c2b50009328e1598004994300141578006993f00141568006993b0014155800699370a240004c99850e000264bc285000132561418000992706040004c9182fe0002647c17d000132360858008991704240044c89820e0022643c105001132160818008990704040044c8181fe002263fc0f3000131f6078800098f703bc0004c7981da000263bc073000931d6038800498e701bc0024c7180da0012637c06b000931b6034800098d7019c0004c69809e0002633c04d00013196025800098c701240004c61808e000262fc04500013176012800098b7008c0004c598042) (q (ReplayFast.packedGroup 6 0x21c6cd4fbb9f760f9441d4fbb8fee20e41f0882a9f731d7c74987ec9f6f09ec4194fb59076183c3f9880a9f673a4c1d387ec9f6303a44124faf90523eac2db81a710553eb605e884d01813eae0ed88289f53184c30788291056069c0ed4fa78b5616c47d2c1f5105537ce08c8df29f470bec17882f70e461a144194fa18246049c4118f9f888e15727cec83b10261eec309880a9f370bc41fa4f999bde0e347c0879b1d593e5e08c805b1e8d3e5611a82789f271b343618d9c9f23209427c889309ed3e3e3ae87e49f1b038c4124f8b810201d46cd4f89905216ac30e85f29f0f096c4184f85904a13e444b84fc9f0708041174f818f121e1c6d04f7f8e461c9437d870d1b393df61cb83990ba53dee0ec88289ef31e443c98da099f320ac41284df09ee33e42fe4f7789aa137c41f4f75840208b27b9c8251e06367426d84f89d3b14c474e4f7188ca11bc41f4f6f8d161a341c44f6d8e4622b43954f6b90720e5c1fe4f698326166c1134f67904611d431a84269ecb20e41eb83fc9ec708041154f61915e1d8c3b3883103163d7e14983889ebb20a441585ab1d3e15c43014f55822e3d527adc18b07113d6610882011e0a3d5e2d5882a9eab046408e88231ea712e42e94f519e0e0e327a7c67d0e161caa7a6c3fd10713a7e4148e9f0be53d2e0df87af0ba53c4e41c82e91e253d2625c851f0bb93d1e0c581729e8b1b8c7a1c2d710613d060eb88289e7f20446ff4f3d9046214c79c4f3b87fe20e279cc01b10453cde418863508961d8c34086569e6b209437e84f49e573cac5d74f299e522fda799cf2b17613cc67958bb29e5f3ca45fc4f2d904a1bd427284f69e572eac6da8bac9e532fcc6dd8bf49e4f08041048e249e4b20a410481d69d8315c47604f23902220ec1048f0e9e43082441482090402084441585ab0be13c7e41388290fb21f4c2ed85470be53b5676a8bc29e3b3b545e24f1b9daa2f1a78ccc110702304a78bc389071633247834f158386209a6a6c82509ea13dc6a68d051b393c4e1ea83f89e23204441d82011e1f062c1164f0d9b6a366a785cdb906553c2641284e90dee13da783c37506da367a782c60110553c0e25484bf1b393c060ef88289dff1c0441c82f910653bf6413839703853bee348868b1df3098c4184ef79076104c76683751b3d3bd61dc81b09de70fe441c4ef189ce033c4154eef8f5e3bb61fa88389dd70f5c1fc4ee984c220c2773c4eb09da3672772c83104be21fc1314ee384be20c2770c2cd058e366a76fc2cb0586366a76ec3fb10713b6e3d78ed987ee20e2712c82b105216f47124ed78a7e050c4144ed5977e36dc5e04e778aee39da769c209045d3b4607e82269d9f339c0bc4ecd8826338420b4ecb832a0732764c823010a048c00b4ec78e223672762c6f70dfe3672761c80910753b062b68da09d7f16ac2ed4ebd9bd212cc25780e31d77016c4114eb98fd222cc3f24eb78b56176a756cdb90efa3ab275ac83b100a359c4054eb399b2367a758c6d10d923672757c035089a208a756c6430e813aae14f83889d53338c1c64ea79ab23a966818d9c9d4735646ce4ea18e0a367274fce711d3b14f46d04e9b899217c274cc7530eb6368274bc42f10453a5638286f50e513a4e3e287bd10520ec441d4e9185f60bdc391868110653a3e03f81c29d1b0be41fa4e8b85e20bbc412847b10653a2604280ba9d0f146c2888da09d0b04ac0b94e8387b21fdc41d4e8182f239fe0ab815f1b3d39f636e86db0daa02ec01d88309cf737a403f85d69cf3106441d4e778af6056c6d08dbb1b3d39d60e388269ce7105c41d4e71905214c42d685f29cdf1ebc1d188269cdb311c62b4dad9b5a2e32735cdad171539a66d68b889ccf36b45c34c5d98ba29f2732cc5d14f5398e62e8a789cc3317453b4e5f98ba29d272ecc5d14e537766ee8a0e9bc337844fd4e5b9bc227e272ccde113ed395e6f089f49cab37844f94dd99bb2276a729cdd913b139466ec89d69c9f37644ea4e4d9bb2274a6edcddb1391392e6ed89c69baf375c4d64e499bae26aa6e9cdd312f1391e6e989769bd737ac4af4e459bd625726e6cdcd129d390e6e6894c98cb319449f4e4198ca24f26e7cdcf125d37966f2891c9c7f379448d4da59b4a242a71ecda5121137566ea88e09c77375446f4dcb9b96233a71ccdcb119938de62488b89c6b20dc3d94e33905e192a718c82f0c9138be41b85be9c5b20d41f34e2b906a0ed2714c8350765389e41682429c4b20d40d64d479a8e1bcc6ce4e238e461c946a388ab1b3938860e588269c3f208c00b8849003138762f381dc9c37007c4114e198b56384c70bc3a71051385641583d702ae06ac0fb4e138b5616dc708c1dd1051383e1ac8e089c1b209c705c5170ba5382614d818b0711381e4138209040220a441585ab0bb1381641c83cb069a0d0c6cf83dd07f9380e0fd81dc9c031d6c3f64dff8f761f9a6fec09b00fe0b240604dfb8a6a150c6d04df990621a1434888331bef08d412d4df5822e37ce0c281729be3025c01680c49bdf0dcc1bd8d9e9bdb209c03f81c69b5b2e0c6d68b8498bb29bc6d58a709bb7375c4d88ddb18b9379e04e809f1052366c2668db31b39375e6e98dd71bcd376e6eb8ddb1301374e6f58dd312c1375e6e98dd712c937ae4ac895b1bd3020c41284bd0112208a6f3c97d1322) (ReplayFast.packedGroup 6 0x379a8a8c65b1061453e6da82c0a29b105441d514b83e220aa8a4c41b107538ae7498e2aa28f197441851459b721d028a1c429104545060e28826a27f0ff441c513d89ee209289dc4f5104944e627d8824a26f10c44115135885a208a899c0e5104944c62ea8826a25f174c413512d81ce2092895c27d106544a66d982b0a24f00744115125802e208a6d3cda70911448e32c88309b0f195c4184d959b2a361a73bc1651ced44860c581729a47066c2de88289a4320ac6908d230c05447e0918172a23b05dc0b9815f02ae332c6cf511b852620c288cc2950711445e3d587550fd944563338832a2270214741c03301753eee7dd8e8310554446048809b1b35443e6d986aea21b20c416a8df7852600cc6fb50938f161e3441f4d879b0e424a84fc4f51f8234fc6b2909ea217209c2578e0ca21336ec1a051078ae21dec2c751058b563eba6eacdd511e941c68388a82a20741c45425101a0e22a1a87fcad315a943f65698ad6a1f72bb457750f995da2bc2837d06f15f943de8378afea0db41b45d2506ba0d62f32834d06917dd419e8338bfea0cb419460350f5a0e22a22879d071151543c65698ad8a1df2b4c56d50ed95a62b72875caed15e543a65768af4a1cf2bb457b50e5a0de2c02871d06f160543868368ba6a1bf41b45d450dda0d62f3a86dd06b17a143668348bf0a1af419c60050d5a0ca3022869d071151943468378b04a0c7418c61c4de19bc2283281dd03b185141868308c2e9bbb37745134ca3821e04846cf4caf995e328c06050cf90720f5c1fe50cd8db61faa865ccb10616366a864c03b007a195a863c06302e5431673783970fc9430e41381c31dfa39bc3f250c19bd212e405d8031104542fe28f85171046016c74250bd8a3e208a6a7c83b1a9e354440450bb8a46147c75d8f46a173112c22b882300fa02ea85bc75f216b16942ae50b38f761fb2858c8270bb634242e95079904e37a42569079038542be2278441107d42b63f690ab8f7620ea854cde300c613d2853cf53104d42966c38da09f933e4427b88231bc63f22851c08b1b35380e7018828a1430ea41e8509f9a26367284ec72709ea13dc6b48f02a13707ec11650998ebe1d9c1c4509781ea030463f822ea12b07ec101883b10521eec40450939a423682848c7dd0ab9423e41385dd1e92145c7428822a11b36546d0508b907642261eb882aa10f342478250859a16343c782508381ee01fc05d4c859dfa321473a50818b56177283fcc711b353f263428fc9046a20ca83ec4db09ca367283dc5251d5941d60ce9074a0f3048c41150778b521694116507582223fda839c42b1045392e10586231051376e28e85171e2938e613282691079372e1ea84169bcb17744134da5904a13e47c88de91046048c0e64ceb8d121a147ad4dd99062048c411844b0ec619626e8cdd1131937766ee8de19bc237644ef89ea9ba337446758e47131d37466e88dd511ea36946f28dcf18ca37346f58ceb12e937566ea8dcb1c6e22dc45a8e39118e212c4644dd99bb2376c724899f133a392c4db8871137141c653f818d150141be837882b15f6080c57c506fa0de20ec57d861f15f141be57d821115f141b65d08db3174541ae41c906b104a2f2417d8bcaa0d72f2c77f8bc8a0d32fac6dc8beca0cf2ff48138bfaa0cb300c6de8c04a0c7418c4158839186e3a0c61a5063986e3eec61a503ba07620e2830cc2b1d2630b282fc195038d41762518d9ca0b73c1c73c505980c605da82bce6f07e94156225851f0ab940161c481790716332c0889004a0a72c7c31b8b20a0a30074007800d1079413e04a80971079413628b855ca0971eec3f550498be220a2823d00b1ffd41162d881a71051410e08981291e0d41062ee8826a07f3104621503d8b5620a27aac1171eaa209a81dcc251cde309a81cc83b1f3a40843118228a06f07dc4155035826a04c441e5033826e05046cf5031830e045c0bc502f831605e2810d021107540b667a883e999b0e2c6668388a057284429f8a12a05314ec41f4fff9ffe05e2813c35f0eca20c2812c4271045408e10081fb040620ec41490218f76406a80fce93203540766d28de4a037202c41d5019963e19145905017965a2cbc1258255107940560ca8e20a01b4034804501390720bc41fc5011898613146ce500f831e05da806c833112a19ba805c57b02c220aa804c66b10653f76403883a9fc33f847ee500787160e246709005999a367a801c82120031a2c3914fff90a205da7fec7670ebe0e327fdc60f0c2620ac0ca88289ff315dc2b6818502f13fde0e488269ea7147c7a94ff580b6044c0b94ff39cde0f2c75c4fd781fa3f5c76f8fbd9f7a026c05e4ff18e261c9a7f7c82700f239d27f6c0c70196366a7f5c6db1d261faa7f4c8290c1217ca63ac82b03e631d40fb4fe7827a04cc6cf4fe587f220e27decfad0176219c7de4fe38cbe198441f4fe1842618444154fdf8de61c243934fdd8c2a20a27edc06301c53f6640587b71b413f5e048807701853f5632886531eed3bc60668ef11b353f4e3938d4f0e45318e419827918c60a027e8c139027620f27e7c4ab0b6a17527e6c823086222442144fcb9052069c0ee4fc98d0a1a447e3c2791065382e70588269f8b321c0ab8e1310553f0e0a38d9e9f8313f44124fbf9bc6016c02f8f3510653d5e7ab88289f7b))) (q (ReplayFast.packedGroup 6 0xa548f28832a3d720ac6919164a3d340443e190489a5734ac41f51e799123aca8d7cde3235d479641884490c6a361a8f1c1971c4147860cb8ff6a0bb12d482e51df8f561d643199144a3bb3a4c7bd51db86860d346cf51d9a37620a28ebc7791b4147567f38828a3a736842d9856d22c9360e3f28d830fd5473e3d5883b1056172408b916502f215ec2bb8da11f02473a8e8c29b1061473e3db901aa39b304c3c78c109d5b1eac3aa8eaca33f1b4c8cf51cb84763c2a8e4c403080e3eaa8e3cf811fb94716670838ea3871f046d051ab90563eec8dd91aaa37b20ac73b9164a2032cf459c9101237947063db87eca37f0d741c451bd96a22d345b38b6321a23cac5cb8b95220643dc5f190d8a3771824309908aa373118c41f51b782a6367a8dacde30b1a05d28d9c3d307ba46c641d860f105546be2c68172a35b185c305908aa35716ac8b251a9990e367c1a38cd90719469e1eb883b1f02406a8d2c82922c2459c2d587bb2115468e68a8d9ca34301ec0478d9aa33f1b2c6ce519d8e4a355c711519b9ede466614f8830a32f1a2488a519588e220fa6e7cb4716c140765a38b5ca0d72c8c5984dc196462cd287dd0fb1b8143f655390fca1bb43748354dd1954e41aa838d071152941968328a46a07728b452350d5a0ca2932833ca2d1499436e5028a169cab281450e4e4d9c9a3952720ce4121bb437486d906721af435c832d0651caf395c86a509d9fa6427272bce572076374480e4dd59baa373a723cdd51c8d374e6ea8dd29cbb375472e4e419baa390286ecdd521b9436e6ea90daa0cf375483350d79baa435a832cdd520c943566ea90d49caf375472b503b9baa40ea80ecdd5203937466ea8dd0a3271e5c32751918f9219328c7c21d0605463610e83bca3170c3406a4e37870a0aa271ec385008538fe1f783ec98cb0fbc0694e438ff6189a6e6c7fb0b8139161f583e89bd70fac1db4dd787d606ba6e9cdd31bad39766e989a69c8f391c72e4dcf9b9e268a72ecdcf135137466e78dd0a0c7418c61e5061982e4182872cc1921c9438660b90e4a1b3436460750dfa1be4382881d0df17b536b65b68daca1c72db4871510196d6438a87acb4116a943ce59f8b54a1cf2d045ab4dbf9b7e2caa876d0ed21cd3b5676a90e6a1a72a7c55b4e4f953e2ae262eca5718b93ca652b8f289bbb377451f4e539bba28f2724ce491ca5375e6eb8e4e9b9f373c4c5506f987e310a71dc8c71c7537264638dc8a0d341a460650e1a1c22f7287bd0e117b141b68368bd69b9f373c4ba4dd39b9e374a831cc3320c5418660f9060a1cb307483050d997ca436286fcb9921bd36b65c08daca1c72dfc6d64e6b96fa39aa868cb7b1cd539a65bc8e689e572ddc7344e6796ea399a799cb731ccd36fe5888dbe9b8f2c3c6e34dc5961a37126e1cb0b1b8537065848dc0a1cf2bac87350e995d243a2875cae721d543e657290f89e632b8c87c50fb95c243ea876cad121d93b5656790eca1df2b348774f1d959643ba878cac921e13c6e56390f0a1fb2b1487e50ff958643f2720ce4121fd41ae55f90fe9c832b047208aa4a1bb2aa4720ce411525436e7208a9698bb29ac62e4f2994da3172732ca691cc9398e5338e629e5f29947314e6194c6398272fca611cc1419e8338e5ea0e3297472f4e419c8241c2833ca5f1c83390452250d7949239067208a2aa0cb28bc720ce411429435650c8e419c82280a72bce41140d396e4f48e5a9cb3279c72c503ba076395a72ac9e31cad39067208e54a07739044f24e53938a394a727c9c31ca539464e08e50a03b40747274e4d937a393a720ce411c9940764df8e419c8226826e8ce411349374e6e98dd09c8f391c6e84e41931239044b94dd59baa4072736cc451cd938ee45a8e3a9b9322dc71d5061a0c2372481d50d9a1b24352834d06920c9436686c90d6a0d341a483350d9a1b23cba834d0691e5143665f490d8a0d32f9c83450dfa1be436a870d0e121b941b6836906aa1bf437c78d50e1a1c23c72836d06d1da9437e86f8bbca1c343845dd506da0da2ee286fd0df1e6143868708f32a0db41b479550df973e437a870cb9d21c141b65cd906ca1cf439c86850e9a1d2438a875d0eb21c943e687c90f6a1f743ec8374c5d98ba434a732ce6521e5398e73190f49cc339848804e5f9cbe440a838d07114b6397272ac9e11ca939364dd8e4c9b9f373c6f54e419c8239126e7cdcf1b9939067208e429b9f373c6324e419c8224b471f88f31c7938ee71d8e371195462622984571bd202ea8c3ce6f1071427684e88249eff3a547bf4e9185e23a428c2c3f5107142ee28b90baa0f312bc83c50c1895e430284ac201212942e622990b89f9f3f3c4134f9b9f3620e27d0c1171f413fce8138ff29ea73d4c4134fa99fc23ea27a4cf49104d3c8e40f8f229e23207c78851839bc611f275bceb7104d37e63458df89e7b3cf470d4ecd9d9a20ea8c0cdbd06d545fe0fc882aa2fb07cc415517b882620ea8bcc605105536ae6d585949b5336a428451778bfa20aa8bac5ff105545ce13f8832a2e30974418516f900a20ea8b6c803107545ae27c8824a2d3006441151678bda20a28b2c6031055458e2eb8826a2c317d4414515f8be620a28aec5ef1051456e2ed8826a2b317644134e299d2638a28abc66d106545563348832a2a736bc24f4de78126) (q (ReplayFast.packedGroup 6 0x44ac10a8e39042e3194068535b90463d1436280bb25423abc812535985d60bd48885357a4f2030436e8f36a6ab018c9764eaba53639f44188f6d06ba3aaa9a8d02726a14d4e7a280bb26a61b544185353a4d60df4147838a9fb70bdc7ed5351a132480c9a7d19b0e454d362da9158a697355c79052fd86aa4bf29a4cd111d2d4d1e092934582223c1a9a1c72711421ca29a0d13b1a0a44f299fc82508e63e4489d8d6925414cf631d8d9ca677017c88f5339904a11cc25c913aa66f35046a9907ca66b499441953338c864512881c5f9226147ee1a483d0a3c304448f05313967a2d4487192b917be2ce49898b4d16b62d645b4826f21a2367c5cb91fb22054cc61498388a65f3a04415532b904a11d4995532d98264824608531397be4c4a995d2a1227544364188359221948269048deea653057c81b52859f124a12993cb2f10fa2cb2992cb1f04822c82991c0791c4231cc0605321810a048c78a52539d5e112c92980baa63f0824115531d83f608aa7e5c5132081440e5999103169243645b28fcaa637267c273899ca633284c6fd8a109c4b0784712531786160c246cd531586a60e6c0929244a6274ae4880531192de02744b8530f96b622045ac530d9d5e1582985c7170e4d41ee3ab907a9c773a843934dc99b92107c71d53098ffa1cb2983c827023e3c52982cb1f0c7e2c82981c63d22893b8e8b8887b1dc54c067508f930e594bfe5ad8b5904e2099c41e52fd8696367a97dc827022e3c52971c03b25c536166c28fdca3a7474c4154d859b0a3b0a97cc3ad1f554bde1048828a5eb2cbc1288b2ca5e7062c11352f1a22620c26f3c4c91bcd4bbe6718d9ea5db3e3443880eaa5d7159c44d8560a5d31c5c6d452e785aa20c2972c44b1d5e20c4971c2d50175429669090a4a5c301fc6fe91111b3603041e692d2a5bf14842898da0a4d316bc934526b807249aa96eceaf006642f42ae52d18daa4b4296dcde322754b6688880c0a5af25bc2648970a387444479252c389d24b0a926c829104e3a7c92691c2a5ab4b3441152d383323fba968c7631e7d4b3e3dd87eca59b016c88f4dfb9bf636f490552cba22220a2964cf450d9e03046ce8db722214b1e95084bb25254b162938822a5873bc426e8db51b394b063e087ec9ebf0d747af52bf8c76443a95ec03b1dc202ea95dc05500b220f295ccbd30e322f526edc51924a6376a95bcf9110454ad604f8d9aa56720946f48085227611cc41152b19d423b0a957c7b70fdd4ab63b188309c97392c41d52ab9e8a1f92954ce9d24cd4a9e5ad826b16b14a9631f8d86a547112c41852a1894e12ec6ce4e89a4ce157c4118eaf1d114a7641d84db253a41f294fce7702ed3bd694e8d9c9d4735a47514e25991e322c10a8e251dea086293ec0fd24f94a7675087b91d854a6e34086d50e454a6691886c51b394a3e419912b1f8e08c494752978d8a1b3c83e529589ba13a47788db31b3a4a4e3629228a52314cc2b1528f812e025471c9110a51b111421f9092a51712e4411528990761ee46a787eaa50f20946ce907d094e3f02942c20110554a0e6f18172a5031b54800527f80fa42f4897527d8316089a93dc37706de367a93cc0c110b2030a93bc09b058e030293ac6c50fce355c3945271904e209436786c524e149ce04281231c4149c66ce8f0322b2344c8b5526fa0fa20ac6ce819509ba3e92936c4e909ba3672935c02d107949a625591629cf739ec03e90bca4cf1594447855ea4cb208c019823500be3b22931c82b033a055c81b51399046209425391391a2244da92cc4d324b1343e8b38d0f22bd38be4158827034238ba930c4d709c220fa92fc43f107d497658f82371641496e52181611481496626c883ea4af062c1165255846a017c89251d18ec64742926c8270b5a144c8ad4d099a124932929c085104549466b48d9ca05314dc814524f9ab24122926cd032091492e813919b2131492641487c31ab2459a7f4c5370a763dda6cac829105646ac2d58d951fd13f2e7958be3172a43da709ce131f9620aa923c8251fda44b275ecebd095e2092922c2331e15490e0c8822ea48315ec2bb8da0a47f062c117523d8a46049c413523b852a0a647bf52399aee1f92894c231225147d6411844723e948de413807f218548d641982931f2948ce3d686f90c82443a918cea123f148be4128473095a44ea916c2f105f60bdc41986db1d223e8c39188310d1246fa915c67f0e4548a67508728a44f061c1ae8390a44b2094233913909b213846ce5223907608448bd52219ab2388a7d4cfaf1f52084441d521fa336467290ec83105263e1a90dc35d10614866412907d1f09485e0598f14a42b12bc2598ebb1049484e54790451521422e306861921154846509813f1421483e4158157034a45fa906c39d04723c2a750c70d1d41482e76b8fc2a41336c47bc520781663882902ccd51b3d47b614d91eca4071d8c8e89098a40302b47d54f959066017c7ca51ff8f561d6c3f251fd8ea61f9c6c48564a3f72cbc1298b2ca3f31ca445287249f2b3e5441951f799023f0a8fac82323ea1c8c39286f30df21c346ce905d09a234348f851f59046229433e87290e2e1c14386905d09a247c46788d0d107e36742318641204947ce41d881d0f763e743cc87ec9d47342c75151f1904641cc44a9136a3df1eec82451ed8546) (ReplayFast.packedGroup 6 0x367c6d88da123fa145c28e8f14a37f46fc11752ab82224bbe66692ef071546fe8df92ab10723e6c90190c49d5749040bc4ca390720e5c7cd52e185360e228dfc6db21494aae85286db255646fc41d92cd104620e41cb92e0a55746fc41d82091052080472592aaa5c320e4776913f05ee101c4198f371b1f0e2c43f838ca55720e485286db0e464aac6b8922d10663bb4675902721894aae41c9239259a208c223935100fe1f9c86292ab227e15847dd8e9d0bca363c8b251d39d463c126fec359266138be9a78388a3eb0d6441851bfa14a4b348df88391046111c36d822726a201fc86292ab0aba3bb42d1859705ee47d441951bf8db6045c0b980631eda20cc94d8689237e20c2863d23d0a2a431c6d0877910654d568ba8d1322c948de6888d151e094796418868123c9429641c90a5246e0e5c9aa8839246e38bc1ad838d072e42941178e4b00fe3bb489f82f705d60bd47dd840719c220cc41d87810ef637f441490390f2648240908f15039a078c8e94dfd9c9601fc0fd8dfd25c2366c8e981991b76328c0e65237a14a08bc7258227246e16843174d8380fe39f291bd0a5045e20e4717807f246e48e46c18eed227e3e6c17b88330ef63aac769840707a620a41c6902706a20d1c3f38d9f0f8236c46d04eab9d5620ea6c1ce2f107248dc91c8e6f073e43143f58d83204e0e241c692e31f7636347f28da105e236c4783919b261220ea971ce2f107201fc85292371cde360c3f590c5073e48e41178e4b25c63b3c41d8ed3040220a4415918526a53b3e813838d1c961eec9048829204620ac7609165033638848e9877b10663d7c95652e3822e38ba91bc07f1cf942961178e4b107238bc03f8d71259a045c419882302f24294453877d246e4b8c1cb8efd1ed620c40e68eed1f763b3c0f3863510f2322c17582f522ca4bf44158e7724823c2c3a78e27048a375c7228e2d1e4e31cc73e90c9018548de03f8e7d0ebe045c0bc822f1c9601fc3f290c50fce48dc3d685c9039a44fc7cd81e11f761cb441591651e0a473c75192411da636248d250a5907238bc08b817300ae05e46b8822f044e01fc85292e3072e0d6c41881cd07120e3475481e10d1a32641cb8f6b1dda3e6c7dd840705d60a947168e3f054d4296117807f214a20a473e923926ce3eec6c6913f1cde0e7c86287eb1b06409c3dd8da1071a20ec6d88f06a6cf20a408b81791c964d9c100882b230a459473b839f06a244fc203838ca6cf20a408b883b1f3a1eec3f58e6f25f6073489f81e11b29429696688231ae220cc03f8e7d247242947dd936726ad429611781fb1da620ec03f811702f2323c73e8207259a208c72590a51056045c0b9805702f201fc737839f1fe61fac73b8389071a3aa474987bb22ca32647f3819b1fb23dea8c2cd230b5638826f3c82b26a73b048b24d798fda228c3f54d71822e431a690ccd51c214d563bf9354a55748f485f8f149c5f089c7178d779ed208bc725862ea6ab3bb417b8832a6c7030405d81cf1d5e4d8c2ae4e2f844e01fc96688231c5e1d7c9aa8d771af64aac85b535580fe20e47178227045e4d543af85a5259a208c69092a910514d567258d8b1b1e36343bc902326a9348641c8e2f0ebe4b344118ed31a4138be41c92cd104648fc7258e2f1ae236e46ba8d771af635e441493531076379c3dd882b0fda0e5c7b591851f76079c17b9023205e20cc0888e051f314d4e91f92cd10464d4c86287e5227e3bb420382f7071a20cc1ac8f36a6a748fc107820d00fe1b549a9883100a63d1c0bb811102c63c1c6cf834507194d6e7f2840707160e3436a887f1061379e414807f10761eec3f687f1072e3dac7a28eed1f7603041758ec31a9e1b3c3828d9d1bce16ec8244d799af235ec6ba92cd104601fc85283a1218a3d14060936722220fcc6db8cbd01d644b46f1935a9c5f20e491f8e4b00fe38bc7698201105220ac6e687631ffa20c4203837506da49e49068d8f1b1a44fc8b2839f0b56348c78381111c4148363b18831204e20a474e8e991b6216e46cf9161073e049404f8093080248341758d9a9b9b20e491f8e2f040220ac76988291c9601fc6e68d8f1b1a45942d58d2326c639d41cb8e6f218a1fb47a285e5261a02ea6e6c839259a208c91f8e2f1da637348628eed227e3e6c17b84070e4620cc344838a9b9b20a474e923f1c9601fc7a280bb1d5e37342b087cf1a3d4aae75792e5255602ea68fd0bb247a145477e92c11b4138be91f8e4b00fe20ec71787631ffa42644188c93193249e414e8c7f1fb220a43dd8d1f1d3a3a648b3915f013216e441e882b00a605740bb4fd9812e20f4029817718d24d640754e2f907648fc72592cd104601fc69088290f76347c6e68eaf25ca02ec7a287e69a3f362c6c690389b9b20a403f87831d3a1e148af8d0f0ac2373468f90bb26c6348c7174d21a47e392c03f81fb105642941d090c51e8a030469093672222363c6c683f3197a45d494b912ca14b3bb417b82eb05ea20cc88893569a4307ec41d8e4b00fe03049b293671f7634848528fd8a6cf44fc7f283a105d644429b2c0c10176073c75793630ac14d568ba883305ee4d529b1d0bb247a38829b0c2932131392e1088e4aa47335d491c535f83ce05da9aec44b1b0d319611b88309c7331f47a286d5018202ec4188c6f18b200e4935828b251e)))) (q (q (ReplayFast.packedGroup 6 0x20c4793913b1e5a4d8c78187c3193e49f414c872a993f360c3b187e89e4f378c8d781730bbe160c2779178a6c7209489d8f2d227a12fc7818ea326c53fe6791882926ce045c40f8d75104a062c408883b11523fcc89d8f2d1e061f0c7908d59243649f43954ff39bc611ec0b953679072207c0c58227022e204441d82011c96206c9b38f231aea22a471f83a1073e0e5c7f98fbb1fca0c547fc8f47205e378c635913b1bd238846458f071e2e363c13b883110661a043958f27193e328417e830105fe38dc6f582a51c56325c8a44ff99072207c0c58227102220ec7f98fbb1fca0c546ba8e4b0402045c71f8397073e0e848e98f2310522094454881b256646147108ff9106611ec796913d0bf631b46458c8d1912068c0bd8c6b2196486e340921b19d5432e08b883b041a083c7258829104a062c39590cb19660df41c08da326561f0c6ac90489b47208c028883d1b4600a40a88f39204e0d7441886371b0e451c2ac84510a9e34bc6d58f7699670e348a490271d261fa2636c833062a20ec0c593671e0e367c78b838d1b1e31b434490270e5632cc7938ca118ee0bf494c830102de38dc8c08c9505493c9e41d8f27219606cc8a4918d231e38ac64e82fc996720c499586351aaa451a7fcc117103e20e440d88a9102220ec0c58d751e4620a48e9820f041a089c72582011c7e0e7c7f992b31c423eec7f28315072e0e844128f131ff244ec79691691916068c0bd8d9b00be36d49508822a2d33c1c78b838d18da0a3414c827704ea409c395817b0fd245a43e1933e9ff3378c239817b19163c5c636828d04ea45a27f9c839103e062c408883b1aea392c10081171c7e0e7c40d8ff32566207c40d8811107620e46ba82010316392c08b8e3f073e3fcc1cb83a1044e4d9c7918829230a47ac7108f0510ee05ec6358ff919123c1c6cf8f171b1e0f4c8c0831b10623f9464a827319661a347ccc2fd054a38dc1804ff9822e207c0c5887702f616142bf85710b0616047fc82271e4620a46ba8825102220ec454881b1f32101c7f283151c0a3d6c0a8919b04ee00f474c85690e56369c8048d2d1fd138162c2858123a63c8c4148d75104a22a4813835d106238143f44f999aea20942c285810316474c79188291152206c1c68d8f204e20c43f48e058f861f0483e8ec10c7245129b3c37526cd3fce08b818b1e8e40bc6f1913b1bd247ac0b2815b1e0e367c9b3c347071938fe8e78f151fee37a46ee913b22ca378c2c18172a3a73c8c4148d75104a20e440f88111076062c454881b1cde1f2c776913f239e433c77f83d3045a49f4203838d1b1e0e2c1a3835110621a3474b8d9f0e56474c4138f151fee322c959902ea3a7392c41585ab0f5a474c7905135a02236749b1c7c31e4138e611e8637106146de0aa91b6a6b720c473b85790aea18cc41f8d2f228d4bb641c83cb0686319c89f4fd9a2ca3d748234c6787a6367a8e5c39f239545a68b48e1f18ce20f281cc0f7044d472e1a791ca9aeb207c0c580f7044d47ae1168e211c9647aa8c2d1850b56209a94cc8311c3645a401e86371b0d3a5e086811b1b3d431e318910e9af71f0c3f44e359e66399c80ed30f2039360e0c88e4986b60e226efcea30e5137760d08d231055394e6f08e531452377450888751425374e9828dd3137226dc6ef8e48a61f2dbc9878b70a59b2ed436e8bb69bc337846bbc9ff247a2802982c8f1260a20c422b88eea60b23c401f88ee9bbb288c6ee4e499cba392292ed25d260a20c2971c39f25c542960c590a51aee089a9b2c3971dd9429685293650db6328c41c875f218942969b290a5259a20e417d8eed0ebe360c86252cd83164d9441c90a505f63bb43af807f259a089c41185a5218a38d47a280bb1d5e42dc6bd90c69ac3183c31752398f721f9a9b2c18b259a208c8529365045e392c41c82fb20ae3bb47f28397073e3eec36d90c52472409c1c4838d088e101c41d928924123f746b087632406417441884d1052620cc33286630df23a5c6869298a6cb062c852807f045e20e417d8eed1fca0e7c7dd9365204e35d41c4838d1932324c203883b241240e441482070ec620c493c829d1fb14d96852818b00fe20e417d8eed1fca08bc72593651066018c0bb92ed01d6323c0f38c69218a4d6c71c5365a14a062c03f883905f63bb496693651cfa43129b2c07f03164294332866310720bec91f83971cde0e8486287ed1aa23d1469f935b018202ec41d8eaf0f7620a4888936526c636dc2a291351b39469641c8fbb05ee3f92852c18b2149473e41c8fbb227d432658f823d164139164188455088e487411a88229baf3c1c41d4e278142028c6cd52fd85360a7c3914c5f9f1a317c896535383c61002767c83905ee3bb2984c3cd0fc9329605d80c3194a31cc6cd4e35872e39bc86287ed1e8a3624744505ba0b620ea8c9d1930f6a38d2971c12123fb0d5c92251f5811a3c528dfc8231a0f08d489251e38222478a7dbcfb710f644aa89ad1351a0e4092852d0a5237e20e436d8227045e392c65190c50f4218ba651c8391f463bb28dfd0a5107246fc65183971dda1b6c7178e9123e946fe41c90a50db646fc9169351218948b641c922d1dd946fe85286db26a2429441c86db247246fc8628f9b1dda44fc17b88330ef6089c2cd87231c5e01fc7488689106233341c5834f19c2) (q (ReplayFast.packedGroup 6 0x13443208d0d1d413b262d2862e9ec3444405f4f9988ea44ea691c391068a367a7ecc83b0f7645ba8e9c79f1bde363a788ccd919a60e42952c83108964a92759cce31d654d9e3b1909926a220c437e829310653c8e1a288309aeb062c408883b1aea3c8c41393671e22082441482011056474c40d8fd91a463e644118f611d921f0c2f291eb247a044409285611e0e112c6c78830a3d7209c4128f471c4211cc9598f2d0df64a1a7b0cf23104e207c6ba88250316204441d88391f32208c7ec8f11040220ac7fe8f61080e20cc89f86fd08ea0e7c7c8913b1e0e17dc2fc8de9022247aa764c8111076207c4548d75104a062c41c8f23104e3e644118ed11e2208044158fd91a46206c7648111024a3c1c1c68d8f07164bb44188f370fd21a3422588331cde37646c38e8d1a9236943958d5520f93b267648ff7230e1fa27ccc81110763c44100882b041220a47ec85b91e46209c691818b107235d441293671152447c0918f991d9244543f48e6f1dda450477f92b2a22b20e49b3818b1e46209c091817b223e204441d8d75104a3c44106820f1036409c3b1909924963ff47b08e991d5220c414e828f06ea20cc3bd91cb1b3e1bf47f9911502b244ec212823d107a37a470f4ec9904e0e5c7fb4f999e46209c40f818b26ce447c7ec881110763c4410488290402474c6ba87d30f8617947cc85890b1a15927ccc8270316447c091817b10ee20ac2dd88251e5a367437d913d227617e46f491ea9fb3207c0c58811107620e46ba88251e46209c9b38f11041220a4100882b041a083c72591d31152206c7ec8823223e048c0bd887722f2459427284db1f76473c7f28f6b230e0e7c77f8f990fa61f0c83e8ec9227637a41138ed124e6352c64591689d93208c23d858909de1634419855d221e09047578ec89f33461c88f8f990fd211ec6354fd9903e062c408883b107235d44128f23104e4d9c7888209105208044158e4b1152206c7688fd91c7e0e7c1cb929f22be1fa42988ffd1ec23a642a685471e0e20cc0888ff3220e3d1a94fcf23104e20e440d88a9102220ec40f818b1aea3c447258201041220a44128ed11fb238fc1cf936710561f0c3e0929f1f763f9477f8f9109ca41f4950910f227618ec23981731062044499ecf071b1d4a7e4158f0522ca139483e92a10df6443c3238ec1253d38fe413882b104a3bb489f91cf1dfe101c7828e3f071a363c1c58ffd09ca136c088812510624bb4346844b0fd2361c3e1933c9fb320e473787cb0fb23bb489f91cf20923bfc2038f051b1e0e2c418868d08961cac6c38d491d453c8e9b3881110763c441048829040220ac7258d75104a20e40c585ab1e463f6441191551cde1f2c3d591cf1d3e3d748b2900b02ed3f6641588290b5620e492685df1cde1f2c3d591cf1fb13c8e408883b1e2208044158209105216ac6ba882526ce392c41c818b1152206c25c88231e46461c926915b037e3c9c7cc8f2d0f863c0a926c5171d093e668c3911f072e3e643f48c6b9ec220ca791c2011056082441485ab104a392c776913f239e3bfc2038f051b1e0e2c277883106261a347915367902220ec7888209105208044158e4b1aea209441c818b11524d9c8c38c6b1b720e7c1c988271c0e429c2d584bf1046493478f915b0fd2145c3e190471e9d31ae9b391871bc6207c408883b1e2208244148201105635d4412818b115231ac2d591551046017c9b188329e9f41f48bc5363904a1bf41048829040220ac796913b227a4d8c78187c31da23c847c4872b1e9e132c29b86871eed455625c851f0bbd31ae9b391871bc6204441d8f11041220a4100882b1c96474c6ba88251072062c4548827072e31ac8aa913b1f821bec37e907d10661f0c7b087e8a2ab05c441388a91056461c41c8397104a378c796882922aa20cc37e93411a95455602f8f6110461fa43e192a09a97207c41c882b105237a48c28827072e461c408883b1152206c4198f990fa61f0c3e08d9d1a96455474391451b423a746d885651e2e162c8cb51458f0245128aac833104e20ac2b8877b23d6365c8aa4f999052457c3f4854d0a62151c8838e9898d7204441d8d75104a378c7888c6b080e3c1c7f28f991dfe37a489d4c6b9072207c0c5822718d6204441d8f11040220ac6f18d75104a209c7969367072e0e848c38209105222a440d8d8f07163ff4418831b0fd21a3474987c31af6208c02f88511ffe20cc37e913b0e564d0489e8de91b3a13546a58d8708a2110c9ad91eb1f76325c7f24d7b9e5a209494392a10df64afa7ccc827022240bc6458e20992f20ec7108ed119163c5c7838d8f229232c464b8f98a6cf378c408883b1e2235d4412818b1152206c776913f1dfe101c6c7838b106209dc189868d10663cdc4118851227637a478a8f23841220a4100882b26c61caa7eccfd91d3d4576814915c9e23207c0c5822ca3a7474c788882aa3a7207c0c5822d23a63c8c4148d75104a062c408883b26ce209c2d58e0722b63d548d78f2d1e061f0c2a48f88a6cf204441d82011c96206c0c5883923a63c8c4148d75104a22a408b93671dfe1bd437d8fe51dda3eec2038397071a409c6bd91851e0a41f43e187e89af737a46bd8d9d20fa42142dd923722a54d9e08b881f102220ec1008e4b23a63c8c4148d75104a062c454881b26ce16ac7fc88331ebe) (ReplayFast.packedGroup 6 0x4fbe41493ef222246c49f653ef81823eac7a28d2ca7570e5c0de83a11cde4fb48dd91b10db64eaa9f6c62f031a08ba76fcedf273a03029d5c7eb1d264f9a9ced111273a4eaa8f5d27923d602ea9f5c7bb10261faa9f4c213042220a4311883aa7cf20a48888faaa7cb20ac41d83d724c6416a9f1d02f03163acc1c653e19cde1f9491f80f7044a4d9c41253df8a2e4ab29eece6f072e1fb29c8d3910a2e38829edc4b90062208a690ceb31a414f662d290b70ebe14946fd9266a7af1f0c3f35151a2a220c29eac47b227546663469198a7a700ec05f4ca79e0e416c653914c9f6f20cc6748fb6a32b119c8ca53d187aa20ea9e7c18b02e54e3e41d8ec3116245b27becf7d10713bfe77f938f10494f360ce81cca3ab46cc8dd91d4a7973b1489d53c99dda4f166f193c4a78f182441453c59dfe038489d4e8b9d160bc489d53c3968a4c9c5a153c1830e045c0b953bda77a20e29dfc839277b0bbc77653bb9c9608aa846cea121194ee63228822a76f15749dac18d0b4a089a9d9c3d720413a7e3e08e9ea76320ec41491ef0f763a8c76153af831a3fcc23a8123104546c61ea83df2361334e6698c891b3d4eb622590b69b23364476153ab9b36444404f91eea75332ec8955129859a022c1799128a74f20ac760907d22f222748bb53a59076424c41f871322dd4e8e0c88226a7430f5c6f3539f8f9a15348af4e2b8f8638aa9cec09323dd4ab601992ad273700c49ccceaf0ab94e5e4128eff1c3d319e342829f25dd45ee8bd914d075e319a9cac68503163c1c6c74fc99f9220926d2cda50e4537866f08a3a9d0f378451c4dd39ba63a1a9c9c70b0e1e20fa9c8c52d104604bc2948826a71f0bec41c5051852e4142963c4a7258d4b2636292c89c7f38fc41d4c819902209a991d323104d427e84f8824a10342044135375a6ea20929b8d37110494b1603f92c49d1f3a3c413538d85f2415a8f1d1e3104d39162298e44a4a7114c92951e1a3c2209a959c07f25654b7601d92dca0eb41d441352e5888e4b92919c6cf246549ce9398826a50711cc9415313a30e4c4a8dad23d236946be91e91ae9d5b14bc756538b897e4e263d6910ea67b062c99e538787b610029c2cce7227d4e0e3dd87f0a70320ac10083d7206d4dfe6ba87e4a6fb409c3af8e08a6f71a049bd8830a3af1df48eb537b86b233aa980c6812601421e5a48b4b210e2d129bccfad05ce0bb488853778f721fc26a8cd510fd9357e41486091abd3d9e41184b908963d9a6afc5ab1abd3b1e3848ec6a6eb12e423a913aa6e704644115053a64a414c4195371895e44ea9b7d07d243244f437b8f02a6db1d8c8e88831053e207c37e909ca6d71d8c41891d105260a7c41993698dfa1c8a68fc19307114c363b187e4a41b20ec1088e729b9b2a3c6ee8a909a5f20a40ca8d2e9d4b357c7529160a58b209c6f4807d258a44ba696ce93078e1faa843cb43264e41aa8a8d151113e448a682cd05210d39ae73590df172a466e7958e69261e2d7a702c11f025e15928f7d1ef105131be6378d9a9abf457c6af9160993b3bfc18a8fd299df361c6779146a31f03dc07e9250992b0614113518199ba336473c5299a2223b8405e4fb1904a3e347d882f51fd9451675780bca283209407b91409de3267c4ce931b1de220aa834cbe120d2305272cce59228931de07b913c9a5f44447d552a59b0e4a9479cc2411045436652185731481437e5cb90df21ee43626d1c4b11b3932ce0cf8e20a197157c44c856098db1b143678d9c9c5741f44154e33906220cc11b8e329bd703dc852525d904e149c25c912ea64b4c9492e8822a1b32f8c86c4e379d4220ea957c751255d484e5478a91242616dc4154ca18b66456a724c1911c9142366c2908d1fb943965f190e517c241a27f1c5370a763f8c74e4f1998363c648704c9fa41628427fcc11302ae05ea64bc5e310514d6e0fd822e9af737a491e85cd1e29465e6f484af1ce936c6304860f10520e9c41d4c819052065c7108c811c213d3e7a7913a9cb7017c4114f4f9e9e3f02955c177024a4aaa910cec52279340e68192210e493ace6438eb298bb3cb441292a1250e1bec89d4e41904a1bf423d9251a27a4d0492853059e0e488a989d02707961f928fac827024647d2966d2cd18164c4a880cc0b259a44026bbcd77260a390286bd3051aee435a72bcd77260a395a729ce5318b93ca67298f289bab4c146ea4e47a60a391a86ad3051aee435272acd771ca9374e6e98e5a9cbb4c1472e50dfa59a437a86dcd7721b5436660590d8a0d3302c83450f7a59a43da836d2cd20d941969828d7720c943766bb930521b945166bb8a089d0f35dc5054de19bc228928fad1f5104d4d8e28f90b69e9f342c6b28d9ca08f20e48d9913e9e3f37a425c8f14a4a31c8c7e987270d9e4942793c2111076184c307882903f620aa805c62f1c9648fa902cce124093d766ee81e31bcd4146411828d04ea09dc828529f9cde3eec76e4e3f9d4236743fa8ec29d373a6c4144c6b90521eec738535d906218d49ae516982e605e46308c8f1079352e75780310abd3e267258f8922c23c146af907c9c3f209483e916aa28301fc89651158d021caa6f9c05f1be54d969b288389aab15bc2b5883e9b4b409c3d18e2e9bb33a4c3dd8e78a5db377478251eb98fe49aa82ec8230e0a1c3482e9137204a))) (q (q (ReplayFast.packedGroup 6 0x169431752aba332062c95593cea49349246878d9ca7c71a2c4184fdb904a44ec7ed8f84a2530e848945307904e02149834f2b96663cac5a78b629d3f0f5c89f4f438db23d0a942c20925094eae2d0862e9f6b1e447da53d5904a1bf49ea4f57840e07fc7ab5113a226209407b93aaa26b082489a88289ae720a46b98e9ea7574eac8a65113a2264eac8a65113a2264f8c41983971cde35d43f293130ebe1d8c88d8f5a9e8b3eec1eb8f04998f20ec4148cc7031a3d12889d3e3037e070473786c50daa20c407b88332226378c7a38473104600cc8df5113a226455493253e18dea3c0a889c5c7213d4e867dd93a09e8b082411653e3a756453407b93e2a6cf1a14391514d8316089a859c80f21654f8e1cb93ab037a06fc1d081c11cde4f8c2e684af097e12a425c88230dfa45349b38f4511521b1436a8f03106236dc88993e1222220a4784883b1d421eec39387ed204e33aa784d36711521b147818f09204e452c67592509e13452c89e8f091e5a31ec8448fa4a6cf4d9c6ba87e4a6cf062c6ba9366a55b2044918514d904603f4113914d031a20c4956876301763d147b1914b22794f8e37e93e29ec73ae43f4883b263e3d8c71553e3837e452c89d50ab83f608048558828a31f1b6c3f24c7b81fa12fc63d918f0fca49d438f92971e0620ac6b6909498f72044454883b0fd208241008e2b9c5620a28a5cde308f63d1a9d5c81f2755357e4128d5f26dd4b0e41592c3229549be76290c6a6c70f4c7f24cc7905220ec10493ef1076331c1e9905aa29b0b448894fdb8dfe41f29f7c8291c223f9c9058564a7c302fc019937510454eae1cb8e6f27561f9498993e126d61d7c7ad53e1872e4eac737930d10621f949f093ef105206fc0e0923f104a3f6c4198221217e402c648859b0aae323c0b9805b00a6015c901914d104612cc268923323e208248fc8d0d1c6d453693c904f051e42629f0c39704464f849d5d3ef10524eac1cb81bd07420704737914d0db61b5436286cf10624d8c1118fb901ee3eac41291111b6e3c0c937916b1dfe3f928a6d14d27de20a41cb81bd037e07041cf8e6f18f63c047d58e930fda35e441890271e8a1d6c6fd86db017e4f4c75780331046147c2b3859b27c531ee7a282230db603028a6d3ef105206f41d081c11cde453411181d303aa1b6c7a2882918f6380c41550ad9fe620ca8a6c1bd27de20a49d583a1038239bc8a68fa5222232dc1fc514d90521b6c8888db71e8a45340549083215945367a28c7b8daa4b2441885b52226208c28f84ab0bbd42b636286cf1ee63bfc77953efa7de20c41cb8e6f0daa4c329b1cf4526c54b063a992c09bb3378c0bd4c91831a166c0bc4ca98ebe1fb29f7d3ef275606f40df8ca91922392c317859b205d324681b860927d932a69f793ab072e06fc0e08e6f195232446ec818d0b363d1c91f8c61215a31ec90a86db0fca1fac2ab855509a217a42ef4c7ba3d63d1416887e51b4a3bfc7f250ad99320df484c90ac9bb332a464893ef275606f40e0862f1c96184c3048fa5107631a46ec86db0dba31ec93c4dd9872e18bc72593e098f731ec05d837d24d532a69f793ab072e06f41d081c11cde32a43178e4b0c2618247d28dd9229a433465c9278995306342d28d8ea7df4fbc4188397044a088c9d581bd037e0e7c7378ca90fca4c4c9f5875f23921824317859b1e8e4df47ad936d269e4dac77f9140995332a4304862f0b363d1c07b8de318de3bfc7f24c6f904a4a5c89e536d9bc6035c41284e7227a3bfc7f24ca9844608947d28ca90f76184c3f6862f204e1d7c2cd8f4726623d6c6f180d710664db44124ca9844647247dc93e4997332e46548c6ea39320ec81b91c9105547ce3f685eb0ac947260ab933ca7df0e5c73786d526194eae9d58831072e39bc36a930ca7570e5c9d5822504463eec0de81bf07420e7c73793ef239247cc80f862f2362183c4158d211f7234ba690d3ef072e4eac737839f037e06f47dd8223044a47248f9901f0c5e183c4158829236646c41d081c11b1e34849c891171fce482c2b2920321320a4c8cc883301ee390288bc82922223c0280fc5a51b1e407c307859b105634860bc8d211cfd407e2cd81791d663844749901f0fda1d6c90451f39f7646ec3dd8f9d0c5e1fb48f98d8f0eb648228e4d3ef072e4eac11281bf1cde0f5c8e48409105646ec3dd91ab1b1e18bc88b87ed0b421d3475553efa75608940df839f10760f5c8e491bb235618bc2d2859b1b1e05e40ad8f06a39320a41ea83972756088c0de83a11cde47246c78fb922223eaa8e4c82907aa06f41d0911123914eae1f98397037a06fc1d081c1073e39bc9d5822127de4fcc4188d8f080e4fdc9fa8407107608847938c7d24f23d1488887e5197a42649b5912c98fb1b7c69693eb015e3dea793c2211d6605e42cd8f26a7ef4eac9f7839704424fcc4188d8f080e20ec64983f3037a06fc1d081c1073e39bc9fb87e526261fac9f583891d260a3c14e882926d644b462f8cbd03d231f4415883d0c22389c3178f7b0b364f8a9fbc6db24f2444c411851f27ea444496483df095620ac2da85dea7eb20ec7dd882923761eec7ce8c6b0fda1e4474c53f3872e39bc36a930ca7e3101c41d53efa7561694793cf270c5d4d8e05d911300763abc9b18822a7574eac0de83a1038239bc9f791bb27d9) (ReplayFast.packedGroup 6 0x4d6a733ce6727f537866f08e64a7f34fe47324dd39ba628da755ceab146d39566e98a349c9b393472a4e699cd24fda732ce6518f9398e7318e269e5f3cbc7134f899f1220aa805d00b22994fb69f6822a9ae740047175037a06e20aa8bdd17b10754b2636d92c8a4df34cc9374ca7994e20ea80ad015104d3d0e36d8f42994332844134f7d9efa209a6b7cd6f1ae53d2e91e8f4a9afb35f46a45415a82a20aa9ffd187239d472e09691caa5a74b4c4135233898248ca82bceff20ad369e2368da69b9b290c0b28a40a5eb20c45a292f51b99506e5558a31283546e63ab85250ab947c636d91f099e30dc46cf51f1904613448f891f919e21c5c38991b920b9462e8c580d0a64f2d449938b449cc339849ff51c79d42471a9fec83327fa499a71acea11b214fd64138ffb1bd93f6636a87e69b2320ec3dd8d911fb14fce91e81170ac1434686893f29b8f371c9fa4e6b969239aa6e4cdc91045466e8cd8e3520d136b6309862e9c67485481d4d49a30e3522a0bd41727e94be604d92f8a327209c28b912e9a9335248c98e32a1c7438c6d6930f16cd437e4198b7121bd4b5e96b8d9d12de13344b8541d98da1faaa0dca4b1cbd36366fc88229e6737048298b4f16ca2d7c8cd8f3320d34fdc9fd90689b17362c6c68f9ca5e31d7c9544f439e861b5497854198d9648e2a0bd0e91b8d436e6ea90daa383368474c91c0a82b03240ae917ea48f1d8c36a87f09d6b392c75a5277a4ee491aa09c827024a0e7c78a54119a9e367281bce7f1b3e0f8c81b52cd82464b3262dcc5b10794ff67f1900ca10f07440a85403831a048c9664d078066341a72cc6d7200139467288e58a247451c4489122a1bf4a9c86f53038eb24c0a958c83b1a0a4ac26aace2310754ca61ee9328a45b1ee43f34feb9ff641148ad4d4785920b3c7f64e239c461c9286dce4d21f6436c6bb8dd0a42b393486d50e59bd212bc87288330966208c02e883905ee03dc7c651779d8245da836c7ab1d6d44562cd8d609d7b290c0ad8a40a1cb062c87284a5096e3af488a906d10761b6c90a91350de635d47778da50fc9485607b822ea1cb062c25284b71d7a4394836883b226a1b6c7ac8d7523f1439677f84a5096e3af488a906d21ca1b6c41c9215045e08b406e881f23f21c8c7488ec7233219f434388311a8e3fac7dd83f307123694916834f0fca49d463785c51b3a166c6b48707209a45dc2208d549fd708b440f8e7319723faa6a3c22d103e20ec1eb8e7319723faa872cebd222a12dc2528839031620ac836883b07ae080436d822d103e47e47638e7319723faa6b0c8191ac13ba6183841c99af335c774506d8db64ab288ac18b01ee445287bd0f720da439288ac2271d7a48542598823096e129488a937b1a8e20eca019086a22b166c1178e4b103e18ba6a3c8191a8d3af675e8838a8070d64418834d1076500c7fa8fe5227e3c1c77f83bf22923b1c88a4dc39b864ff459c940e9a8f3a849188d470e4d445636b9114a81f37045a790531cd72da473551e9905247a46ce4e6b9b5a39aaa06cdb91b3d501e6438c89206d421e02d9087280d40fe79993fa9e333c6481f4f27a1d637166e28f26a817290c9208a409cbf397c9ff50d3a1d63cc46e28dc31e4e434a650c5131941502682d83a51b3d501e7fa8f50a80b370c9fe54039ffe3fd467391daa80339fc0bb50d3a7fa437a6bbd03b20e14b3602d8172a10f04a40b94f59841220a46b48d671eb1485641c8ebd2429414e82990869cb3277c72c4e059c0a4b32909d21313be35da86bc9df21ad395e4ef8e56a1ab277c86a4e4d93be3932835d05320d537068298dc0a0cb277c83250dd93be484c86e4dbfa0a636fa838d21320e13ca6794921321a5393e9098f291c9d4ffe9098a98a7fb414c59253fb9c0a2e4a6f0cde114a5374e6e98a20a7f3378452a4e27a4262a6a63ed21315393c9e8298b26a7eb414c59453f79c0a2e529f9ce05172d3aae6e98a1e9c83461c1cb915aa42b48547204dcd969a2ccc5b48dcc9c8337a42578e4101ee3e3270dc0111c35390640d8eff0d0a1b6c3914d478d8e351a88bc7271fa6359c6ce4f2b9b6239fc4155101a2263ada71dc8151c75428e03c90a2a1bf381459e8b3916a62d9c8688dad21be44045ca93c31e554e461ad819107193486413807f1c41406636a930c9dd73bac41c4f8f8daa3e3a743ceaf017d327e64f8a129b9b2d24735ce051cd5394e410862e9c6b373c71a4e6b96ca39aa92dc82b033e20ac0638fa49dc73b8c4184f299bc23ca492d882b1ca6436452c525b9bc2496c7944de19ba6378450f8dcd10523a1c992d211145137366e98de12056287a909d2131b9a209a829d05310624c9480c88329e53294c794501f8f5644ba711c70d1c4531be0b9817719064bba8a0c05f1d09374e4ef8dd2a193209c28b8eb6a03340648648822a4ab4954411536da04e1d7c998537da5de3ffa8e4c05f279d4dfe36a937e9973461c89f4f199e32418a866ce4b0c1208a26c9cd971b26406a7b3c8230a3e3d9a715c82b0b5641f47824ebd81f20bc475e5327967a2d445a98b43264e2cda834d0f720da2f8c8344f63a77a20ca844c111024a367c783834307193ce631f8f389c0b2e448cc8b8ea3ef04b48fb8e0498f7089c117859b1c9618ba784c1cd222638828dfd1991c91446e3af8f3e9cdf)) (q (ReplayFast.packedGroup 6 0x41c48158e329f9716cc7e5526b822604a46cf51c7907616cc2da91c6a5f34be4414535b8a3e3df264ac0331bf1399629d843f25d5448e8918830a59b20c43b0806300b620cc9668822a08b4114415541d98da1f929fdc293266233249fd4d498b5e3524a0e52e18b5645626a4c7c30b5e367282ec75f25b93cce799906120c547e63dd9166a16b1d8485a4d999b324592844d23d1d014fde6618e80a7d7152475252cd8d064d7281ccecf10654cce29593329cdb20743af90c4a0f741ec4114f199e3239b2837d06f1cd93a3e7258d90a68b059c977540da81a4902805cd7520153a461eb819d033e3a4280ec77b0f023a7298bd3170e55389e36e8e26a7470f74200500b904e402c91e93a300fe3c52805d00b031a40749a28e8f0b3640e2747ce8f104e1b6c41c900b031a01fc9d192cd1046111c9f58c8527ee422441991f91e6e4bf482e5089a7463b3a9a2d01d201606349a2859b20714d1641388391d1e402c0c693a30db64b344118447268a20cc79b908923f24d4497e8f3f1eb620a41a791e120b947e677f8eeca0bb31bc8038de3080241748fc5089a7d6402a9a2d3a31d9d407641d901d2746209c41c8e8f0db6402c0c6807f1e2a4d149f590891b1e0f4c6a48830a7d706342d29038a03b20ec805818d27463a3c36d8839203a166c81c501d904e0634966882300fe40e42d293451ffa0e2c3f2919923da40728fcc2f123f1428616290a0a0bf417c413500b9d1e209c36d807f2746062c80593511dfe3bb2805c8271f423c529d1c0f7229a3a3c4138839072e461c9d188310db643143af931320164fac0c685570aaa166c2d1859726da4b8473292cd10661be48f853eb904e20e474786db20164fac4148c9526b620aa64acd612017402c7478827107220ec36d9313218a1d7c0c58c95247d402e77f8e8f0db6209c41c90c50ebe0e5c8c393a310624bf49898f5a9d1f03dc747818b20713a3e747876310621d7c413807f1072402c0c68d8f24d633c49fa9345107533c69358eed24d63a3c41c87631062209c03f82eb05ea33c441c88271d1e1d8c418926b201606343af8d8f00fe20ec9a2c8271e2a504c9a2526ba0160634747883921321d7c3b188311b1e209c03f83a124d620eca018fe11ff6183c309925b282a20ac93b8828a8073a3c3ad875f2016063441c87631062166c6c78827073e49ac41d920907424264147924b2406153403f940318d248fc93c8c93210647ac41486dd27d549de3b1883124ee37c436e936aa80720ec77f940310524fac3dd90210d9e343c88b526ba0163a3c4138839073e1d8c418818d0ebe363c03f8f07022232446458e2099e3209c73a8cf124f14f766838832a4b73f8441383a1073e0bac1f994031052184c304926324b63a466538d9aa1071d8c418829310660a3c14e911126b6073c8278db7105649cc62f882326d61bf423a9297258e13faa01c07f26b249e2747c0f71d1d407682b87229d1f209c03f88391d1e06347b49039203a18a42d2941328061b7436a90830182425c418802d0072363c6498e9110764f746348df124d649ec147836f0222401471093231c494f76413807f05d60bd49ac88290f764e746ee93dd1ce93a4699e837d022245a2a01c839104e01fc7479413031a40e431490c5218639d40888ddd28063bb477f82f705d60bc417a8e9110661c8c9ce8831272a20eaa01c8271ed2500c411807f26ae3b3c4194e8f904e01fc74788391bda20a465286dd0daa3d0c8418e891062208c757802d007214fc2ae923d0a3214947a3902f1e2a3bf471092a900a605a48c3839f191648fc6de90970fda45a46cf927b1d2609241a29108994b37b4414882700fe3a3c41c90c5218639d491e855d1d5e420c0618c73194a209c03f91f50802208c22592e510623cfc9e88ee0994b209c03f82eb05ea32926f6c82700fe3a3c6f686dd21060304757855d247a34840e7923e9bdb209c03f8e8f107243148618ded247a157475780c3039e48fa6f8d1e3017637c4a0992790072025493d4c6980a603ac634900e99e337749ce5399a0521592652c827218a430c73a8ca5247a4e626b8c83122523b846cd824d1df132561c684071fc94e8e3b1918e9d1f3a3c07b93a29d1f209c08b8e8f192a209c36d8839218a06442ad8d70a02b3acc01d81509ae318bc725901c992b03dc64a882700fe39f46b88839022e40529f5d187072e4faa80ac82b104e01fc77e8e8f202a461c41493eb107606446784d719ae203dc64a4d71904e045c413883900fe3a3c8c38efd01ee39f46b888290c121f942ad862e9ae335c441388391d1e461c03f8e211dfa03dc73e8deb0322490c7698fe1039e20ec0619279006220c44118e91255e3f947dd8f5d0a564c0a6b8c82700fe03dc73e8d70997b32f47f24d71904e061c6b88833259a208c03f8e211d1e3cdc989803b210d35267488400a0a7466414a8f6ca10f421c0614dc19b82414a78ccf191075327e5148a4b20ce373464f92149f6f3edc0bb4e67a62e1ca2785c233024a0d3c7854da7888a369a80ec0f7045d33c607b8cf0a07f40fc80e8e669c4f466418c872298fb4c5c6d78ec6a7ef209c092839b1e2933c6100822ea6db1d8c9b68830a55b20c4340935ca3e3208c8f884a3255949ee93d883d06f233c2732d2031c5d4fee0318c6e9a0f341c411535b8316) (ReplayFast.packedGroup 6 0xd6473d8ea118da3b0c7dd91a51ac6404c4198ceb0e4d39ee414900b0b5e39ec74d92789b2720a441d87bb201636446c98d8b0e3e3a8438d85af1a1240348d08ecea76720ec63588290f761f8c74c8ffd1b221e443828ea12766352468491a1227d4ec63dd87f126a23a647fe8eff0f224ecc7f24e7d8d9e39f43f84f9b9ed236b273ec6cf03164db49a886f910653666414883b0f7603dc6cc855b0fe249fc73e4d99830a03dc31782269c031eac7004fb180b63ec28d0d1872341433607b90cc9e674ae47994d979b2e36629ddcde900fe4102866c829105643340c593bb1bda089a9ddc81b219b402c414882b0b5620e486691871d9e20cc9dd905728a63e6c89f8f050316453491f881f276143360c58839105620a4866900b1c4a43946f490bb0b5635bc1138ebf22263b3c77691cf227e08bc419881f05ea0bac852946110621b548ef8f371bce4b52a30cd8f24f2101ca2fd39d1075389641c90bb201620a441585ab1c4a177c9ca8ecf1066062c866822920ae514c7cd913f1e0a35d49d84e25907242ec8058829105616ac71285df103e20e47678833105220ac304900b0b564fb411090571f36473c89f8f0527634a6c3d688312762101c6c74ed794223b5c5095435967250d2a2eceaf0066361a9ddc6092775516e0c28226a8b31a2c4185237895248da9f4c82b27d21892a2bceaf08b1515641d88291056186c10a53f79d5e0102718c8331046090471854279d2a509a7c3c37d1f0d3f263908fc89ebb01fc7ae544d80b6513291bcd37246d4dbe9b788249f633ec4412533f8e3a4cfaa00d40102e54d6e981935aa813502441d543f902250fa6e5cdcb1075449689288229f973f2c4134cc199824fda9c3c2e9270d4d166419344a4df34dc9374e7b9cf6402a999c7812665514e8c391cea6c74d8c41c4ebf9d7e209a74fce9f107134b636e8d2ca17f42fc80550bba176402aa28ce4b0c1e08b2a06c1652819513e100917ca267402c412930725f6208c6f490df22753fb665091c0a07f209c9338565104648f481f50e5895e439441251a1a226458a7d8cfb1011e46847f682eb226543de03e8e82a24304a48904e338daa35ca678c71319e1506e726941b1c653fc633f8ff0a07f021478a5139a27238ea734c2090459373e6e78e69207e43daa06c15b281951366f1805f244220ca9e4d3c91e8d35de4148abd2622374472b8d769d2320ec1008e90a8973a5478151439dfe0bdc99c4fcd9f9a450a9a4c6f710463b149509348a893209423d92b5904a1bf49284c7398e64ad29e5c82508f64f2aa23d1870fe23ae43dc87bb079a0e546ce88291b6e4b62a22c7b90d921f9aa21cd9d288335a46b68ec2a87f1eb4367904aa107420c413543d904a3dc489d50a39dfe3bb297ad303104d357614d82951aba20ca702c83922263bb277acef510754cfe386933ea1bf378c2398172a81f40ac514940ea1c74c9c8718b451062209c5b8883317be2ce486f8e0525ea428c8f1543b930e4c4486b54399546444c5505087933e49b44ce4cb3904e01e465952bf8da24afa891c83109b6139475891232542421a892c23f010e4492735cb3b16662d44735543784e62d62a1acb4f169a4f0c59954339dfe3f92a18cfd31c3d50ae37d942aa85f20948b586fb243150b641286fd0d0a3e147e987270e0a3c0aa15c6cd2001454e17484009ebb20946f480851eb93b7677f8fbb1db948de4159237210a454aa13c7250e1a20ac7bf8f03284d430625490c1097e03f471d5153a0fa454aa14d3731fe5509e91b908509b6454aa12c03102320542a11c20901fa48fa6aec825095e480c6ae537388ea4dca6e5c3051b95431e1798d9a9e770f541748f3aa43320946ce86f51c3d357641288310dc2114c7c2915109a2136c6ae882524323b143d690c69a5737747fb530fa61e20928a3d273104534164158d3b1a0a3f6a677c831104a20cc36886ff0c6244f48ab8cef228e135426f8d2aa1b735a46a64dc3a1f643e46e1530fa61e209486d8fdaa8431a149b4541f8246017c0b94da38942368a6d6c8131b594c3e2588fdaa1b71284910d22110493bc63f2936b21314ca6994882aa81f391c7288e55149e3cbc5578f1b21d6371450d8a311496397c55590ff1e62501459c8de115663c748748dc71e5243b46df8b3d21ce4c9c87192f5281e3bc486d5221a0fa4882707c5a51c1d41a642a8e74a10f4afc83e5349a6923f02981c39710713d7641192832275356e6ad9150a55f02ec0139168a48703f41174f8786fe4d1c41e817318c205e28a1c831228644dc11b8eaf1f0d37ae4128d371a76128470f4d218f861fc2891c8311faa448a9e8cfd522a14c9e59e9326a5cb145c6ed8826a1430d2485051f5a4ca20c2884c60f0c5d38662d5882904123862669ccd31f554aa6323910ea2a716d48a94e8981b64b627a1d1990d160e22652c7ad0fe137b63048e6ea72b461c889912ea7673eec9d94e25a30e444c9705323a2264562795c3ab1e5549ee8c391131c15445e41481fb27dd40867508f930e4937c636d8e2ea3d737a403f912ea10716bc255904098d30f7c7c5527782c605648ed4e8385aa3a0a93fd00b1bd201fc93f53cd822a4f32a0ad199071550060949400a4b74cc44185403a23238ba9fac831006e08d490e4cf18cfa1c9a8d5c3d7235538ce87f90fd157a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bcc17b8833243e43a47b4882b1c964ec4883883925e60bac7c58db500fe37a49dd8fcb1a2a36846ce8ea110221fd46c250839052433403f8de921d220e4408900b0a3e49ec84191cf1d4242528a2cf810f4d4a6641c92f305d63e2c2258831058e111c757807505ee20cc17a900b21d24a648a28e4b276220a404f883b0f7648cc8f79167102216bc80e8ea11b8a364474e4dc58f76204480585170f561d6c6e28e012666477c41190f7106132861eb917ca03f148480f52f381ee4bcc4158ca1243e20a2650cca110723f948dd92f310560f5c7dd883b10261eec7618f9d20163bb48898eef248e20c4984818d0b4a166c85f93fb1b1e20cc1bd92691046016ca005269a46649a4750521f83f641fa984cca110723f948dd92f310560f5c41d88130c5d462e0f693e6994303dc8a64ee78eb63de44089022a5e720e48058eed22263bbc85d92f31d7e20a2979d2f320163bb47778ee70316363c7fe838d10620f2c9bf4ee781ee41fc1038e4b1dce20ec80588391dda42ec9ca90e51dde49fc8898ca12162462c0c68f69044e204c98480c10122487c9448cbd01d644b475d52899fca338441d88391f76402c776911325121f946a18ea11b3a3f746db837b1ef236e46cf8ff510463d4c8968c5f1c59487e41d88131d32487c7da53098dba0f34984921f0fd5462e07b914d01ee41fc7258ee71076204c3174ee781ee4ec483f4e2d83de38b494483f11dce462a979c0f70ebe402c777883925e641fc9d8883b1d721d7c9da900b1dde1b7480586db0daa20c496e927f01753406680883e9cbb3a8438e86471cb944b66f484b922594bce07b92f301ee4ed4962882b21d24ec46b0883a9947402c8729395194532f665e91eb1dda0bd474451eba30e0e548f592d8997b0bac65e4d479bd2439406052c581ee4ed407b92c50dba0b541648d47259a43c441982f701d631a47f250f1a58a0b54418876121d24ec441d82d328b20b2436e80f726ba208c8788fb0a58b4b1485a90e9276220ec07b93ab28b6205c0c281fb1052392c8058f970f76208c77988331d5a44fc8c38d989d5b3ab48d350b5a75643a40c590b510663bce17b8ef303ce416285ad0e903f620a49d8883b01ee42ec8a687bb102e4b1472590b51d5e42e47768fe526ca370c8c383df234e3ef483d50b9a17603dc87481fb1052453485c8831276220ec85a88170316392c80582f105ee3e8c26790f710463ab497892331b2542d607b90b7229942e685c90b4a58b402c87481fb276220ec7258c6aa75743a49d8883b1c9603dc0c58227102e4eaa7d1c83b21d203dc11388331f461a148518f6c9f4720cc40a8fa328423f948c380f7201607a40f3912d1bd24b14817923d2729370e41390e521764e526e2c6db1b8943ae10083d71f4d37163dd88110f561d6c3f84e5ba47a145c28f8e5b1e8d40de4138f5d1e29386e1ef91529c2b510477a4e17840208b2731cf2f1cc6296486c8a4aa4bb4974411534d90564d344134dd39dfe466418886db1ed934be6ba8722a273208c37e84750d0a44e265bccb71a5d3fbe0cf8feea813502441c907f104e1b7416782c921d202c405580b5104a374c41d8f131b36385c70a8e8d1aea1c8a70acdaf107620e441386dd230e0f041c99159097212fc411805f1c2a0f4c6cf926b1c3538567398fe51d8e3bfc3954e179072411470b882b1c2a3a7c1c990369c2f44142d58e169ba720e44138dd31b89502641c88270dba502416982cf05920b548748831104a374c8758dc59eda3dfc77f90571b5e12a47f28d9b07be20ac2da9158a1d74664345818b199943c634086fd1ed9371e0c58d8e9ba720647874e5d8f62443aa04ccc5198632fca048e5d05aa20c4169883b107243a4412945905920b3c36e83a5198a32fc1ea8d9b1b5e374c77b51c3a38620a2874c0f720fd374e40d872528563b1aa10c821284139767a8883aa0db41b44134f51998a330c8ed8cbf03163d426f0cde11cba39446ea8e4d1ba6293c7978ab51cae28cc5258e5f156243bc8748dc71c9e43b46df903b20e22ab487890eb1b8a2cf487393272836370c72b903b20e23744909902b1579430634286fd218244ea8f3cf4123ce3eaa9b8c8251da241fc7f09371275e18ba788d02706b21f9283fc18b045d3bee77d9127195a41fa7d9c185045935466a887e49f1b46648c3883920ae3bb41888722a43f409c3eb9203243e42628c0d13b213e415c8ac54079fce20a47f091bb0c26501c8c05423a4da483a991d18726453bae775882b1c0a3bb49b19423104a018c07b927f1f19508e0c58f531046017c926912f2162456c75f8de9208a20a4a1182091aea4db47d9919d1c2220c41498d071e2249aa8cec6d52626491c7b7919c99eb50f4a2c8722a87b062c9214e8b9dfe3a2a81cd18726113ef67de88292376394a67dd3031ef941162db9044a34f3eec8d35117905620a40ca9329a652445a857ccff215e33ec2349039287942be857883f0ace33d426852cba0263bb465a91bb2595403674f883a9b1744344194e9b904e4394897501387fa20e28c0cfe71b3e20a48dd9180a34b20ec41c83d31fc9516616a94589dc33b84a2c4e7b9bd2030497ad0e525ea41e29ecc88f27b14c2636e9308a763082410090cc9cfb4334414900b10761eec923883118d642ec73e818b27621b6c9d980f70fda) (q (ReplayFast.packedGroup 6 0x1694729861310522084884882b1c96062c1d583ad19f6428c719913b22d620c48d792951c163fec8bf8f2b262a04948564e0ba5e63e0c89d8de322d6209c847912f1a261f843d6922899f7461c981839319f6382c8445445a5e63e0c0c594451eae39ec1e18e0f1aea490c725862f1d92446441993af22763bfc7764e0f9f0651147ab83c31cf6383c3ed912f1c1648f49e44e0f904e383c3178e4b2879383e7c194451eae0f0c73d818b0b3616947079119071a20c44198cd51ece3ffc754926b2791511640f9445104e47b42d28f5b1c120c4c4188eef203147b640f80fd0c5e392c83f5445a5e6207ca2291ed1046048c8e8818b01fa021483f8e4b1cde446436d88330fca430c82b9370a3db474407e907f1c9639bc7ad86db23d951167c192f3288a207c8e88ef1031603f483f8c7b1c9618bc7378f5b1c1244648cc82a1052220c44198ceb24a64ebc7d688230c6a4d248ab8f911ad64caa7d6cfad0246021463f92aea88b4bcc7c1881f23a23bc40c5882901fa487c67a8ed31056392c41d862f1d92165c2d18f5b1c1244648cc8831106651149d7930f1fb633bc6f4936f2442030425381cf228d33ae36493d69de3207c7c186dd1de216943178e4b19d620cca108cf581fa41fa675cef10ebe40e49de8f831de233ac67a86dd0ebe1f943f390571d2640e42d2862f1c9620a480187230e5220c4400883b059a41fc05880ab1e4a3cec63e9223241a3b348f38cd907ae504c922882b220a04949358f4910453cee3d68f3b25a63b8267acf830b4a18bc72586dd05a650844198cf51dfe4d94a2c940899eb169431786dd1c9633d2778cf830dba062c7ad91991de20b4c9b4934f10663bfc9b29403104d3bc67c191990dba062c778918720ae1c8c1878eec99d733ac40f88270dba4c3473791bb1cda44fa986cf830dba062c7ad9199071a4c344199369062e0c3c1698f8303163bc49b5907f230e1f9c20087bb27e14c3636e82931c4e20c477f905726ca4c32675cf830dba062c67588331aea3bac6f68f5b22323bc482b934e9bdb16946f6875f1b5a20ac81c900c9dd735d436e82d3280639bc72591bb286633d2a01c18b1eb6500c72d91991dfe428c82b9365272a3bac8588d5499d735d46758f830dba4da436e91d11c5234b47ab87e49c5332e477791bb061e39bc7ad51d18ebe47447ad4caf9bde0e3262cc5ab1ce939eea1e8e4b1cf616947294e7b9f060b4c97a80fd1cf63d5ca1e81d5105237a405d8c59195e062c84b838d1eb638241508c93081a3354148883b1c5220f41dd918d1c7a086ca2a815d1f3640bc7ff814d27ed3d5e7c182d303160f4473e9187072a209c7a9882301fa50f47258f571bd212a425f90e5212e02ec7418027005e433441887631ffe323c764838d1eb60a4441e916902ba48f4821882b27363afc41d862d10524b24a234ec9903a3b227abcf8305a639f41e89187287a392c07e8f531046209c70593951e964c8c7038f571076204c9378fad0c5e50f4725818b0b4a15141c68f5b19223d1c1508c930522318441e904f013247e4414526f9f064bcc409818b0c5e169470785530aaa446441886db106646bc3f884d124de1ee47a74ee790560f740af822322f9469e7c18ea11efe1c9c37e86f510663e4c88650bb904e4c0c83a4c6b902a3dfa9d8ce17107539f698183d0a0174bcc4db4f83a5e620926d3c6871b4d4f9e41481fb032a4f9a866c59b27bd4d6601980bea5e703dc41c92f305e235d417b88331dfe062c9ac90cd20fe3e0c725900b26f639f43f087229cfb20e46ba8e7ca017433441488391aea402c72593b110761eec63592d11c0220c485d87ed28a632e481191a71ef2371a85dd00b107220a49d8883b287e392c63590cd031642ec6ba8ffd1dce514c9d9904aa6b3062c41c92f31aea4d6490f90e91da620ac725883b1f1649e4411945f24963a643f99232a4f33e2c41c914d03164bcc1788d7505ee20cc77f805b24f21b6c6515279a4f24a6c4184ca3907242ec97982f11dfe1c8c651911523324d5e8908c6e9f1701f47c55233a01620e497982f710660bc49199357255a111c36d84d1210a48c274cc83925e60bc46ba900b05ee20cc411923303163e2c28f8e991be220a49ac8ed328be4d5c41d86872436111c36d8f9f0ac234948f84df19d3220e49798d7503160bdc4198df126b23b4ca2f935710764dec36d8dfe9be33a6441c92f31aea0bdc41990cd1be24dec83f93b110761eec79f87ed0e3e514c84a4df1a19a20e497982f11aea402c17b88332466062c17a82eb1dfe43a47c18e4b107637c49ab939d0b5e3a843934e9983164bcc925945f1d3220a2a2fc83905e235d417b88331dfe4d649ab8df18db61c8a74cd00b1d3216b43b188310ebe409c41c92f305e235d40c582f505d63bfc8668df121d23e0c93c8e4b28bd38d641d88111c694ab68728d4724f21b749564f8b904620e497982f710663e2c23c92989f1720e497982eb1f1636d403f8de92016208c28f82f71066062c89b921f1da643a48a6882b1076392c40c939524fe3f2c9dd91cf0f5616d491991c71c7e3a843e78fdd204a3cda89bd2f301be20e40c581771bd2402c411851f219a4e5489f81e720fd40967bc8d8ea5334a6441d93b120fd4a6641c92f310460bdc4198de92016147c94c90250c82190c89b90831072) (ReplayFast.packedGroup 6 0x3f491f505ba0b64bcc7c18f35288a409c37e937528464f5423d8c66a6eb4bcc7c186fd26ea208c6f18fbf18cf44f484e921b26f61a1c33e85650aba49d46938ced24c23c0aa11d2f31f061bf49ba882303163ffca11944502e644849a2887f253620c282dce4b19e9508e7c18f351c965114813818b070e508c414905b1bc63fcc23d847502ee332c0a78c831046157463391b32362367c1a28ccf10624dcc2298eaf1fad319e7c192f3227e4e5463384ef1cf233d4a165423a88a0e1c72591bb0c12184c73c882b1076433c633d187077e3ee282dce4b19ea33067c192f30dfa1a1484e4f35a88a409c0c5923d0a2e05e47258f35105246ec3048613105620ec660815723b632e43f68e9320b633248674f35a5e63e0c28f8823031648f428b817300be20cc0bc91af1c9651148138cf5247e1bf479a8c77213a12fc2e5868126f620c46a8834f18ce4dbca114fd9a5e649ac088882326ea209aa22d2f31f06511440f818b1fb23d6c8cc838d19f638bc7e98e3324a21c9c36788311bc64cc44198ff308ea208c0919043104e20ec3828ea11e063e14689908e99f73e0c7ec8cfb103e062c37e90571066406492d4fd99fb2511467d881f1de216943af937310663c4c90e8eff1f1e20c467e93f510453e3e7c791871dd933f67c1944519f6207c2d28f13031633f490e8eff1fb21d7c9b988331ca63bc401d815123fa461c80c90a722264b8a8fed1fd23aa3b62971c82725c63bfc0c5803b1dc6054466f8c89104e392c83f90a3286602940dc91bb1f5532264138e211ff632248d28d9ea43b4bcc7c18f1319fa511467d8fd90b4a1d7c9b988331ca6207c778818b24ea4a04418921d1046437c7c8913b18ba37a401d84b9095a4a8441588271b6e13a49718cb3257a3b9ca038150a43b4a049fa4f13a88a3f642d2875f1de23c4c90e8f13288a33ec7ec85a50ebe4dcc419881f249a209c82b901923e94936a22818b19f63f642d2875f26e620cc789882300be207c9268f831dfe415c7028d5127c244ba90ed3731066208c40f9281106200cc11a921c9e273e0c97985a519f61d7c933818b19fa437c729881f1e2617ac3f6918720ae3c7c89d4f139f0651142d28e5319f61d7c9338d27031633f486f881f1e2642dc9d68445087e3bfc7aa4f139f064bcc414818b19fa437ca228cfb1fb216943af93731066394c725881f0a3e146441381731e264f647088195105631746a8905724e93c4e7c1882728260e7c6f48e8d21514eb67c194450b4a394c67d875f24ce349c0c58cfd21be3f649b98833103e3bc485b93ad088a10fc4188f550dea1bec7898d110d8a48e2688cf8325e620cc6ce92a11f82344414992351f993d569798f8324ea3e4489d9251254219fc9304f139f0620ec414905721463c4c8d290a7073e0e8490591c299fb4bcc7c1944519f63f642d2875f26e620cc7298e4b103e062c91e8cfd1dfe1bd437d8f551db6354480c91f31b3a20c48589265024a445c9438de308e63bb47db81b727dd3b6e82b8cfc9eab3e0c7258fd9022e3d5408c8149104e208c76d8f492376384a67ed2f31f0651142d28e531c9633ec3af8fd9103e49d467e81171eaa04640a4882710461eb47c88f4924da384c8dd8fa699fb3e0c9798ef1288a33ec7ec85a51ca61d7c9b98833103e49d491e818b216e15946938ced19fa4d04928913d0cfe1a3c9308c6d1a9a1f9267ed28125e63e0c67e8de310620a4c1c88eaf1bee487441182331f2211842398d17107e05dc7f88c831bad4dce9798f831ca6207c0c586850dfa512492887271bc646bc7f984751a3a05dc9b98823190642dc2b281291a4e33b48ca87130e2a4c1441d4fd9a88a33ec40f8ef103163f642d28fb90ebe4bcc7c18e93103e1f9c36a88310db61b143678e531c96461c0c5905728ae20cc14983911bee208c7c8926d20fa20ac70d8cab1d5e4b7401d90b7247a40da655c82b19aa20c490e8ee3046208cc6558e7f1b3645f48bf81a9240937de6fb8830a8af3e0c97990571ca6207c0c5868528921c9c9288d1d1bc646bc8a5847108ea4dcc41190b70aca447c6768d27104e4654a2b8cb90e261c0c22d91bb1ee6390c9f44fd9a5e63e0c7498f5b23320e3466a8fd910664ad4a2484751bc6208c671911f104d3f66998936d1fb220c2671d2f31f061bf484e8de3229611ec9358ce302ed33ee9798f8319f63d6c8cc818b071a5114778881f1d52461c98183c3104e3d4c73e84a9097e208c8ce910d234e20cc41d92b52086452a754d2f31f06207c7ad919903160e341e890a319aa38cc92888311bc64cc4419914b08f611d40bb88231d5249aa67dcf83288a3bc40c585a51042394c67d8de925ea0f448518db11c6620ac41891091076184c414905f095212fc25c905d1b1a38ea884c5a51ca63bc497a83d11b623a7c41552f59f061d7c67d92f51bd251142d28e531de2461c9818393072a0f0c7a98827104612fc884883b1fd60f4c1ea91bb238620a490591111a9602fa7f5c83b1042062ca19920d1c6631f44188c950e4d4426979875f288a16947298e4b1042062c8848feb0a2e46bc8a0883326531a1495a4feb9056184c7f5932899f733ec41d85a51ca639f46d883c31d3e20aa73ecef1031639f47a54cfb9de2062c67d8e7d1e970f444138f4b24f64d6c0b98fbf104533ee9798f83288a))) (q (q (ReplayFast.packedGroup 6 0x1eb43d58eef20ae461c9eb883b1e6a1694316859b288a1eec3dc88291f8a4f149e48e1f201e332c9a2882b1f1a487a7e2cf8320b63a6ca2993d710763cd4316859b031612e42e2944b104603f47ff921f237a32fc7e24e9ba88a409c74d834d069e4dfc4184e9b9f063cd42cd818b1d36403c7ff88231ea612e488993c51dd93a6e9eb883b1e6a1694316859b20b65114813818b1d363efc73b87e51aa21fb43db8f231056427ca068345203220c2791d02726fe3c8c73f509fa39e4d547c192f3105645d48b284e5213e3ac4641cde3106221fc6374e779f063cd42cd94451cee476c64193c89cef339c89f4fbf9f063a6c9eb883b1e6a1694316859b20b651140c590e5095212fc25c88231f7e0d0c73f882b1f8a39dc8db923d268a49ac0918ebf2332339c41491a708020b4c07e9378a36f3e0c69c882b1e6a51141ac88310972208c25f84a927ae20ec31685a30b2e166c82d9027031605cc8e48de3106646dc2788fd526020b4c07e918922a2473c6a751b7a5e645d476e913c9cef05940ad91da9f8b3e0c41584b9104612fc2548f0320fa51343fa817322ea05949354fbf9f0612fc25490271f7e39fc7e24fbfa04e1f941a286d510613a6e79a862d288a409c74d8343068a1f9436a88309d373e0c8898f5310463cd42cd818b1d363a147df92f31f063cd42d28e9b1cb620cc8898f531046166c0c58e8500a239fc41585211cee15148d791b727ae20ec316905b288a409c87284a9097e170c7e2944d1abe45e41ca83c906b234e42788831212e490c9804e9b9f0639fc41591b722263d4c41193d710763cd4316905b288a409c89790b11d363afc8ad84bf10523f141df92769f8b3e0c4158d510fda367483e87b70fea50348ba52779f0612fc9eb883b1e6a1694316859b20b65114813818b072a0f241ac9277212e490c7e291a723324bba84bcf831062062c6f49097097e088c6a3918925b202ec04b8db7005e20f47818f931076388c1c58c6f0706017c75088331ab645ba711d1990522388a9ebcf831e6a169431685a30b2e166c82d9445204e062c9eb91871992444c7a988231ffe4dbc3f28f11072a0efc7a892771cfe20ac9b193d11c823afc4148209105246dc9f680fb1c263f147d78eb31b3e444482783d31dd14f467c184bf095220ac4188fff0a42154c7428e5b0b8639dca26883327a245e29b1d113230e4c8c70391d91f8a3bfc9b18d9ea6df3e0c79a859b03164f5c8c391131ea6208ca228cc90b4a18b49b786d510614dbe9798fff204e21fc1ac834518de354473f8de300be1b3c415936f10654f5e9798f831e6a16942cd944503164f5c769883110fe371c1a78345267a31bc1b68de321461b143678fd922764a2c4194fd9a5e63f649b7932e9da71b549ebcf831e6a1694a22902720b618b49eb835910620d342cd818b1dda44fc1e991db23660bbc07e88331da63d9c4148fff02b646aa8d9cf831dfe1c8c8cc937b18de20cc9e2928b80be4a2a9ebd2f31f06062c3f2905728a632e43d68e9f10564f5c4148ed301fa49d470f907d0b8a3d129ebcf8327ae38aa931cf831cfe44747ff928b27894766979913b235e44ba79ad05b1aea18ba82dd445204e18ac725862920b63cd441391d9230e33241d087ed1d26498c8d991b1237620a48888cd31e81498e31591d9230e18a479a8e4b20b6209c93190191062511498986cf204e1fb47498d51074233240c594331f4a06e46d68ffb1076483463e8727196e3e0c97991990c124a5c6408fc91e2d36b67c192f323b218ac314905b104e392c79a94452626409c8c38d5128663e940db87ed1d260e84664818b1b5a20ec9068e79196232dc3049297238644f47598dd8996f3a4c9f24fa5a5e63e0c367927310463e4494b926d1f4936b66d6860f1ff620ac65b8fa4a3b3392c315862920b6476479a926321463d5489951d9a3c247649e351338c5618a482d9445031644cc951526381fa41fa951d2f3227618a4a229027031646bc2ae862b20b6209c89f91b3206e332c09192a31b3d4f1e41391e1278e498a899c14f22653d56315862920b6209ca2290271bd235ec78a92fb282639d408881230aca15747fd88231a4e33b441d844b088a10844188f5526794a8e411834525453cd682d882726063cd441491e1288a3dac8d991da9e6b416c4139303237644fa82dd05b10663cd47259445204e062c91f835b06b20d0c1a6856510624154411805f26ea46ec30486130bc220ac7208e7f1c363fe42008c75194e431a9bad445247e0d6441886d51052416c4199445204e48fc1ad835910624154411805f1e6a15942ae8ced1a4e4dd49798f83288a0d644188451069a392c0c583cb078a3a349a18723200634a468e91990caa31bc41f938b1ee24d0489e8ec724523ddc271920f1ded48fe979937520b620cc79a8e4b288a409c91f80fb23e6461c82b94531dde32e482382f3235a46ec84592cb24161f9c39187291d2634a44008f411f5220ec0a583d70aca157467c85411a01482e41490270dba1b6c36a883106ba0d1496e834f0aca02fc9058d9f1bd23c040cb90451bc947ce41990271aa21fb43f2918f20323a4c36e883106ba4b742b291f3105248d417482f3222202fc7d58fa90376456a91acf8325e620a44198293246a208c25c9155208a427c70e8fa91bc6051494753759c96) (ReplayFast.packedGroup 6 0xd6ca12853f1d4944c69798185227644c4a1488329f2702947bd5131a5e63e0ca228cdd072e209c8b584db09ca44ec7cc9187030a3b447d991af226216ac41482091f2620ea7cccf8319ba0e5c413882309723e6491e93949f333e0c9798cdd072e209c25c818521be44ea66ecf8325e606149818cdd104e4bec98381171bd2208c86f913a99bb3e0c66e9445030a3b449818cc31f66392c80991cf1f32208c08c805f1be605ec0f3882b0ae645948ba85ab1052082441d91bf252e3db28dfc03106b64d4c8df4f939eda1b747c9835b27e93e667c192f320263bb425c93391f323a5c86f913a9f333e0c67393c502ed3376981883319ba4bcc7c192fb260e37a47cc882299bb33747199445030a3b44419921b260635d4367872725ce20ec75094291f0612a485d52e7a88a3ecc202913e99bb0614419921b260634ba719d445030a3b44981835b1c65330e6619303288a06147688cc306963374719c3d11aea38cc9734cdda88a0614768834b1f66392c74983a50756337466d8cd510760e3440a8cc5197e51643678ee32491516640a8f6d1ae64664a2c917110613b8e9798f83284a1b7436a883100760544771923d1066153c89c4cbf8e524d0c39386dd106246648b8c03b22e133161d2883b288a06141a58e931986331465f8fb31c961c14657916ca6073bfc7765339a5e64ce2661ccc310463e0c1cb9187214d330e1cb88270696330c65f8185260620ac9ed932310523f9ca1253238b564c8a9edcf83072e209c981882b02320d2c6618cbf1b7651147d98e4b030a12fc9ed815120663f9c41485ab1d4a39047c487f925bd4c0e7c18119072e209c1a59445030a385c981883b23b212fc25493db02a23b4466c838d1c764d4ea2c8df8a3b30e5c9819187030a4762981d4451f663bfc9818827072e045c9a98ff6a6073e0c9818833288a3ecc0fd8e4b030a385c41d834b198632fc68390210df646a2810c6f51f0546a64148fb30696415c77f8e17198a32fc9b28fe51f76079c92e923d235216bc8b151a99076367475087c722d949767c1817b02f2017c92e4d079f0606146f484b9097e12a49f088231a72046402f8ed11a0e50940bd8831235220547a19020a6071bf47c150bba5e644ea657cfbb20254e3e979913aa2db45b49c78caea07751141164c6b98d63e0a62ccddd18b134bea228ed11a5d43661cb919920260e2c203944504594f767c18de308f64f72730ce5f1cc2296486c903aa56f511441c53d79f0611849325429a8523e0a8f7c8271fee44fc8e78ddd03c64592685cd131a1647ba994d2f32651416e77f9364a88b4bcc0c59445204e416c79a859b0b4a18b49eb8827256e42ec98187e50fce4c4ca2992db1996048c08888231f224d7443f8dc7267a31bc6f7883b1bc63f743dc90daa6bb048c4118111031644fc80391990e464d747b15303a88a409c79a862d0b4a4f5c41392b72176166c0c59303069a0d6496d81230222208c8ed8f6b200e0f4c8cc883b26ba414c41950bb9dfe415c9b287e4a56f4f5c41392b71dfe4d947c192f320b64f5c41392b725da42ec4158d3f266e3cd42d2862d0b365114813818b1aa241f466493af10664cec411937f190631729d7cf8325e63b149d78d04a5db3bfc7dd8fe49993209c6648ccb1dba4bb47fb50bba56e3bfc99b93d7288a409c85d937f10620d3ca228f350b4a4f5c413818b266e409c95b8eff21764dfc418887f1e4632440889007286542ee413930321764e8c8ed52b7a5e64cdc9eb8f350b3651140c592b71056350c96d8ccb206e44ec6f1900f223a0d0c7915037a5e63e0c79a93d7104e062c2cd8d4325b6048c4118f91288a332c95b882b20ea4cdc316905b204e37a483c90371cea417c6db8d6d1ad237740cf882927ca0d648ed883127464d0c17680fd1dbe3a429f2c82b0fda425474987bb27c9350e9798f83256e20ac99b93d7104e3cd42d2859b288a409c0c58cc926060e84791937f201e32444188de3022206dc43f913b227a401c6a192c2a56f4bcc7c1933727ae209c79a862d0b46165c2d2859b288a409c0c592b719924c0c6a891231bc644ec89e8d4320f9448e7c192f3204e31bc88f919910fe208c8918f90a56f4bcc7c193d7104e3cd42d2859b288a062c96d8ccb0246208c7c884db09ca40dc89d8de318de21fc7c98830a06f3e0c9eb882703163cd42cd92db0246208c99b862d288a409c9508d5106b21b2441852dba5e64b6a99bd2f327ae3cd4316859b20b651140c5918720ae4cdc415903725b73c540b98de925b540de9798f83230e415c6a0903728a6209c66581230222367c4118f9120fa353c1e9913ea06f3e0c9798827068a20c4364903720fa048c95b5337a0b64f5c3e7945320ae3cd4316859b288a062c99b83450daa20c299bd2f31f06461c83a8d41104e44746f1913b227a37a478a94131cea417c0b68d9f1bba0f7482493371aa63a8c936944f1d854f5e9798f350c5a166c82d944503164f5c74d905728a63f146a78d410f9e48248d9911d1bc644f4a208d4ca3673f14a2283450daa20c2904d2f31f0620ac70f907d0b8a3c127e2d2f31f06416c74d9453230e4f5c41d8f350b4a18b42cd9445204e062c65c8eef0f563f143f3901b069a0d641a183cf241246cc4189263071603f49de882b1b2a20cc6ae93791ecd3f167c192f31d36)) (q (ReplayFast.packedGroup 6 0x4a7c3d687e71d264b744158f6507be0f7441d8f3f10524f9c0ca912523ee380a96ed05724ea387a94fd40f0ba24f54419929f10721eb43d585c9230e1b743ee86c50daa20c489492dd27fe404c6ef8de31e5a208c042823527ba02fc893812d022a31c49c38f6507a620ac6cf907d1b7645da9c3c6d50d8a1b7441d93871b3632b47725387a70e0f7c6cf8dbb274d3a2ea0788390ba2461c7458eec9bbf461c9818cc29be737cc6ef529fa53e392c95b818b04594a7e8c3929f105641a469888291d264f2c0ca92b724024c72698c7bb1eca20ea834c6db230e1744a07906928b635d43f3902727fe461c2e8940f253e20ac41c8f6520363b0c698883b27964adc2e793d50e2e20cc116822b031a1d7c0c8938d1f1a0e3c6618f6d0f2a42ba94fcd75281e516c3d687ab0ba217248c3929f27fe3b743f38d810ea6379a6c0cf6520363604760929d0c0d3b7636593971dd94a7e8c387cd253e3b747b2883b0f6e1ee4760907d0c0d3b7676e8838a53f1f3441c8edd1e0a379c3df907c9dbb461c76e929f1c3e3a2c93a53cb9aea20e43d685d10b92461c9e58ed9215620ac89a8edd26a53b6676c882b0402425481187ff10753b6689a93531e0a3bfc0f58ed8a26b3f3c74b907d226a1ee441d53cb9aea503ca2d87ad0f5617442e49187279620ac80882091076358c7828de7203641f46c094189ac720e47dd9012a02320ac4149049202213147158d631c3d4f2e6ba940f10721eb42e885c9040207ec41490490986404426293cb288220cc9c69352a79b0f749e68d9ea8b735d4a0785d128b617242e791871a4e4c0c8b58cc326724fd46b685830b121eb43e887e10fbe20e42ae85651e6a4ffc391872919da3a8c6948d171d964122693d40f0ba220e47458eee9d97208c09192b31d9645947258f0e9a2f345c693883ea81f17442e49187281e062c9e494531dda44fc09293c5045a05dc72581e70f5646f2a07d445107146064158e9f107541a641c8e8b1dd934ae8c385c91a5637748344de19d2e3f3c8f4500ba0163782979d2f3230145ae979916a9f073e0c805940ea7974bcc9e5541ba016506a86fd0df1f05512ea258f82a67f4bcc99f53c9a7923e0a6bbd00b1aed50ee805943aa8934bcca2452b5a5e64ad2936d26d1f05368e6d18f829bd74bcc6f5542ba8563e0aa17d2f3285d48de91b8f82a4434bcc9105431a5e650c290cd2f32431421e8438f82993f402c64f5215a0164852726d00b1c9939468058e509c5738ac7c1514ba2963e0a9ead2f327a946568ca8f82a7c34f847c14fdba5e63f6a9e2d3c51f0544ee979913aa74f4e9c7c15397a5e64e5a928d2f324a1327664e8f82a45f4bcc9175197a32e3e0a62ed2f318b93fce7f98f829e3f3c7c7c14e1fa5e6387a720d2f3227545568aa8f82a58f4b1c7c1531ba6363e0a930d2611f0548ee91d8f82a44b4bcc912529da53a3e0a941d2831f054a869508f82a13b4bcc9174fe99fd23e0a92cd2591f054a5e94b8f82a4e34bcc93850d7a016435a72bd00b1cad435680590d4a0cb402c83250dda0164372885d10b1f05429e8538f82a0f341e47c1507da0fa3e0a854d0a91f053e469798f909eff3dfc7c14f73a5e63dca67cd2f319f135369798d4c9e073c0c7c153eb88c23e0a6b6c46f1f0550a62358f82a7eb11947c1503d88e23e0a7e8c4671f054d4e979916aa263135c7c14ec59d8a3e0aa12c47b1f053a5674a8f8298b71bec7c14c998dea3e0a724c6fd1f05430623a8f829d03224c7c14f2d88e63e0a759c4b11f054aee25f8f82a06b12a47c14c9389423e0a9c8c4bb1f05360e2538f82a82312b47c1535589723e0a6a7c4d51f05509e2708f829cff138c7c14df389e63e0a92ec4f11f053f3e2728f829d2f136c7c14fc1a5e63f0289ed2f32279330e979913a9b9f43446e74f9999ba20e2a2dccdd107134ae695882699bb3e0c66e8397104e516c8df88230972147c9ca545b9f06516c7cc8eff288a061476886fd10663f947dd86f50df633741cb88270726461c6618fb31c963a5c7e7883b1c2e08241e9882b1052367c92e85ab02b645927e7cf8325e606146618cdd07260e5c41394451da23e6437e88331f66392c8c386fb0dea3bfc7f2945b1d2e3eec20588151f9e017c6f9817b1cfe20aca1385731a9e4d549f092189f9f33741cb88271046147c7c18827104612e47be4e979f063eec91e81191d2e208c1e983dd107620ac40a8fcf28223dfaa2dcf831f323bfca2281850dfa20cc7f28cdd0726516c07d8cc31f6631e46c1939106b60a346498ce11d2e367c81a8151005620f495d815902f540d681a8eb300aa05ea7cccf8325e633741cb88270726461ca2281851da2516c07d8cc31f6631e47cc811900623cb470b81fd1cfe20ec8df8f6d0dba3a040bd925d1bc6014441993d5218237a487293911c9202fc1ad8c9918b65092796cf99006220ac796913106b64d4a796d2f319ba0e5c4138f9902320e4ca22818528b603ec7d98e4b18f20d6ca128f5b071a3acc64c817b1bc6014489d8f2d1fa240f49fa51319f0633741cb882710563e6408c9187288a06147688fb31c9644c425484bf1c7620ec10488290b5650a46f9925d0ae645948bc8d6d27d550a69798cdd072e209ca2281851da220cca148d7521394fae7c18397104e12fc9f58e40a7eb3e0c41484bf030a) (ReplayFast.packedGroup 6 0x34e4362918f1f1a48ea69cc6c51a7234cc69d883b1dea1ee473391ce9f1b1b1469c8d331a76461c7c69453227e0e2c2038ef4a47735cc3f24f439aea1b147a188331c920e2418d8e2e9e8734ec998838d10620e247a1923b193a20ec2038fe4a31f062c8c78d75266a31746998d3b253e416c72590b11da21d7c7d992b31f2248a43948ea31076355c1048829230a31648244fb39a66392c6ba8fb310724bb497b5335a53e463c6ba818b20b6392c858882302461d7c99a868b1da20214836909328561c9441988391f66017c7848d5702f64bb46ee907d0ae6181a99ad18f2162062c6ba88311da249948368832a53f42c436a86c5252e20c462e929f266941b6a129328a45b40d47818c6d245942c66ba88271072062c82d8e4b0a2e42c441485ab23b643248368d6f1f9e3a5c3d68cb928a64e8477a50b1904e145c3af905b1c9620e47e08209269620ec8e38e0d21623c0c6369376a38f1eac3d69453253a471c782518fa88a20e27f0c59b0316416c7f0862e9fb744046d18fda99bb51147684c5d9e5a31728c2ce6710713ece9818e67107143d628b90f49c43209c6f492fb0742045c7109445030a385c4158fb3041220a48c28e4b1aea33748c790270ebe15447ad915f22c246643eb8d02a31f20ac4148de9230a35d48c787e526fe40e4367883100764f4c1ae81510a7e45847528db718e5362e72493669ccf461c1cb87ee9b970f546e58e671ce53f6ea128fda9d8b461c7b24d658412511492b4fc19f82062c6b2882b269620e26b2cd651d8a20ec6c58ea710613b1641c82092075362e6c5935510463b14419823500be20e4753921905e63d826b2cc991a6a34e470f4ccb9bc6017c6658d6519853d86419883105263f1a753c6d51d4d48664088d351a7a3a8464c8fcf1b6e34e474a92191f224d0c36e86db1bd2208c41880331ec13a9e4088e94a127206c8005291a1be4e3a946cf81251a4a448494d8b904e3b144198d8b1aea20e4a228d351a7a062c734903b1076392c8e78ea71d2a326475086d51fba20c478591d29d4f3b149de88329b17209c76288331a6a34f464c8d75107251141cf818b1cd240ec9a5883b1c9620ac75087f51fba474e4139445031649f49a187271062474c932811123c6488686f8de9271d3b166ba8839288a34e469e8ec50316488489e8fcf105607ec1165221907248846c58ea71a7234f47628de32182452c411811322424d5c8cc8fdf0e4e1c1441d8209208645ea910c8391d4e321441d8209288a495a6c5cd391a7a34d46c592211055362e0c58839288a07ec116534ba88a07ec1164ea79072511407e818b044d4d5e0c59356990b34e469e8ec51a6a1a1471d53c39bc643049e1541b9452506a90aca31146628a49089214a20334e469e8d35244131ae3458c6aa3b7145c8ed85170b56416c7258f0503d620e480991872201476e7dd883927fe44048094efd8b5643d48405361a6c220c282dd03b107135ce6b9835910621b541cb944520b64acc734882918b235cc1ac8831045a3b4477e91db190a516c2ef8f590e561a2c86c4f59a5763d64753934b1e05476e1cb91db07a644fa6b9cd73072e511482d8d8b1ede20ec116883105aa0f44206838d0722206c97e4d8ba52e1b547c8929f1b16208a7b7d44520b63b447b691991ede20c416a88110e524cfc41180331bf20e226b9d4451da2416c7b786d51eda20ec1cb944520b64acc734882918b23dbc1168ed11dfa35cc395924f10364ee2927ce4b28b63d642ef8f031aae493a9dccf6f071a209ca22839720b63b441168e4b256639d46ee81e5277220ec203913ea773473c7b692971e093bf691e8517104e416c7ae8efc9f833f0441c4c65946229427e0d44503163b426b2cd651f814f0e68f8822a1eb516c2ef50e7a1ce43d49e18b3a99eb082467a52d7a5ae4c444144f399e723192910d42524414106813875f1eb544be39488270e1a512c897904126a61eb468992289c7338e49dc4d0f9c9608040fd8d0f1c6d368672581fb040242ac4148d0f1ce220eca1f8e351b413b5e5098a111dae3f0a94fd4251c9244f29efc18b1ee9480e1cf8eeca63340ac98c53cda79a062c90153cd8ebe409c6ba8f5b23d24664a248832a76b4ed42af51e983164db2649cc931d6647a268fc18b223d333659782571659433e8c390cea28725bc04c8970a7bb3e444115319a63220a26efd0c11065419e8338e60a81f1f0c36287e6a6b30b549ac4ccba6aa208a79ed445107132366468f3c9d17392441c8e8d10653eee7dd8838a413482491b8c991b394bde69d8d390f864bdc77a545ba8b63a2c66588310daa35d4a0788391bbe166c0c6822d1c9617449ff93d510661eb49c68da524ea1f9c85592089997503c41c8ddf0b3606341168e4b0ba24f54419918720264ffc3d68ccb27ba3bbc9c682930d8a450c66192b3199a347a665cddf0b3e503a9eecd75281e516c41c8ddf0b3606341168e4b0ba23a2c9ea8833230e404c9ff87ad1dde4e3414991431b4a330c95992751c5e3336666882327ba482466593cc9bbf503c2e893d5106635d441c91872026377c7968823010a4f7c94f90270ec620c49ee8df70ebe0a4c8e24df7a04e04b408a8d9f0ebe1d8c418938d1bee389c11a8cd7071d4a7ea2d940f0ba220e46ba8e8b1bbe3cb441193df1bc64f5441991872026)))) (q (q (ReplayFast.packedGroup 6 0x4d4a7b6cff710523f048c98f3d26f63db46368e851a264d4a742ccc31bc650949e18e849fef20e48c98f3d102251143dd8ff71d2a1b143678e6510664dec678872726163a840c58f0f1c96359c687934b0a7614dc685919522793a16706916303163a12732ce950daa399488688229ccb464c79e88111072511474a86d5106237f47f886cf0fc61f847fb87bb1f324d5428f8e6525c242048b1882b0b5e3a8471d8c6d0d1e4984933818d20ee1e7470b8eb4a4c314dc2f185e124c236a489e93eb20514b867fb93551072464c79e88111d2a1b544188dfd0d9e1b143f187e10f763e641cb92e1207e4d4c8aa882b0e4e49b42d790eb18da44c4a2085e124cd3a568c98f3d10221c8c9bd88331fee46643dd8e951a7b204472d912e9d2b516c3f890270ebe3d6a7fbc839104e464c79e88111f32476c4118ff70e521c8c74a92c7271e378c79692ab0ebe40fa7fbc83923263cf440891db10464d944198827072e1eec7cc87e30daa20c46fe9129207e1c9c7fb913124ce34f429d9426a26341dc3ce8e4b239e203269ec83923263cf440891db10464fac74093651066209c36a883122523fdc69e8dfd1f321f8c81f87270d1e3fc436792670a7644c27fbd19310723cf4408936510661b544188dfd1f32209c3f1903f0e4e1a3c1cb8eed05d23fc498a8c6d258e36bc9c78d9b1bc63cb49f590a11fee367c673818d24ce14ec29b902924b2188426392e899cf05dc673918ea07f20447f887170e0a4b1c9c793eb285240fa9b2c83923263cf4408937b0e4e1c148ed8823258e43049c74d67905638ac6b38f729e7b20e4a22883b1e7a20a41048f0e9e7b3cf441c91931aea3e649b28827072e4c0c86c938f1bc64c8441190c110664e4c4188dfd0ebe4d4c68c929723013466a1493eb0e5248ac68c903fa052499c0c68599235e399441f53939aea1b5494092ab0e453fde41381111fee322c0ba4dfd831637f2898d3531072209c1cb9193226231b46ce87290e1e4e4c814859924cd44c68989261205240fa86cd193107220ec9b28827072e4c0c6ba94451f324e146f48d7b1cea3c546ee812310463a049c88d8324a24dec41990d90ebe4a0441891291b9635644144dcb907220ec4138397260635d47e08209074e4b4c6368d9d1b963c3286cc8391076062c86c4d59a60635d492888270246208c7c88e650cfe1a3ca138c6d1b3a1ca43e1870f1ab21fc48249453031a087c0b3856520523fa473f8ca119f1509e7c89251284e44c433f868f205220fc81fc599207d4d9641c91931aea4d94a188de921ca4d544119329289a1d7c690928110620b54019935926ce1f849388db71d8e1c9c8cc937b1f2a20cc179805f046a3bea763d431107220eca228f591e1d4d9e9aa8823232635d4940883100660b5495d90351bd220ec9b387290e4620cc7ac8ec7192a37e492a83491d9a49aa690d0351932415c9f08c6d1a415136a18935510464aec81a93651e7a20e48c9944510763c3c9ef8e4b1eb220ac2d5944d1dfe49747a28fe4a89b35d439487270d8a4664a269356a65350c49b28839232635d4a22883b072e4c0c994818b1e1e43647ac8726a6534d5441181230b9a40d48c98d751f321d7c9408831237e20cc9bd932926ce1c9c81e8fd11fe631b40c687070e064e62a18d365107250c44198e07072e4604970ce5b1df9381e9b288391076381c77f90571fca0f5c970882a9c0f4d9441c91931aea20ec661935319ee381c94b92e11a9e16ac39487230fa237cc6b28d2919fe4572703c839288a20ec9ef882aa86320e48c98d75288a20ec9bd8e490e461f84a188e071e1d50c68c98d751c9220e49bd87230d9e0e5ca189180a6cb20e4a22883b1052082478751bfa6aa499279ec83b1e7a3bfc41c91bf26ca3bbc7f283d7105643246b28828a6cb3bfc9b251bfa6ca209a79ec83b10723cf44138517237e1f84938915b288a3f0482288291d6e20ac9c0816b1c2d46fe79e88270a2e20ec8df87d50fb6456c6b98209250a325c7904d73a37e207c0c5822ca37f3cf4413883b23261ca43918d292672208c41c9445237e145c6b9822d031a379495d90351d8e48ec41583d71ce60f0c7a64de5904e145c7069353198637943ef8ec51a324fd46b6904d0aca20ac6768e190a7220fa6b9c827040208247ac882b210220a26f9d1930fb61eb46f94f3d907620e479e818b1c2e35cc4154df9878a0f1c6fc518fa31e20e29c2c839288a062c1135383901e4e0a8fdd1e123f64e147768de324133bfc9c751fb875647ea9c2cd9f270a05d27a1d3531dfe3bb28edc827072e4c828c9c839031651147685049845a39a47259048a28b1dfc8a24fe1a15641fa89dd0e52275463e1cb9012a5c34b844134d4590663ce46a290a91f8d48ee6ba923b104e062c41c918f2076392c7f082270a2e464c4148eb723b61eb47c6907ca32735d441c903b1c963f040fd82091076464c3628f8d1e861ee481387f0a327209c781919327fe1eb4904523ba476062c62e8823024620e482d8e4b193a3bfc7248c5b25da3f94419907d03d6017c8ba857302f532766ba923b0316317441181231072416c7258c9d252e41f49a8808521ea4aec86150f59aea3c246ee935121ea430a64ec123227a02142c18f091bba07948bc523b9072463c6ba818b20b63f841138f43204e35d40c5905b1c96) (q (ReplayFast.packedGroup 6 0x4bac1168e4b1afa4d7c839882b19e6346c41f93a50cfe39a439388290e0636742dd8d0d2091346ea228ed1230e4c0c68d8e590e4d346ea2287171a361c1c41d91a3209148aea22875f03163b446ba918726061c8c72cd45b230e4c84411818b0f4a4c0c941923d022e1572941cf1f25054efe9c292c1104e461c9df8d752642208c8f493030db641e42238e590fce1ca4391922b271e1344418868f1bc64f5c68d8df51f42485c0ba907f276e3f849da8e4b1afe20ac6c4924123dd3e867d093f30b3240b295dd38518614d7e9af9012a58351140c592c1257608b2960cd7503164b0441d92d11c0220ac8ff94512539380662d86cf26a21f928ffd2c1107620e46ba85210eb647fc70092970f7620a47e0922d272a3d0a94ec82b107620e494e91cf0fe6444c7f652bb9c964b44960883b10724aec6ba90ab03f638043f68d791ce21fac41491c10ea620c43678e351b423de481a85af0a8e4682968d445258220ec95d818b1aea461c3d587ad28a608b4725929d1ef207ec9688830a53b20ec415929d1e0a48dc8ba85b321194b06a22818b1aea4b043d694531972433c1168e4b0412101c4148ffd281e38aa960d2c1031635d43f2936d106639249a852c1a88a4aec0c58d750d9e1b1436a8831045a371c725820904020dd42038829105632e42d5923b20fa4b048aa9179104650347ff52bba88a35d441c875f257620ec6b291bf10523f041048f590312060c67a86cf0d8a31b4781931f01ea3bbc7dc85df208a16d47d793811056025c0ae83d7107a39e464d8e729ddf461c7778e9f272f4e5c4154cf59f8220e43f291870f5a415c74f8cf518ca20aa7acd445257620ec8df8829041208b28dfd4451aca4aec41d8d75237e20cc7248685031608b4100882b1dfa3b447ac8726a37f51146ba875f281e359495d883b031646fc3f291870f5a514c7b290b3045946fea2286cf0daa20c41168e4b040220ac71585ab1dfa514c8df915a9acb359472d88329acb511441c92bb10763594414851f1046145c91e818b2392452c96f853d0f824a1411652dfa88a1a1472488391aca20a428992df23ae40241168e4b040220ac2d58d96a167392c71552d1a5a220a295dcd75257642cc3af921f10521eeca078ca9287e514c7c0882b0c3638aa90fd4451f82487c98f882b20fe473c7259237238e5072859c75f1072461c88987e5216620a47e0921f245a4d3463652bb8ebe35d441c92bb230e444c3f28d51216620a47e0922d25e64e540c591aea57735d4981875f10724aec66193430fce446c3f28e930f721eb4a2d8cb91dde387c65a83151056362c89790ab106646d4179918aa68735d498192bb26a64a5c7c0882aa5771d7c6ba8de9257640d49aa922d1d42208c7e080fd26861ca43938829190a20c436e91990f7632a44198033192a32e4665823524aa45cc77c8ce519a249aa90ace4d24293e06a22818b239e08b472581fb2156408c7388e011f013de6a22818b239e371c1168e4b03f642ac8118e711c023de29f1d445160d319693a8f72a88b511441c4cc19036444c66093031066390494091bf106148269048fe49c7720447bf8c6d0d9e326471d5283a5064e3a9c6ce49271a20ca799c83b1e6641ba91bcd3b246d40ae72a93f915663c748778abd155e40ac7978a1b18c9325664a93e2a3273924419510f98b6443a8afc18d0a9608b4725915ea5531b3c62d87a925513c16415929d1e0938564088d0b1c294e1641c93851c924c0c4199187072e464c02f90a71045464e41c91931e7a20449c29303072e209c1ca83cd07963f1c8cc8f7d27c240d43628f7e9efb20e49c29303072e209c72488331cb620e41cb8f7c9f8f209c77f8e4910663f949819187193220447e3912b1eb632ec3af8f3910521eec9c18d21248e31b441885af1f2a42f48b14f39a2221d7c79c8827214e208c11a88310daa1a2c635945d254a40d42298e0d017e00549e753859072464c79e8811270a3fdc4148fc11eda4b1c07a80fb26f6209c9b28397271e20cc8f092d31bc63cb49c9883105aa44a498a8f990e521c8c38c919922a6366c1d690a107a2367c888914f048e093c12c917304da33a441e818302ed454e419915305d24ea27ccc83923263cf44088f9926f64d9441993851eda3fdc4148fc1258e209c9c78f2d1bc64e4c4188dfd0ebe4c5489482d5072e4b4c8f086db1dda0ba48888d9b075a42846cf8ce7031a087c93392f91e8237ec8fd91b9036a3a1a9bdcff710523f048c98f3d10223db4963851f26f61f8468985dea6f720e479e8f6d1fee20a49bd882b03164d2a9bdc83923262044391937b10664664394870d1f32147c99c88291f824b1c7208e1f225e42a469b8db30f5a4afc9c492ab1cba455441884231a8a1d7c9759045262a0ba46528dfb222247727b6cff710523f0441c91931e7a20444118f6d23b63c0c81a92bb25253db6411883923b6464c79e88111eda1f84a2d872326f634f44194f6d90463db4419942f0daa4432a17d42f10463db441c91931e7a20447fb93571d0a20aa9abc7232332208c419805f24764d5c8ac928124ca20c2a17c8231eda20cc02f883923263cf44088ff71a261ca4391870d23323a14415923b1c8216d4a1793571c3e33fc67b92812712460c418847f24ca464480f8e309d0b20a40c5934a9a2720a47e08c6d1a26) (ReplayFast.packedGroup 6 0x447a9a5c18b107220ec93e934b207642ac9a88e4b230e516ca2993211c2a4f729a8c18b2076204436793511efe20ac8558d7c9eff062c40886cf26a234dc7bf8d351a6648ec9558d4d1c824b3c9638828a557378c95552c790221b3c0c58d371efe466469a8d331bd24b1ca25941323c64df4411524ba6c2492c41994492786494277ed41f10714d5628f93551df9430686092a1271d347e6f18d1f10453c7e78f9290a60f045c9838f152442208a666cccd1b35395672a93251d55507e93e941ea02f2cb480b825918c5507e36d941f1056373c66e81fb040220a441d88111ca2415c0c58da499bb062c8054dcf9aea1b6ca0f882b1afa42ac0c5900aa83f507c6e788310ec64b0466e8db920f2415c9178823260e36e483c8dcf1062415c91788231a56337422993d51d6635ec2ae818d1ed2416c2be8e4b227a41f46f08e6925d54f566e7883108a641e466e93d51bb615742be8f68a0f336e49608dcf10621b8466e8d7520f23a0441191e51066415c7468de3277a4efc95587229b9f507c6e78cdd0db635d48138e09069e062c7f9938d1c5d409e6ba8dcf024a33743af9027242e4532704c34f1c11373ea0f86db1b9e208c66e84472822062c6ba93031d1a3fcc94192fd1bc63b446375411a8223cb49ea4ff38db6062c6ba930326a236e2a0fd2c1104d373e6e78cdd2641373e91d818b1b9e507c09188331fe644ea746d30320f239029eaccdd27aa3904746883299bb062c66e9312a77b3bb49de8eff1bbd4c4e8c386db1aea36e4989875f26da464c7174ddf9bbe39026e7d2c1104d3da60c68f691b9e461c735910b21ca167c36d8e4b25da37ac6e9942510664d847dd8c791eb620ec106909d1fc95096a1291011c8244f42fc8c92a13b42744119187073e0e84889936105de1b6c05980b7284e3a4c78b8115191a481a78bc83b1e2e3c1c8cc9051262e45226e9cfbb1f82082441d8fe51ba642648cf8f5aa1cb3eec41390e51fca3bfc72093530b0e440a885cf69230e442c0c68e6b1c963da48c3859f11321b6c97d917522ca3f3c9e68ddd0db6461c1cf91131b9e3d6ca13883b1d26331c3e185e90172481c7ed8c5d1b461344419882308a6391408a883110fe3c5a7b4c18d1cd6392c7b486db273e4bec9d891cf22c94ec636d93b11bba465c9ea883326c248ac408883b1cd220a40598c58a5f74bec855883326c2509a9cfc18d1cd6392c9d8938d28a642744118d2b22ca426c10090ab273e3ccc41d5027a8b61b6c9154db98db635d4915513b9c9244ea6acc75f101e4b3a728c6db10223942799c6db102235f297dd27d25f54aee95d8f32a88b51146ac5257a88a495a9efd44527bd402ea22822ca7c74f8c8054f83a7c63e0a6e7d445044d41aea2282269cd351147344f19a5763c62a02d3e32809331ea228cc6a29b51148a6527da88a49f2831d2bb20c543ee9f190faa137511484d4e6ba88a08b2815d445044d43ce9f18b37169a2ccc5a48b651e523b548798a29205641c4a0b8dd1264e39ac87d8b6920d6373a9d8d2c1104d4bee6ba818b25f6492ca2452fba88a062c97d93b11b7235d4724902710524ffc8c392c128a6209c94d88312396208c28c822d1c2e42ac811883b25ca45142989024a7634ec484a818b288a1d6c6ba8e49204e385c11693ff0e4e3f4c41d8e4b21561ea47508d0b1a1142569d8818b288a1d6c6ba8e17045a20ec8558d7d0e3e4252684cd0926a54ec66ba902710524ec43dd8e8b256a4b3c6be918725824c2c38f92e51d3a062ca228e171d1e08b2972d44525f6409c6ba8d7d25ca1b143678e490aca432c0c6915f1c2e08b46ee8e4b1cea342c6f49352a617511497d9027105235d43dd8d7d259e461c97286cf1c924c2c2b2818d1a1e08b2985d4451aea3924985902710521eec6be86c50d9e36f40c6859d045a33c43938e4b20523a8468492249b7b4bec81388291d3a36f480e8d751c924c2c3dd8d7d259e461c74592e525823fbc36a8831284a424475790411046369c9fe8fe31c360a4c3388e391ae241d46cf5041a582461c99051458b3e1a142b2853122894ad66ba9425256a46648204e8ba582209a9d8d445107608040c5822c9eb7461ca1388b32189409ea2281fb031608b2685cd0b10754bee97d818519b94beea2292fb1aea061470b883b230e409c967934b1051409e0c290270ebe3d6c9b09199106639249d84e518f76394297dd2c1104e045c97d81851d163d729d8d4450aa235d40c293b10d9e1f5c687822ca7ff51149c290ab04594256a22822d2696425441493ff259d4ec60c89361106639249d887229a1f343c3934d0b9a16510a9d8d445032220449d84fef9fde209a7bad44502e63dd491d882aa70b4e143f64d7da70a1f9a6a0d3850fdd48ae9c287e4a84f4e143f44e51a70a1faa6dfd23d0ab94c869908826a5534e4495450eda7c643b46df4ed5a7c63b546df4e479c8e3942a0bd3e3282d3c9e9f18f26a6c31d8c9b052c1a70a4b02869d3e321a53a069908826a4eb062c91d934b10554b3e9c292ce999b333483552eb9076204469c4ed1a88a48f40c58ed11aea4e148c39303022e516c99088230ebe4bac93a8e81271e4a847e088290a76509a740d44528b6461c990882321824fac7408de3022e4e1491e818b1da235d4981875f24ea48ac6a087cf0aba16642cf85a72502))) (q (q (ReplayFast.packedGroup 5 0x5dc8a9911120363a4c3db87bb1a6e31b471d8d9d0e524aa438b87ff248245946ee8f7b1bf61e942b18dab24bd34de7e092652182426c69b882aa03720ec93e92651f824a849c7942927d6430484d882b2016392c835875f10223b0c80d8717207e350469bcd371ee62a8c9884d41902231b471d8d9d1a821e743d4928c98b73f0441d88112016392c835875f1a7248ac9328c5b218339248604c5b907641ac8c38d592872444c7e0927d1022402c725875f213620ac69c922b24ca4a84894923b267640048cc931118da38ec6ce8c5b221e4e3c2118de321be37d43d28dbea623426c56f882b2476296441d927d1dfa261c9888e47263637547268e5527f2393c90a8a511cc62ad48768aaf21de505c8738abd1e363c9c5a292b91b5e372472b932721c6419ca025327907649f477e9311130e426c415931b1cae2b7c91d8a591c8e37547268e5527f248545288e63156a2abc8779417157a3c6c793932720de418c8058205205603ec07a906b239a4ae45ef9061206228a464f8e61155643fc7989405286a2ce45b490d11ba243ec6e092bb16ca466a6e8cabd130e3742800c83b24fa41ac3af88110daa400486293029ba337446bb90711b9a3b5ca1d5031822e40c4913835d202948ae41d927d20d6204441886d52002415c91550679e6243fc55590671cbe28a490890d4a4e702149395199a4fa20ec83591991c7634dc4088efd2016392c3af909b105634e47e0924b26064a047b98e271061492e41d8efd1022461c889922b1c4f48ec7e08293106639249e190c11c4e492c720522b907641ac3af881110621b54915519ba3364a9c66692fea0d720ec93e8efd130e4ae44088bdf20de306c0c5906b01ea03ec41c903b1c9630ec83193511dfe4c0c97690571932316c72492031fca444ca1c92d71dea20cc5b88f291c8e34ec9b09087259e37544148abd1c9a485493a909b040a39545288a59267620ac56f93f91e5e208c6e48ed515662abc78e8f1b282e439c7af86d50896399c74987b71b8e33848cc8d870c7a502c98c932d149641948708e5f20e24f8c55590fd1452434ca1b93c099c320a40c58ce10715371e41492750316371c1498ce199c2401c80291e3032e321c7c94f5f9c8e37547268e55242a29447978aaf1e363c9c5b888330316306c4188b451b8e3d7c1499331202e338451490071dae435c75e90dd21e6506c87c9404a49737a44119273a4e600cc0e780bea6a3062c41c883b24fa40ec725906b10224d44925907d10521eec967918728a63e349a58eed25624e5a83ed27d107620440c5883924964d4481d8e4b24ea426c4158d3920fa3e4489e88231bc6) (ReplayFast.packedGroup 4 0x392463688330b760a4c8b28391068a367ca068111205d4a5e835883927be20aca0f8d75218a4a5c7c853c3a0d64f7c415923b0316378c9e18f47106604441498d229f2341ac9ef882b247645347c88d1f18ed3a4e835927d283e20e46ba90c50d9e0e848c394271d260e7c9a3818b1cd220a4967914918fa1b544188d8f27be20ac94b8fe51dfe1c9c34288331f2249929a3d06b1072062c9ef882b2476495c9a384071e0e05e47ba8c8b1bc63c246f49208a83f41ac41c818b1cd22aec414941f27be20ac91d8a59229a03ec07a927d15be495c5ef89870ebe1d8c3ad875323d23ff4a0588330822103c2038f87187644fc72493c31e322f4c8a1918728720e848898e411c423e0aa13d42711524e1293ec0fd229941ae41c818b20d649f4805882921363bf4415839f024a48ec9818f1f02e6208c6f18cc11d01402e41d927d2016392c835875f10221eec6ac918728b6415ca299321260e3b0c81f88229dfb20ec93e8efd2016392c835875f10223f0484d882b1a7248ac95088331c92362c86086dd0d9e208c7b99272a54348ac41d88112016392c835875f1a723f0493290c116e230ec93e8fc1107620448058e4b20d61d7c84d882b1a7248ac93290c1254244a491d933b2002466462d9303239e3c7c7f8938f247a045c6f193eb2852)) (q (ReplayFast.packedGroup 2 0x404a9efd06b10724f7c415818b1cd220a46c792830246208c9aa8117247a49f4981941f229a39046f48d8327223164a225283a0d620e493e930303164a0c7ba88231bc633049904e4ba83e41ac41c818b1cd220a492b8e4b27be20ac6ba923b230e0e7c86294270daa1f0441893471d263eec1e992971932) (ReplayFast.packedGroup 1 0x4b04413906b24ae392c93e8407227d49f641c927d1c964c0c0c58d751b1e20c436a9281282a34ba6c7d06b1072392c0c58d8f250604949ef93c307a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1200000200000000110002010000000100021000000000021100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1200000200000000110002010000000100021000000000021100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1200000200000000110002010000000100021000000000021100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 65, 108, 113, 128, 160, 169, 184, 188, 225, 249, 252] 0x1200000200000000110002010000000100021000000000021100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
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
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j2.mp hpred)
