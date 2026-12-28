import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12a8a4)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd0d9a244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153876))) (.fork (.fork (leaf 0xd619431843) (leaf 0x107607262)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1cc32835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11e80c)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x111e1c436)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea1942a845)) (.fork (leaf 0x1d22c454889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe5dc4250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11762744c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4d62234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22644b889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c6786f)) (.fork (leaf 0x15226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x10a60d418)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f80e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf63ea)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe2dbe37a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x17e2dc578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da39462865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbdd742e6)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f460881)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf7de825a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x1762b45588b) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10fe18268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x103145) (leaf 0x121892)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10616f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa3ec798db)) (.fork (leaf 0x110197) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee5d5254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x7506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf23e2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12781e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x113e2026a)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdb5af24a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc568ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615266)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcad8e240)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc638a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13783e)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722844c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778d1)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a452889) (leaf 0x185703604))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1338b6)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758723e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12e25449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbfd782ee)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x87)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12e82c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45288d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xced96242)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x105e04262)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1388c0)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xed5d3254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b9370)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1358ba)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639471863)) (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63d479873)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd9dac248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738e5)) (.fork (leaf 0x102a03) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc9d8c240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1025fd3f8)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5388)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202384688a1)) (.fork (leaf 0x1e61d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb5d64234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf0dda256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xea19431845) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc658523e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f73ec)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11d88a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144681286))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619430)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c54869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c145) (leaf 0xcdd94242)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1318b2)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11c63126e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11a804)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c718c7)) (.fork (leaf 0xf21d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4581300)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfe5f525e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe25bd24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da394568a5)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11462126a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239452865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbcd722e2)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12d8aa)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb035e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b3))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x134838)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcbd9031e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb7d68236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023c4748d1)) (.fork (leaf 0x13623c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xba15426845)) (.fork (leaf 0x1d22a452889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x130830)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x116e2626c)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4f01e)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023fc4087f)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11161b434)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239454869)) (.fork (leaf 0x20220430841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x101147) (leaf 0x122814)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xea1941a825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeb5cf252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11e635270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148860))) (.fork (.fork (leaf 0xe615429813) (leaf 0xecdd2254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd159b244)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1328b4)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e88c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6604c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfbdf03de)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de33c5788f)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13583a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb956b236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf45e1258)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15626c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10d613424)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a626c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc31853) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5563234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de39c5786f)) (.fork (leaf 0x19226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219431825) (leaf 0x10ae0e264)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f725e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe35bf24e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d80a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf85e925a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x143856))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdcdb224a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3783f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x109145) (leaf 0xcd593242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x131832)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb355f2bc)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13225c4a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215429845) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x109e0c264)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x79072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f82e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12789e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f636c5d89b)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x113e2043e)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc78881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12d82a)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdbdb024a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615428)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcb58f240)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c7250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c678c7)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1378be)) (leaf 0x1121dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b22844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10c611266)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758730c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc05792f0)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c45682d) (leaf 0x63e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11161b268)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcf597242)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x105e04406)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeadce252)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11de34270)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10416f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeddd4254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10960b264)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ea1d439835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc357f23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf225c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x144858))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe0dba24c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee35c5b897)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12581a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10de14426)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c728c9)) (.fork (leaf 0x104a07) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xca58d240)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc6250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3946a8c5)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb6565234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023c4778e9)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x133836)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xffdf825e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbf57723a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x110e1a268)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2022043f861) (leaf 0x140850))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xce595242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x105603262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x138840)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1d439863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722644b889) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12b826)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de39c678af)) (.fork (leaf 0x19224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1d432855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf625e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe2dbe24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3945a8a5)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10213d) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf75e725a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1348b8)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121812)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e00260)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be36c678cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce39471863)) (.fork (leaf 0xe618c29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd85a9248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xda19426845)) (.fork (leaf 0x1722c454889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10ce12422)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc32855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5b036)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x111e1c268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x104147) (leaf 0x122894)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12a824)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11ee36270)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11da14dc29b08dd15f62c488290acd15962f389d30bc10e3e1bf838f128e239c2ae4563819603342394561932e18ba2afc8e911b610b22aec6df10ce20e22adc7530eae11c22abc385104a251a2aac3551275153e1b987ab0f490efe4a28785077e1e2229cc51d0a6f0bf417c846e8a6b24ec1af852f80da029228ec29d0991146e181830108dd146616f82e508e5145e6d58dba8943128460845158942303a289c4a1181914462508c0a8a1f1284604448b89162ca2286c48b164d142e2458b248a13122c591450789162c8224ac495163513be24a8b1889c7125458b44e1892a2c5226fc4951625126624c8afc89bb126457d44db89322be226cc49915ed135e24c8af48947128c55144d589462a82269c4a3153d13462518a9c83ab0754542449d893a29d2267c49d14e5127e24f8a668927127c532448f94ae123c2498a48899b123c522427b926e09ea137c93304dd0426499810880a324dc028426d84da1b844a344cb91ea1be442a44c9869a0cea263c5e713861792262c93b007a0292201c4030987160c2f244b18aaa155c4ab44a788f613ac3af84e4894b030449e44a1980a0004603449b80da01920a9c1530b95015e4a182b900ae0b0224ccaf108fa2bca24acb0f0b1e2c42248caff12f62c02246cb2b0b5a2cb2245cb1d09022c7a005caa70016125c2518ad909162a545518ab300162b6c55c8ac289172b2c5648a8b12ee2a32005c4a5094e128c5528497152e1284544849d14f6126c2468491092a1264245800b1b7236dc505400b80162862245c48b144d126624c8a30892b125451f44918922293a246c48d14bd126e24d8a6c894f2a9c55b44a595722b1a247c48f146611e451a448f891e28da251ca9908fe2a6a24bc1d509422a1a0eac4a3094a125c249848f14b2296c5298a471492290c51b81d51469129624f8a688947127453b44a18942127c24d8a6a8943127453c449f94c2000c531449d94de11ec538449b891a125c52e448d892212345264491892a124451e44958932125451744998932126c6db8db51411126e0058a168933122c5124497891a124c525448d8922123451d4491892a12445164495892a125c6da8db3140d125e0058a14892b122c5114493891a123c51c448d8922123451544918922124c6d98db11409124e0058a128923122c510448f891a28a424784911b5e36b450044918016283a247c48b14391236246848f1b6236bc501448f80162842246ca1f091724dc50d400b92662832004c009137a002a244c0091376002a243c0091372002a242c009136e002a241c0091362002a003c0091336002a002c00512ce001a240c00512ca001a23fc00512c6001a001c00512c2001a000c00112be000a23ec00112ba000a23dc00112b6000a23cc00112b2000a23bc939126a254a239c93712662542238c9351272253a237c933126e2532236c00b12620022234c00b125e0022232c00b125a0022231c00b12560022230c00b1252002222cc9250015115e490800a889b2474005444b9232002a221c9050015103644b800a8817205400544099026002a1f9c80d00150f563878006878f1c3400343bf8e12001a1d6c707000d0ea63818006873f1c04003439d8da6000a1cdc6d100050e5e3678002872b1b3400143938d96000a1c8c6c700150df6361800a86f7168400343798b3e001a1bbc59d000d0d762cd800686a7166400343418b2e001a198c595000d0cae2c98006864f164400343258aca000a191c56300050c862b080028623157c001430d8a3a001a185c51b000d0b5628c8006859f145c00342c38a2a001a158c513000d0aa62888006851f143c003428d8a1a001a145c50b000d0a262718002850f1384001428589be000a141c4dd00050a0626d800284fb1364001426789aa001a12cc4d3000d095e268800684ab133c0034253899a001a127c4cb000d093626480068497131c0034247898a001a11ac4c3000d08be2538002845b129400142298946000a10bc4a10005083624f80028407127400142018936000a0ffc4990005075624b8002838f001c24a80048377001c2498004833b001c248800482e3001c247800482df001c246800482db001c245800482d7000c244800082b7000c243800082a3000c2428000826f000c24180008257000c24080008253000c23f8000824f002423e800a824b002423d800a8247002423c800a8243002423b800a823f11c4004411d88de002208dc46d001104662348008822f118c004411588160022080c37d001103ee1bd800881ef0de400440ef86ee0022076c28d000903ae144800481d30a1c00240d9850a001206bc283000903561408004816f095400040b584a60002051c24b0011026e0948004812f048c002409582420012049c11f0009024608e8004811f046c002408d82320012045c0eb000102260748000810f025c002408581260012039c0910009018e047800480c30234002405f8112001202ec0850009016e031800080b30174002405780b2001202ac0570009011602a8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17cc5af4383870611ba23ac00908e9030e061893c898717ac261494d8aca233c2f7847680b301642394917922e2952482c9051afd252e4828d7c89a7134c56a490392062a02480c901151d227e0f181e1128611cc132889f058124e60d7897d036524de1aa8942926b040c04d81b0926731dc1738c7891db11ec17e88ec8cb32eb432c8bae9263331c3d88cc8925f250c15c80d9057524b635984b30bcd24ae5f5819517d124a65dd8bbd175a2ebc5d089991731190e321893e857b0af44a14925814a24ea491c6b30d2124862948690923b1a84349491b92860b044b582bc8aab155426246bf8b2610c21e7c3d7134a0f3a35bc7ad0f52255a056c93b015a25ac0544675928e09a421f83aa848324fc0ef81da847b24fc2808674832b1adc4a0823d048224fc35f893c832706540c9846e86df0db41b7893d123314042a144a98b1a177224cc139040d125e08381ac892b0ca43d889448923251c1bf83e50755122e23c84a883ab24fc2c286530c8d002e24889190916125424e8b0d0932002c55381d5155e2ae4560400b9572125c5618ad700162bba48cc48d166d12465a48b471232124459c4919893a2c24277850d09bb123459a449d89ba24642698ad7093a125c562491995da134c5698ac915962bac56f897915b9134e24e8ab91581127e2478aaa893b123c0ea8ab0891f134c48c891b093a127c48b848e9237240c541491992022a4248bca510982294a487cbf7000e2fe2484cc31000a30ca403c943187e0a846204373900e24f467b837319f1201e67b880719f1241e48389471a9e220c6a849079a9e0fa46a849059af6111c6bc44d59b3612246ce44a39b4600246d2449783aa2ad42518901092e2a520eac4d5120a240c0ea490592022a4a481ca7d127601e453f46fb98461bec61241d383a624fa480ca8b01062a32479cc71190a321c63b8c7918d626ac6314505927e1634357850491db01bc03248eb88ee23a623f847291bb160c2f147418e8223721dccd37077234e246ec74708ed18fe2c780830c7e074a17ac2f5128523662f088cf04ce11da469c9471076279c41e48d1927a0aa41858544919f177419585e0919b0bdc17684729197250c01c82f7057507760ee893e918f24f429483538d66150a193c32706a6177a44fc94303be07840f2847305d2227c4aa48c582ea05dc23748c392860b0402b894707660eac076809708e5230606b8472917f0f7c1f58954917b1be43d248ab92920fbc09a83d0914f25cc0d848a383c203fc0d948a18ac611cc01b80ae913f250c1ef82eb058122760bb80649137251c1f38381075522661c6838b08dd225e4a2878913ce1e2a146c93d0a8e0a342a148938a320aea3c2c785128920de41b894690f71e943e0879a90f3074c0ec809110ef078c239487180ee0292437c88f0bb91f1e69b886b1a711f0e3e187c708ed0e461c8840912ad21b62fd8956835b06b44b781b087d30fa44a4477592920f5c4d483d08aaf155c1e8465d927e109420e81d283e32eb40f88bae852f1dd414b465b8cba196c4ab48518bca26fc2f147bf92821ac431086968f731efc3dc8476908321b44388956905f23d415487a4805b00b449d482596c62de240acbad03ce2eba409c8f50eda204637b880f8f4a27143cf40c5818a24f2406c9410b521a6a3c6c78d1289202e44987ee8fff0dfc34647fd8f4a271c3d14207840e25023fcc85913d621723f8c56f0acd1fbe4a483cf13660f4a201c40108051fae1e78948890b358c2428d648fd3244449347e79326081a3e2c56f08e11f0615486bc8f77250411b86ca8f6b34dc69c887310ea11da381c6f911ea1c0a063c0c712791dce3fb85f8818324f44ba80c08a070cf44d683388107020c281893c8edf326c65747639a06120c68247239b0a1c8a3b0c9af08591936326893e8e4f0dfc2144487890e363a391c4871b191c86432886312ad19062d385890c811c7e1b389548e1f23c447589568b9b17342ea85ca8e1b10bc4c884268e171c2c2a44209928208244c782048e1726fc2a54709922223c435c89268e0f17141a985c28dc323d437047058aea11da381c6c90f351c06222817908551bfe37687a28dfb184c2b346e7888a10aa369c8fd0da51b962d486a70bda17922f8c5ed0be2255a371c73d13861cea370c6f90f35121e6c484871b151b5e2c688548c5718ac31484708da7163432146c98ede1b22368c69513ca1a6a313c93f0ece19d447c86790c920cc423b46258c4e18942384289851211c2367c58708e11b363f987a28d9725040c682048d931db423846c78bba275c2ef427b8dfa09ea362c30b08ed1b0e2e189d70b811b0637987328d1b05e434646bd87aa11da0f5cbad03d62eba355c20912810efe1df89448d1b110421646878b36132a102c205128115ee35986948a0b24fc31088f70c850a5e3b98470820f041c2bd89468107020c282893e85230a5c148846e85370a8c14d46798f360ea43d04675927e23e4321464188fa18642b68566822324fc08881dc8c7b250410a81810415181e2c485dc8bff1bdc3cd45f98f4627b43d045bb832224fa2d1c8f50eaa1e6a2d0c5a70af9167e39b89eb0e75167649d8077042a02a22cdc827105211c22ccc45f120224fa2c8c7ab0b21165e3f187e112ad16561aa833b0b270c14183846e877f0efc3c485918f5e) (ReplayFast.packedGroup 6 0x63c23749fd9276088403580a482cb05940b3847293f301dc18b49f7928609a41fb82b88aaf20642ab83e5128d27ce01881410acd2606290869a90470ab4157846e90432084411847092f320843f2c6f310710d864a187e506c225121cec7e5128624ec1f7803b05750e5e1cb839d10a909b6136894292ef25042d486a10d3125ce4a085b50a5a134a495c2e7128524766518cbc922f328c65b490f98fa324a484cc5318cd241e6298c6c900f243c403490597662f22481cbb3179d24062668b9c91d72e1c5ce46fd970e2e8a24dc49b16f10dd61ba8b548df72cf45aa4517967a2d3a287c4e3125631fa271c4d1121231a2268c51709a2138c2878c1a8a2f1bec62a44d18a2e13444bc8be08a2f141c4bb8bca8a0f137c4b98bb489bf133448b8b9e899b13344838b88899b126c4818b7a893712342838b64891b0dd426f8b5088cf11ec009851b09350dd626b848d167d0a4609f894102862472015c00f001a11e402582910055019623d806d0316019217bc2f70e8a1d3c17688ea849316cc40e847d0b1215c437e410b8492042a029c24900a509ce1ba8272880f119c203427f88ce09fa247c48f159e13344808ae489af123c26b851715a123064608904890b12144c049eb918226024f2cd331a85278669a8d4093af34cc6a049c39a3234a24decd191a4d26ee67385149373331466c49b7998633624d9ccc519ad26c66618cd6935f326c65849ad98e632224d4cc751911268663a8c8a9337144462f44a197aa12824cbcbd70941264e5d58bbe931f2ea45df498d97562f02286cb811725002e0058b7089df002c5b7448f89de123c55644ef95522afa251cd91094513766c88d96893b12745ac44cf893a2d5a005c49d00162d6a24fc4cf168112764c684dd0a1a13bc24f849d161526362678b44930b133c5a144a39b2a128a243cd87090d24166bb8904930335d4482494b9ae6252a4bdcd71129512166a684849183352c24248799a9223023b1cd4710f1145667a85148a2733cc289437399e21d8c1b98cfc8ec71d8c684492b98ca242637d8c508a233084288450b983e142a284cc1d0a11201e60c84e28df7143c4038909182e1bec6134909921230d2403c807188512865f384a089c32f9427044d997c61362487cbdf09a1143e4bc850f121e2f744958bec921f243c5fd4979978e25de5d889739736245e5c2890796ee240e5b08507969a137e2468b3a89af2b8c266448d9202123428384df16062b8426b448d891a2cba480cacd0a2f2aa455d44939486124a26aca410925128e28b84a309aa3682251c4a31b51145e28b890109aa367a480c4a31b4d12162428d61120e355a242c4851ad523064608d5f120e3552460c4851ad121e643c8d5d120e354a43cc4851acd145628a83731a0114563b18d0c8a27144c1b98cfe8a271d8c68545118a22144c37d8c2e8a27242461e4511900e312a285c50b0a221bec6164511921230ea285c80718911426284850b0df630aa285c909187114264038c4689c7138c28486fb185114264848c3689c7201c62244a18942138c4958bf489c7243c60144e18a2a13844958bf289c3243c60044d98a2613644958bf089b3243c5ff44d18a2213444958bee89a3243c5fe44cf899e142c24f8b0709c5133e2468b32899b133428484e109b22c12266c48d1661124e26889011206133c24984cd122d207e01e893a870b0e1440f8946858335644488d5a84b733b41ab8cea80af00044a182c100ae230412d486d8f5a1ea4436859088bf117c45e46d590f224fa078c47d027a044c07844e980021c4c37a86d489cb11ec27484e491bb17ac46e496b88f601ac032492192821acc490496788f60204032496592822454490486f8092130443748a783c203fc45388a2913b062411c8145041d1fc623e87f08fd311ec44e400980121fa2384c0090e1116ee47a88ff11fa16ec213457d88fa15f22d0c47d0b410f3e1e789488da314ac30a84a68417250410389850415030606080c48c8320a4320447f8da2250204cc47f0131192e325893e8c8f191c49f46498c9224fa322c645127d0c5e18b89449073000436a47119072251a244c0050e2111ae244846a815302a449d46978d2e2502349c6931281147e23f851e8f171e2c4a247878f0e251240bc00104b51e263c489448907120c40b43ab8756251a4b1c47d01e10c5618a894486330c644a2431b8636251218fc31f12890c7618e89448b4b12042d2496188f60192052c0a51275029e053893a815702ac49d42b98572250a2b3c47900550ade15b894287670ecc4a343af875e251a1d8c3b1128d0f5e1eb894887a30f444a443d387a62522128c47d0acd075e0eb893e83b3076449f4007800e09420edc1db127d257e1608942857f0afc4a142bb8576250a1ecc3d9129120ee41d8946907b20f44a3483f907e251a48fc489123d249e00489268d331a644a04835906a251a05fc0bf1279257610589408a93152449e469b88f613922a6c54d1279150e2a1893c8a97152c49e45458a8a24f234ac69b1281151e2a3893c89b71a544a044d38d22250201ec03d1285127e26d84d315ce2ba456f8add157224ec0698ac9159e2af4553849e89a7134c55c8abd154e127a4adc17312b308e41074953998e1ee4664495192821a4c4ed8696854b0a94155846e929f1be42d145f396ba))) (q (q (ReplayFast.packedGroup 6 0x250a393c43f0e4d281e58c838d140e226258cc445085a10bc0c2851a940f146c50344d7891e135c56d8ac894cf14dc53749bb832a1abc0ed49a592860adc4d282be930b111418b457b8a5215ea460c48108ed0b061608a66900f0b04460425b84b626ea3b1c2c10ec50dce12d837289ab13544c244d194f6201a249c4d514f6124c2688c6c8a1329ec284450789aa124c2838bce8a1729ec285499b94f6266a267c4d5099d127e26a849e86eb124c26a8374893b135424e44e389aa29ec24984e292031354249890089bf135424984de8a1f124c26a8a7b0a1e324a571c49309aa141c5e4449b89aa124c24d448d89aa124c24644d789aa124c26b448f89aa124c24744cd89aa124c2668ba28a1b002c28649eb858227aa242c2c1090921e6160887893872b8c4e149bd95c626f2289c25b0a25145612d8ce90a292c5e5718d14962b2b8c68b492392462502589c145028e11ba332c8151775198e332866308ed2c4623b8a150dde216a587c8910fd525a6055896901512c3607484728b8b172c4e685c4961731dc17b8c789613252420081410fd52c1e4a18031143d2c1625f888f0e652c0e4a182e5006e0afa14fc299053e11ba580c4f90f3d2bfe083857903651efe06e80db117d1a464a0862112821efc35889d90d212bf640c8a1510792bee23b86e910f513be41084ef08e12be636f847695ef250411c895c95eb124c26a848d0be62092579c2bb15e30b84171895495df1c543f987de95db01dc03c878492df24ec053896f015512b625684ab09152bae03881e303652b9e0828ae695d324ec01d835f10e12b9e01d83f702a92b964a084db0d32149431549dd8c8a277432147f98ff21be4390888b10a9082e10a820a95c301dc49d44ef928e23540b4c6db106d002e26a84ef15ca2d2c0b48ae100152b96267800a82d305a459c4ae39292343c1c28d1089ab2bfc0838b008927124c40f84d494f729ec4a1425b84b6250a570c49f093922de29184fb0d3522b645b88ad10a9010e021802d0acd149e29384b909152b6e56f80d315b92b661a8834495af148c293847095ab012c569c02f0acd2b4612582570a892b3e2a482470a85010601680410acd2b3637c8860958f250409f8209847e08221f4c3e9128d00ce0198566958b17ac2c185de958710cc21848d185622342560c3e707a12afe2f585810bcd2af62f58581098d2aee47a8aa2956f140432740818102019203ec07d14fd06de223896b00d606dc0d74ab587ba255253cc941046e29e2559c29d12852ac614782d50a892abe2f5847694ef1e6c53b87a5055211da2f6c5ed0bc12ab6280879a85630ac4145854495572eb432f8bae891f2ae42474aa998ae31aa302cb5d0c0a2d7a43ecd3710fa34e202ac0a900aa02920b4cb5d02d22d7a546ca8d127d2a8e2c8880f0bf21bc45514aa58b22203a551c4f708ed2a863cd8a9f89fa11c254ec7af09ee1e8254dcd1f1a5919863308476950f12a42c68a8695332e0c5c54a97927e160432583790bc92a5622084309527033449e4a91975a19845d747c3998e1f0c664488985520a2c3c4472b861a0b0c3c440e181c211ca198c10507610b3e32483310c85062e3c682cf0f09062639588890d6e1e920bfc189031611ba0bec17d02fe11ba547c07f01312a3627c87a1061a1922545c7a505521e6a544c21b042225522b4c56904a12a1e12585e4950b12fc49e48d191a21e2251dc93f0ca628ea071cadf15ba037c0718472950709442384a81997e334a53fc06712c129f64a482a7149929ee609826b182929e609f820484f309e440b424f849e08d42a24a778dda1e941e3873c94eb271c539c5910f4129c611c86ca938f271c27c8a5a94df0d4419d42538b86094c2e44a6d9a5e34f2535c36d067129a624a847294cf27ac43c848712f6137439184a294cb195423b49a7867e269c19d4a638b4e16ac2384a6197162e82507ca0f1291297e275869a94bb0aa427c845f127d1b1649e85010f4219e436285488f1f13b43c74a59927a200452c4a5b8b2211dc37687a494b324f428084bf0a850dde41b8377107d15362a689c50a8d295e4a4813914ab25241f3877494a70604528c445085129365268948949f13f434d4a4d827e10043f54a4b92820844118895c8f17251423b859109da1e2a524c93f0b1a140447e8642948f163c42a4a45928e15e4441883c942f285c49f4a438d422032136c89107a509ae136826b1289290644884010e651b7636e84e8947f250c1f7803b057125fe0eb897f03b128f62388a2f091528ee2c2864a94731a842d4869c946f038c05340e781ce03944aa4a358b6e04e42694a3391aa111c0bc842a8d2f134c4ec86969463223c2544a2f8b6a16cc2384a2d8b6e0f42515c13508dd28a64a389570e4221fc41d4a278d521ae43904a25851a151c12c8a148e6f08dc107439f8e661cdc1cf88d8944716c42d78470944300bc438412d81f204b44b14a1f8576267c15f4a1d8b5e1fc250dc81b103a11c250cc3e5141d285e27a86550c9a27543244a1190362842462c46f118a03c250ac86710d211da509c29d13e5284636d84e8941f0f444c383d887070e041c14871927608844384245846609144aa4a0d8d521a7c23f4a0b84ba205a504c02f0262159a503c445030e10aa502c945088a01bc18b4a038d6224fa500c19113ff) (ReplayFast.packedGroup 6 0x25043578b251396290a62fc4b70e9e1cd262ec0170022164a62dc6bb0b1a193a5a6cd371a7221d45a64c5591aa2ca2629c58d0bc931462f784c698972a7452d4c498d3e1a8c4ab4c4781061972622c4b70bde178238dc71b11b1310e0f284969883245430b8b1a987f01c40574c3d8bde12ac2e24c3b927e08e40ec809103a530e62c88c0f09f217e204bc94709220f9404b83b2986f13f42a14c35922a18ac5944bc780e22f1a619c94907de04e43ba4b55922a2d520f2c1e503be255230dc07f12d9129e30d84a69863163c0ed4bdb89e6139230cc6190c3611c25ecc5730ca617ac2d24b6b832a1abc31e4a7b97b6089c5ec449d94f612744c58b52893b12745b5498b96ba2d7c4c58b4a969b34dc5a68d3894df0bec5374c2f906a30b64fd88369857084c09c895a9853154c2ac8476984f22443f54c258a022b3a611c34506b20d2c4aa4c2192821abc2db84d28a5f24ec297846e983f250c1f2825f0571307628d8a5095ab04ec56a4c1b8a42149423849f18f3627c43ce40998fb20a8419d407590060ce2030c47310ee01d402ec061010e017404c47e7832a08e454285e08d5725043f386aa8f131e241abc357128529c65388940983312fc604473782e61cda60bc76d0bfd30564988cce982717ac2ba85c898231fdc401833c981f164423b86f10f4930364a08215040d302e1a6834298131aec2544c07928e235450a8afd16b215d457c4999975a07e45d749938d62134a4c6c993131a2eb45d78ba5173226645cb4c059132109a5b6c94711ae20da58ac21515e706041074a27831a2bda221c837088620ea512c943117e2bca4e1c93d144e28924dec9470e42255c47087108a2b14544e145098a2a26f226cc4d90a11133e2678b6a94f712745b649c3962a270a288cb151a490dce1b98ccb19c1142e2858a7b0a2231825dec50b18b92c5e2858c5a86e70dcc58b451399ca144a0a9c81f02a5089e113893a8aef05bc2bb46eb8dd62ef2547c021151d05f64a0821502fa257257ecafd128d13be27789469807085409f8736949f1d442758a4e96af1d745ab49f9928a11544fc4ae784422b9a36ec81b0db929161f28a449803290c4a049798eda25e25ffc61509d62602506ca0d128127ce15189f29433252414e8a188abb15744a3459d92760d442ce4467801a119a098c04902612ff63b48a4e91831d14466874f11812d361e18b4c943f183c27384f10d351a5e34b89408adb184c2b685af04a1284650f89428eb71d6c5084bfb888e2294215426f84d609ba37dc4d50df527764ee893e97f3163c2c681dd047224fa5fbc11512a92fd640b846e917b076447f88bc97e722642144bf184a62a8a5abc91516ad2fbe44c881697db0f941e84beb99c6144a5f4c4bf0bb915de2bb894697cf1d5c27e85f897cb12f41cf4be38eaa23e43d04577942a15dc38845718ae209425f0c8670de221621c4c5ef0bc50e1e1c3838908dd2f7e1b6834484b7096c4de413182622b4a5eec2f105ea25525e0cbc1126225124b6c93d018625b4063405d80ba017c0d74bd7999e2f5658b8cdf06e52f4e50d88d2979f2f2c269497f92fe24fa043c073010e06ba030c061010a06ba557c5ef155d2f2e30f861d08e12f261bd8476978f008400f801910ee2a3a5d8c0830a022ec25e0ccc7065a33225dfc8e3123d1a964a086a509b6278c34942f598ee0bd463c4bbd94361b6441c42f198f231dc1788942935731dc4d58c78976b24f43fd854281a7034c49d46498c922744323496992d224ea150c2a11285018e0d5806303612ece49f8b970cb2135e5d08bb683e324ec55c84d6808b01140534167806a059c0aa41eb83e207ac4aa4a8f8ac62a3a43bc1e110ed2ec604c81e3127d2eae17d84450861276e2c1888f0bbe276c2f14a2192760d44510893a9753251c2ba8836974717ac2c085e4973f24fc56782cf0d891b4e369893e973b1d943b484709737251c46b8afc970b051c00682a300622e125c9c94307ca09941518b8980620ae255ac3e3156924a65de8929172e2e825c3ca1510b91c2e385893c970b159c2374a9195562a4423b4b7b844e08542bdc57b1281198e5d68663175d26764a182bd133a0aea593c59b164d2de64a183e51125227e44f8b7787ca250a5a6c3c108e621cc5a64b71962a348a523ca4712c52dbe296852b08e12d96041879a92e31fcc3cd426b84d6250a18cc945063e25c418c4b638d62190a4e6c9cd128d227e44f894296c3217c4e9885896b7011c0604b59928e235440c89cc80f301e449d4b2b9656250244fca1f006e227a5abc61711b623224e6c711139a20fa5aac62111ee2322449c943052a224a5a8c04701892d3e01b896e969b000c23b4b498dee20e259fc8d711912a4e5498b3e92eb24fc0ed897503ad2d1e07c8b45844206aa5a1c94306be28fa5a0c26b0db60c5a59fc93b006e0d7c0554b3d86be2c7a59dc9410c2e1a844a84b37844e06aa59ac35f062d2cce44784ca96631fcc45e4b2f8b5215ea592cb2512812cb62d485c896571abc4b94b2990322c9e47a88c8952714a4549893a964b1abc4bb4289845a0e6c1444b2398c6320c627890896430d4417f89a6949f148c52746ad814a018405345ed8d5a17b258fc94304d20f9415c4095835602540d74b1d897e151a067c0cf01a2255258dc6b314712c6644183d3052a)) (q (ReplayFast.packedGroup 6 0x674699490192022054482486d90da15926bdc4b90bb935e63788c978dbe12224eec93f11fa140435d858d13b9320e6418c96976f18345db4d779596123a278cadf15ba13c40714993847e083a474cc1b1325183632c8b988787183426843c19a6e34e43da83c3078223a26bac00518511bbe43386ef10bd07ae26881eb120935ce2888d2e8c1b252c48245718c1a15c2639cc7718f231cc53d4b238dea2c124d5cc9713562c8a5e8ccfd102a2eda120c93f04660902270cbd109c121ae69b886b1a712d9e5b38b7c916f13ac45b4c819902325a278c4811851139627884e481cb03942a44d7189622852174c2e903c935b628b88249ad706140c3846e916f183c45b4d5b9ab634e26b4c82517192fa63598be892972094475472392961c8a487c909132e243a6b3cc5918d533e667c81d69acb320464b8ca69ac7285442d4cfd971a2e5c5d98ba119f9358665d8bd6979b2f3426c4d5f904a2e345d0406980d225826aec2230f010e1e4a38441020a0fdc1c383aa94db275c5b882c194da0b026adc3c1078611ca104c209128135663578abc9aaf17ac2ba85c68ae3162c2b84049809227ca070c00701b603826aac1310b25354e27b85f8805700c40154d518062159a6a7c22506ca1e024adc21512b535362388bff89fa2ffa6a5c6b31246277c26d4d4995462a740b88d129a07340c4a3435986b211aa6a3c45b086e10b26a1ca8714293506484890e9a6b183430784709a6705b42c884f70ee534b64a18355057134a649d8943123602b407685629a4f0bec65c4d258d6a249a691c58f03b9348607e89629a33161c1284d17800621da1d7c3af128d312e4008c4a9a2b200c3fb83389a27130c23b84b31299344637787450e69343e378880e8ae717ac2b985ca96031ebc5804d0d91de255a678c44708590d261b48349067931560f2897497ef1d4453a47e58db61f925cac4fd13e12e064bd893e96e71d5462a4805900a249a0efc1df03b903ce08780f295eb251c36f8cf095871b6c37a883892f31b6c4bc45418a822a8a0fccbad03f22eba553c58508ed095e07c8962848f091c12b85e094a30bec528403f88b62b0a016c02d007d01d63f9807490e721cc23b4a7b8e8a11da4bdc6f9100224a628088fd13e10af64bd872282030ae415e810117ed10ce219845b085919963328aa715e90b065b982c0921f24a448744938cca2a9c53d84928a0f2a9c3328506935f24a44d7476f92521dba1bacaa706e9240655386651201137e553866509bd2b8e553866515c5126e55386650935123e553848e904b199441244cd8cca2a9c266450d8cca1432005c66500162e045ca448796e6121a391cb730e45325e4948c9696ff19945bf4b7d8cca2df264cc9291931342e25d8732932b1be442f403f807e159a217c42f132a10a2684c8ff13e1341e16580c09a0b160c434885c94cb194c5324d03820a11041d5450f92860d5451f44e38cca24a455384e3121e2dd42874d01902a2e5a192c311064a20da67fccb1180133f65dc8b8311d533ee46a807712892c6e6588b1a9207240c26c4cf98b1e1772647c519142132261468c8881e703cc4b14c8d8972179a15bc94307ee0ada5bac9ab18c52dce6c088ff1b0524a66468929191a1d646474929928a0bfc64741fd974e24a20fcc1fd03f211ca332cb7302f62dd2311c94907de283a0c1c93f17322e94332417b83062504311817b127d26d61aa833a92fb0bec39343b3936a109a1d7c3b312fa0eba572c6b315c900e601c889299ef2dc46974cf58e261c542384cf3903e0ae25c4c35f171133c64a38867107d33be4a38269092128ae09d8a2a99db24142684b79928611cc01b8b7899d7251c134843f076533a6134895e99cf251c43389cc83df2eb40f78bae99cb2e0c40a8b8b09ad338e11c81390432083a670c37f08820cc266fc22115d50f563788b6107aa203a66ec36d06791236553893d15962b6c24649f58f3e27d43ce4cd987e20f4a66bc94906fe2862666c471173a20e2665c3090671331607e80f0998721dc0ee41f1954e07c2636cb8d174231b265ecb1718dd32e621f837f0e4e26542174cb7819e0302198c94707ce0cc265ac6b5111a249a4dac9b5085532c6309861508e132be03b893a994b32944a44a5792920dfc52b4ca992920f941bf83d8994b04e4651c3ef07a527b603c80770f0d217642d89ed10b90b0e1618896994304f40a0859286970d9c1a5833c993704ec09a8592992b15d44694a49927e1aec52444999282084c4a081810931324e4a0861712a1233663b88cd18f1324626c8bb71799265e63b88c118f101ce18b8073063d136653d84d889a329ec26844e194f613822efca7b132d128653d84a089c729ec271450f94f6143a1a0c3410bbd2dde5bb8948991701242b34c898ff60e7a21dc43b08d531fe1098736953320044a749ff977624a432c8a98870b0e144a4405b885e10b402d89fe871312dc1c44c7d8b32215a630c3f107ca234a4fdc94907de04e41e8477d8efa27ec6304be58e2a2f92304cb5d0c122d7a63dc6ed0f561ff263ac4bf0d66233a639cc770e9e31e2636c815176d31a61f883e510692f261298bc90b91319e3d7828b0f45296652c86bb12791e0621e846a8efb1e043be883498cb1c5425e873298c31e043be883687e30fc44a14b2590aa27ec42b4a438c16) (ReplayFast.packedGroup 6 0xdfc1c68385054e09ac1aa804d1132164c0c3806b12c20d1404188030cf623f437c89f08cf70a9c1aa8345030e01ac4b080830ea21dcc3d487ab0f5a24144c9880308f6251c294893f0e5a1aa435c877d0ade15d423b8779106e1f7c5a4867b14511cb64a38acf142a273451985990e5928a62568470906f251c2b78cf48ef3251c3f187791bf91df64a38a291102251c51488e3106d1cb637c89f08823250c29487f70efa1404153841108020d543f58ca10e1a2f7c2cc8df10e5a27c23bec943127e05e4208804d0efa11046628dc48efb24fc153841102f237e43fb87510a5209ac20089471bee1f643e587eb07b232842d683f10e1a26542cc89050f0a1e343be856f0aea303c256875b0df22a826fbc6b31bed37fe27e879a9bef10041358411054e24fc45b85290d2e0c9629486f9128e1d6c3a8890502f21fdc3f583d9194216b41f8870d132a0c942cc845f0f3613f42388cf515de12b450a8df69bfb1c844e64dfb8bfe11c2221c69f088628a26b8c86310ca35c2651c13319452ec63cd880f0f622ec26fcc313061e10a26fbc9470ef216442ba88349beb1a846588692940705ec0bc8a030d2d135e5c584d71799353e1f58d4e9be71bec2f98b669be31ac448c40d98b362d2204dc947020606b404d83b081ab035406c82dc8c3724f4065861a9bdf220c1ec4ded83c237ba2b4c57f0ad11a462d687ea8b2f100458484230fd51046208893a884704f42374411854e09ac3aa894306aa01346f6891519ae251c46a8411070a10842118899139a2f7c4b58869068a218c432893d0106200c29487730b461ea42c8884516e62b3c38486670d52165c6f8872088230a9c4a1840107b237b41aa87eb19422f7c49e8a4d122a14a434883f119ae251c46a826b103223d441b8b5708220d126f8c881123d104649f817912860fac1ef836b06ce079424b8437082222fc0ae82409bdf040c0d64ded928601341aa82a7080237b421089a69bdb1fac09e8594809b01345094b15827e08fc58a4deb86fe0f626f4c69313921a6242dc85f13aa216a6c9c93f11fa364a6f3c03b06aa029a642ca150e21123649d8ab90919189664289ae864333b432c8b7e847b1894190823c9bcb1f5c3ea84d29bc70d5419d4de182da1f0a6efc441030210a2228c45112912a1628087a08bfb16442fe86b687030ab41c083d093f72a145da4451853a27ea1acc45106b137762c38b6e93d31e844f4879e9bb7166c5aa4dd980921652536cd6f085e11045364bab82f22eaa6ebc6f910022c12306c9030c1a13626eac4bf051930de35985b3145e306c61b437b94560f421a0c83506f60d02604c217045e30226e9cccf0a25374614e8622991324f435987fb191135ee3598d7a9b9f2c946e6c5830b2106d60de81b49b972ef46374dc986161c2a6e3c179071a22642c98d749b8b164c21749678322259a115c22b08751e3e3d7878e9b8711ec44c42c3858619126e0c24908e136fe35785b5097212a2541ca2f1505338e21e8ce29b7b23d42cc86e69b7730ac5644c9991aa32626dbca2f1b6e11c26dcc583164936de25e8db58d5e12a26d9c52d0a562dbc50d8db18db62d22287c943053a143a6d7c60b14ca18ba2b5c56b04a1265622388d50851128e47a8994890f121c2514dad8b1a2f426d5cc5f08ed36a62c188569b4f250430586af0d2936963788b249b47245438a87131b093686123847697672ecc5e645f795be30a456e45f58bea17dc4ab4b0193d22c024c9c29317bd04be10c812f1325367e24785169b3b321444a4bf58b262fd26cdccb3122d366617d834d06751b9e17d86e69aab21a443d4d4b9aaa0cea683c03b06aa029267ec44500ee06ba671c437019d039e56f80e715b932b62c9834499570b146834b8584922e1264cc81916a92f4647e86f916491bf65c18b8b0dfa2f425c2c75b16dd2dfe5c184df19da340457142ef8f5e1e8a174c1e505de0ba25bec94103023032375c13702b61baa2efc011001e2e12285c5df0a151286250850a9337177c4cd44dd8942266a243c48709b926be64c89ae96d332646564895993232aa267c4cf16fd127624e8b7e8e5f2da45be4189912a1cbc0c44c358ece30d2474c8e9128133866a589409587206c56147e58ea61f925c4cb89128531060c68ce28efb1df44a34c038a523102513ca27128115de0ce85768fcf08dc3f34a8f803e2a3a45bc17318051d7e3af88b68ae320742b84bb799c2251a521ca431281054e08381529203187440e858b1439014626080508213041c08444d1976e33f21dec90109a10eee1dd83bd0ac5365e49e80cf01851b4e49f861f09fe1abc3694b5b927a03345ad4d958966151a6c9c58b16c535d6035896681c72b7c56e8d7501c5364617d8351134d2d8e49f850116c5363e434857f10b9363622084289b1716644f84d898d622b3a034c07b00d1361e42e885f11fe18fa63fc12f18fd2b8e57184d09ab70a4c1aa8cdc8a67356c69b45318a661ae429886b70bf13496357869d8c161a72636c8fb1a4929ee53d8d78976f2edc63642e985d221da6bcc591142a35e423b4d858c562dca283c477000a21da264c2fb0991136628384d8914f285442f4061914e11140304d8389f21e9a6c0c3510a6e269a6bfc37b10ad29b669589471a361f1c53642c193ae0b026bec8250df934ce3f98c64920b)))) (q (q (ReplayFast.packedGroup 6 0x5cc57b47778e262dba3aecab9127624f45658adb16fd1bf63f18bbe89b307c426a8b5316ce145c41286fd1706137c26c8d0112051cb60bd81810d2d1c1e589895a859f0b3c53946658a521992027c2a7009d1a766f6805c86b30f8c11283588d2304145a2467b81fa06b2027c94319ae013a337c179127d11d61b5845d08e919a633c8a648ccb1ac434e460384a604422f4c9470dbe339a1edc93b0442341a192c75d193109de3b789b082af18845b9404f809e24ea073c3df05c6246a027c04f127a250c024815701cd085e4318c4882af004c00b866880cf0d5403340e786aa019e2c98bde809f250c4a3840106aa01340338385071a22642c9880f08f62f7c3a885290fee013c2d68a2316321b6c13b867a809f019c4a1838b071a203c3a8804d0b2622644b580830ee61ea413d836b06ce24143fb852906aa2f7c0358d6b070a013c581850f1a9e251c4bd893f00fa055c1f883df07b6079456786a90d72039c2bc8aff092e087421b841082af0d545ef891b0a3212042c886b3159d039e1f88c6104a61a8c3904067928601344a38067009e039c23d812902b613f46c281570fee085c00b859684f323ec40242178b2611bc38682791b15055e073894308f60134337859681cf100434889471bde019c0ab87510a5224140738c071b4620646d884ad1b09039e03381570a52180c3a887f708021a444a38def009e143c59c849f093a313c4a18d4f06aa24c465989331a36294464e8d4507b21fac53e83df19422f0c5ef89950e1a10a45648437091e37cc5c88217127e2e640c1845d09c2039c58b8325093e1274005848f1be62e444c684dd13521dbc4d888150d422ae45c18ce50cca2f344758c5719da23cc4838895190232fc6538cd319761424667851314d90c966f485e914360c94577877708bd17a620089471bde1d4448285290d22044412988370bd1085e3fb85290ea2251c358850104ee37c43bc87731436085c3bb87de82af10044a187eb1942055a337c0170b2919a61c685968c132b5423746038302280a2f4cdb11446094c25687c48b93319c3d788968a931a842bc85c88a0f251c2ba886911a50f6e0bc8947070a267c0888a150826279c47388d31542141c24b43a191fa16446c18d78872313b431742c989da36ba13bc93d0d621cb2122caaf0bd1038640d8db080cf019c1c680e10b26250c026893a81c324ec153804f01c20fc44a1891b059209ea070c2a701c232544a140e18c121f643ea8067070a0dfc4a38db1127a24144bd893f133e250c070804d1b86288a070c0670c121f641bf89471286013444c847b08020a9c651893d070a1f3c4e584ad12d619ec04186db159e11c4334856f04a5019e49d82a708021fac0338ca117be0d544a140678c120a9c20087eb00ce251c49e8ca1161224543e7804f01c203966b58d8c81c30a9c13c8929127e11042174067880218243ec87d5054e1a444f187eb0266245465087cf0722013c1ec893d12860d544e5834506ce0dac1d0806708020f641ef842f023224f43f5804f044e19a43868179086e07942cc8955048a03842cb896b00d6020c07280ac80cf019c1ef842f023209da033c59708f606442dd8a1b084e12b422d8aa309021c1c40f89a50a321efc03380aa87430a9c30484010fd632843ec87cb0faa1a444f18133122a1f3c1c8842f009e0f641d0893d120a250c1aa834506d60d9c1ef8119088e272c489890d12f60444256854908020f642178119009e24f434f8669159e1c340bc843703ca020c2cc824512d607742cb858f04f20f6a2a4c2530ade1c340bc843703ca16644aa821d15fe01ac57685970db609e42a44277885e1c340bc843703ca16644aa8245043a038613c881704ee27c4041850101c207722a4cb9508e10e4649e81331396244c4868915127e1ac42808549159e1c342cc87a1173e1b143d6866f0aea1724301839093c70fc41ec46098c1224ea4cfc947142a04444698a330aea166442ac5911a1e11da304c609071a250c407c2a7009a1652304c60912751c1649f8bcb16c518261538609060a0c1c2cb460982ae250a211c501127d055e1aa82a7067504464a38a15107a2bd438240e18222055c070441195e222fc4af41c58a8e0a346b8405d90ee017423941b1837a07140d841c98a9627242a241c1839207040d6423383c208ca206c6050c12303a1edc80f10b2215420686b6861f020c60b423383c62de20efc23303bd0b762ba8c68856b25540f2821d035d0ace050809484ff30b463441e983d22bc213dc355068907ee2ad8d4c83ef0504211404f854e013a06ac1fb03ee11ca027c04f06fe10044a1899f07b1013e15389e3016a0c3c2008411127a013c6fb80d504de09c413f8943060e328413d82dd056a0acc645889907b537de208836d127937166a28878992b0d545ef49e3992a24ea323c6450c8e278c49f4cc588b622fa4b5c18712d53256208893d054e2f7c1aa894294d70a9c5354411882224ea550c9470aea21a441d49938a02164437888fd0f4d23a60bd81810d2920d65e588e88ef3140456788fd128e2a743628a150aea20d42238995085e05ec5cf472d8a022b3c47e8947153a1cb202ec07100b910464a18411054e01343bc877d871a16523bcc2a70ef20c1c18285968ef310441aa89a6882310444a1472d942a325436244118822) (q (ReplayFast.packedGroup 6 0x250c0ff8355127502863e580a082932bf423b40c3928e01e403b8cfb13da2c2435e40a1814225b440c8947097a08a2050c88f097a030c0508941013e250c38a896d12920d8437c87f311ea1d9c23c848b04521ccc520881f128e0c9449f804f12761fa2061c0a11282027c4a1871512da252414e812b02520d8437c87f311ea1d9c23c81371b6e12f46328a3d196a24fc114873f03fe0b9c40f894707e60fc415f826b018611342df8442818724ec23f857b032a1a9c49e836d0a62030c5ad88ed128a1bf45ac40a1813e250c38a896d12920a741b086f90fe612f4632848b0e7e07fc173881f07ca0fc415f89470fe61c5404f836112860a7437c80a102fe250c37c81490916223c255881f0e7e24ec17389a514220aec135894707e208540be84c482ff09ac0c0817f127525b6094813714c5249614e894891db24fc131825d1ad623b4645846f021e158a192c94106c21a941928925195e25123f4c94500ee30b4661859304ba11bc5b287e88453250c04f871512920a741b086f90fe60f9444781ff92861ccc39f848b05ce34020bfcc0d042a16c424584ab0aaa05f603c807719f62c246d640b794fe251a050c9430e2a0e1440c8557128e05241f283d9097a223c63282cd091624ec01e8a10813f14b43b387f3129224ec4a1812b026e2b5c49e81ff04521be447a8cd1111e027c1f283f115aa1de44a3893f1032355c2c68acd071221ea04fc94304061c543f986f90ece252414e852d19a2223c39f8c6505ce24ec1aa812b026e2b5c49e8bdf045211e448d80b5014214c404f40a1927e28c40ca817c813f04ac09b8ad7127a14b44a082391276080c4a1871508f2223c632873f05ce25b461b894112360f6405b817f12ba028404f82ba986f0b6c61b4cd1825604dc56b893d0a5a2b1a61bc2d7017d2f8e6cd8cd096bf24f448184f70616152a5aec2a710492c0627c87af11f21d545808be295e7288c2e1421384262bca501c8ff11fa1ffc49f482585f6280a303c4bf111e181a384c88b0e11202614e8ca28e132024384464592860a74412430d861a0aa432247898f1209ac15c4b09928a05b40ce85910eaa1e1a54cc0831531262623884b9147918364a1829519e514c60418b08863f0d3418f44cf899e2d7424e849f167226245af414b8b5a052a208c29508210df61be853089b3183426c4a8582562a12033c29300cd13363a88db28937126c26645978b2e252206cc15b01b11c6e61b893c8e331c6438d433f85f6109a0c3c7f3067d01be0c3806e83571a840d540e7852a039a0efc1df127d370e6f3893a9aeb37c449e4ca399462522115c3630455341e683893a998f37444a44c6d911a31b256ac3ef1291101644884048ec31d8421346498c9224fa4efc9df1281259e18189668afb16cc2be453f832a14fa0e4c1c9127905de0bb8d7485570aac56a4bff8eae2ffa534ca69198d260e14e8d9882bb163c0ae85e283b725243f5898307b1074e0bd8447115210a202fc73503a6076c02f88c09b632abc2b24ce999d225122ccc17b0b3222bc2134daf9bea2502556c8fd1559237e46f88e312ad36b608889449b1721143cd489b913625126c1cb130fd535b647a87a49a9b0a8460b4b7785422ddc5074d0f8542188c4a14ae59282288c6fa489b888a05e44a28077062e0c6c04a80e900b91156572894084c3251c22a894704c2226a684c82314dd0cfe401833e999309ac18b4a6999922f045344afd8aea2bf23a2c6ed0e6a1d144af4353927a12e429283529a03207c15d49f9928a09a44fc40b3816602ba674c25d062d33964a2835100da0c5a662c3ef1339330e4a2844505f60c5a120c93f02f209020f6c56303da033a4efc4db13be134a64cc8fd09f227c259ac03b12852b864a2826915c22cd264ac5a91825322e661893e98cf11746624c2d929204f41c683ce97df25241f2837f141d2ea65f7846e92cf01b44b348838fe623d437c876715150f1e4a183e519d10ea61d483c70e691af65d486bd107d16862b785a087d3220c1f44c1792920fc41e84bd5888e235c2174bbf8be62d9a5d3c5ad07a12e565a58b390be635b25c5c181088a02523dbc7b70f7a255a5bfc89119512db649f8b45003e01725a2c93f10ee11cc0d6808d12e92cfe4478b248afb18a42be4b3d8df223d42c887a4963f1fcc3fe4b098fe61b82063cb65018d1b063f986c095ff33445ea41ab844e2b840d542f38c2e2cfa175c7f70bfd0ba60f081e305d20bac17984728073250c1f78019003600e257bc8c10dc52bbe296852b09d129fe2bc8b6c89d3166c238829709d1182628c839c854b0a94304407b80f629fa4b4c06d12d12b8e521893e80e701cc4614acf91ae2a9e3b38b288d6b1a9c35a86b6950b1624541489b928e041444d46fd8e42220437e4a7d9716060c5d389fe94e7163c2c681d294db223c6d648eb942a1be442f44d190061fdc19f44cd83e213545a98b67171a133426884d890f334f443c88ea8703252409983e70701280e1a88bde8d37185434d49e7929204cc1fd83e187c20f4a4f1c3fb07a5183626f860c933f2e645714903900213dc3d3469180d61a42479caa70c9d23ae24282bd090d0d6e1ad893a80df003428d806f12c120de3fb8a848a7f020c29f80be904b250c1a68b1e902f2cf44a1480f8df2342227ac8f709ea193a3bcc941042a) (ReplayFast.packedGroup 6 0x1d5440c86f906aa0a74492833d0676200c20e8c5d13e235b45458591111e31145a3810712d92d1e62281f7118a0f3c5928a1302c218fa266cda3099915f62b7857c933f01dc2228320894b251c4a1894504d20bec03940c7894a200c0634321830a2d1a159c321133d02762b1809d05652496210833a80af097c02b45058a0a004c0068943124a165270bc29d0b2936de0ce816d1871141628289450eaa23d44b88083060e25aa282c5050fe61be42828767001a004c28d88f50f36020c4b54505801a004c28d8505010625aa282cdb7127a259c2824db7801a004c533879912911a4600a800d1ad61a4260ac91d182908a644786af04512cde4478db6875703ac1d5462d820e01e43168b369273065411b86968317251446a86db031505ce0108019042a21dc03881731271186630c8a4e9b1324f411c861a9b0700f46964d77941e0f645168891150d258e49e8c1b1b1111b6236872090231d4c408410d84d6143a07ac0f5021a0e344b140d982d61b2406c424582e205b4357858d0489320e2948da08b8700f401d85c29903251c473816897c714043fb879a8d331a644e58694942f327c48e8be293f30604216496992d224ea126c24d0e65276649f860b0d62285a417c8030e061be4364882e935726ac64049d19b062522484cc8119062dd4484495d86aa2f7a2e3ce17128911ae4a2835f13f10e1e4a3801504be0e1a229cd771be50d3e4ec85c68447114c111834f08d5095e1c682568f330a841538dd68f2f1e643cb4389988a27441c4488d92ce2262445c2270d42257235cc8ff11ea1d8232fc36d05f60d12069cadf01a62b720f3c65f03ce24fa2a0c55b0a8109e644586b9122609e243ccb7110f12016359891311f620121f0c3f907c1201644688049c3303fc2df4e1786be33a2023c0cd008e032270ac077019a00d4057420b8416250253fc94511aa29fa709c3550526337261fc0cb187d29fe53f87849c23250c01d83ef06aa0a744974e0f82721aaa706ca2b07a5382e5a585f316a5382653e84e09c0f09ac6964e05840208bc2e349038f5e240a701c7510ed62514222842a9c03020c3664dff8b1e23fc5924cd999b225226a1ccf5111e1be43f98d430989333637b8ccc9bfb1be44478c6492e31be44b84c6f90320bca502c945060628124d4c351067526864d089a916ea31ba58ecb1d127937e62c387049b4b23f46d28d189bef1fec37a8cf50e6530664478c188a2f07c428b4df591fe1c326cccd9912852d4e5a98b669be3250c14f8355067537ae36e8b6e939f273c4a34b2f965e2502151c94305462e220bec78d06ae05f26f4c52b0a5a1ddc2624de788ee1d3c1e34dd180da25826d9c0a7125e016267cc97f19f136b647f8c0f0bd6159211dc23104762552617cc2f128d05a64a3881b02d136a60b9821512b936864a086b31019366e4a287510f191ba63f986f30f351b6637486d9199936565d28bba97b316045ec4919927a1aec48c42458b5209126b8c25d147d2c161508295160932964a482951949216e1c2889110bd154650a885a88db11b42a88d70838b071449e4d93927a28546b88d949aa716446a984769aaf24f40b884b504b21cd24fdc93d0fee1acc6eb89fb097e1c5438984fd0e36181c238473d8ea21cf44a24d43897a07fa529c25701f206c239ec7670ed6294a126c24d0e7919e628087f70cf134be3fb8aac9a3311dc53284f90c9d34062c18d7a956f1da46ff457f8d622ada096c113025915ae2bf856a99d3251403b844519d11e5e3cb8b60939f20fc4e7883a90b3285442c454d8a9a24f2047c08f02a9322625f8c8887af22441eb49f792860d7c01d89f699e723fc47c842c99a306ec0b881c711fa215265ac7550eb236325f6cbed1291179635985f10bc932be44881da85db0bb44a14c8b98ea368263fc93d0d6614a44fd41f5825204ac0f9ccf50fe61cca06ac0d503ea03540f9823e83eb08fc0fa847284b30a342a3825908ed2f3e5318d189717086c1074921928216a449048799a5e278443c49d993b21702360c7130d812c8607e80171ad611040314b1f927a20046ba464b8d5e2f3a019c13b054600ca147c64b051e190a57ec93d0a521fec1464ad591fe23d41d94a7f84d6143a4b6ca0f0c460fa430148ed92920f946f5427f87d209fa257c4af0bc5207e37887b30f491fa625985ef0ac911d611d83fd08e91bf63aa8b2112891bb643a8da88d7b05ec0c68a488d5b13e43d787a68b7f05e40d642eb8a0223f4175420b8302082a2bdc33d100624a202cc6ad00b228421ddc3bb019d14c610d846a898b11c43798ccc895725241c6829d141d11362c886ed0ea22c7a221c8fd0b1a223c6a18acc87f701dc5c543f3855e00b2098c2af02610d8614e89b4842731fc109423f87f60ffc4aa421384260a744a14213842624fc29485250a421a146c9893b100211c437b8a6f12522512109c139127a08fc1094325871a164a114c58d048905fe17d8bd482fb1e1c03c80a48187020c28081d6814323d43cd409f8fe6027c38a876701421f7c48a89411286252414e86f9026e04a425e888f0e661cfc173817d128e20640bf83f114c6122c49d881f04aa0d5415f826b018608542aa417f928612f438a87f30df2223c04f8949053a16ac0ff8355127505f625e87150fe61be4447809f1286252414e83e50b56))) (q (q (ReplayFast.packedGroup 6 0x7c60f88b670e5e262c28b4afb90060cf20d3c5010ed102960d281a701492bd614e894895e30a744a44aef8fe60cb2574c8ff10bd17f64348a150b2213b42fe4ae182ae324a55bc45b08ba2bc2508c037142105260a48946955735f4648895d102a190a542c31b00aa2c3253bc8030fee0e7a177c4f705dd17f64a288e70f0d17d63d685f50bf929ce2da8d7a93ff04a467a8d0a93932a2c6074777916a060a3b4c80113e11c3e28b894a8cb71da44b845a583ce1692321cb9712950dee1bd89488c0324fc357864286f70fbc1bd446985420a543f9824c88cb1ea435b865b0c021692231c94102ae1884269446192221194231846108d21c3c6374597927a14a42cb448f891e2d9c397898b1b3d14363bb8e0a832f14340cb49af873e260c40189f11289084e37d88b5131a060c109431f863e2512145c28b1289225664388949343321c5b4499b990e26ba4c7cbbd134126265de8c7093032c5c4d0496d962e31c24aecbb91799133e2678b8e9247133c5c8400b899e002a24ec49d171d22d624e8b908df7127400541f183e21bea247c48f0df522961f8889107b1016602c80a6882310444a142298b5208a236cc6d908e109fe13f8946892b12544a4444399ea110a436c16b1bed20ce0b78d56898b33d4262464b8c962502418ccff1281136660d89888937126c26c482982d62a1226fc4df128103d609e80f49013320c4a043e187c225223cfc29312b9095e09a82568dd31d9437447579b522502226c1c708991bf63b386fc8d1f20244a446718eae2f6a06cc13701b10e1e008838689f713ec30f89808ad720742b5412d82ea04b232cc7f7156d181e0078b2081cf039c4a140e18ea603822d9c28d1915165e644893c89bb313c07144d5853a37620cbc98d032d0dd610c8e0e8427138425041979c121282097ca6d128d038e071849d03e21352071c00b01c61e7c097879f1706165c26e899b178a065c2cb84dd178a266c3cf8949116e19620cbcb970c0e084c4a4412f8ce2266c3bd868f1721038e5c7898d09ba266c5e18a7d03e213546f98bbf1c162ce410c8d07157207c426a85b30ef6038c45b894881c72e5c5d28bbb175a2aac4cc819701c60dd40978ac88eef123c26a468f927e1ddc4a4421390522c54564848f04261a3c52c48299c1616a426a848f18322b2a109c6a11be62ce42d482131a4919662d48777172207f45c68659185607c45ca4659983224f22cbc79f0cb2165c4a48777916e382c3bb84d5167236ec247479f9786137432c867103e213547058cd714da251a3bdc93f173220546ca4777893e382a344c50111fa316a33ec265123519c65cc893f001620544c7465980162e444c6460797222e944ff45b3927a2b2c56d83748b430dbc19e4597972e24fc005898f131a19645c18b8e8afb251417d846a8aa31be46b64505920a2152176c45d03c9035663b8c7905e20bb406a44cd8b66133226fc5b31245133635986068567137c15940ad815a250a24ac3ef1c19110e1508d9882af055c49d439794e62cca037c01300dd0bce2e282350ac90a260bc8dec840720c42e14157911e25240ab820307ca250a101c94312920a0414e83970df20bcc144815706fe283c1ec8a2d0406251421f82fb15c10a0640187d1073d080e37c88f51ada1e6c54587ab01060a0418a8195139219dc33e8c370e66080c238859b164e1dec5a4439792921be4179828902ae0dfc47a82a1045a1ddc537894512860d541cf833b100610742128d6d0f362a2c3d58083050211c45078a2d062a0654539839685131dc43b386fd0eaa0a24364894504060d440c38732873f0d5414e833c86ef160c196c24d14ed0bce414888f0b12132a0abc94702ae22d42d08949065a1be447a815711660e7c3cd8281151635b417989150ce219f43448911121622944a388190a0a29bc4a28af512860d5419d892518ba223c22187e50db60ddc41f8afb10c6125412a871904ce188c2e24495896e1cd42cb886c8887306c238893d045a080c7098732873f055c48a894910060cb419e835512850cb614e894285e7055c48a894905e6200c1cf829d12850bce4a483f102ae2454459867d0d121be428288f51ada2a2c19686f911ea055c4598a8b129219f43448947001e005c179838d07e2206437c8443027a0f5c3ba8d4d049a1542179c93f1402252447a815707e22454338867d0d12141424a89430956223c1794495928a0bec28e8942865b342441189450f560cb45078314873f0cf41aa8942865b10846f84315911e3114261847685e7130c4b64157928e055c0bd8b730629055e4a3831512920bcc1f889470a0a23d40ab8b73127e18a433686770d02133419686db1286306c6c28355053a25b449e822d04060cf449283d9033a33744018a0f11220e7a196c94716e618a426686810cee19b40ab893f11ea25242828b59128621a44b64315928a0bec1a8894900ee250c28e8767198615f46f542f3928e252428288f505e6055c5b9893f02f618a433686770d0213344a388190a0e25b44a142f3928e206447a894500ee1e7c294852b0a5a1d9c4418b31127a0bcc1a8844512862a4c2be8b6f0eee2bbc36c86dd16820c5420e8425092a0cb45a2847316aa120404a883308ee089c57485a904a51e7e4a2894914de0a744a1428b8eaa11dc2c88b0905161e7a4b6c94711aa) (ReplayFast.packedGroup 6 0x24ec4a3837f0ea205e42208d1d085a363447f845d196624c465d8cd3199e142405587af1661025e4a3875112860f944a0809b122a0f64216889111fe025a04dc93f128e250c1f289df09b624ec6f6822706aa36ca04bc4c3188a164459840598a26051c0a085ad00b2025c0bd888f12821abc6228de50fa20b0204bc147004a251c4a0893b00b214a44a1893d148611041f2837f01360d5420d4059828e250409d85ad02821abc01480250a26016449d8a43128e11044a183e506fe1a94396809b06aa36ca02ccb39093e382c4a086af128e11044a183e506fe2d2c48a89cb07b235146bb8891174612a404b81991672127c45a84d7001626345e184e10a16313c4c08943128e09a464e876f04ca1f0c6b78a43170625043578d1d0be605e44748b97044e2ae428b84431296315c4c4805912760d544a1405980b2006c4cc83c119da34ac4838895135626cc6538cc1082e12fc069893c833310b46c688ff061216445984097928e250c1f2837f1282245422082b9012e12441d785d50332066c6948c19127917561998d8c81a72b2c06945138052251c4a183e506fe05221e1c93f173220541e144e995c225021dcc4410d390b066ac88fd14e902ae695851316e20b0469b83b9169a1ed403887e906b20ccc05583bb1279135e0c18a7d14862e0a26ac81509ad110e2f98d690be62f0c2218a4317662e64255cba1094b2054648444397062aaa0d3c5f317862ce40d38ae30eb9106e49d896f1726158a20bc91d142e3354289850910f10e6e3f48854872725042948ce086ef01dc4c24343832a1abc0ec431f8042007c00c82270d42017449d430f98ae25b214bc43f085d0a2e0e781d1017d069e49d893d15b62ae45658bc30be62ce43ae83bd14862e620c5c5a91ab1034e06984e28293250c4a38945087e0d34252413d801e280407840d990022ab205bc943016e251c66b8376816f0ddc0a480b7127a03640a48983128503664a286f5104e250c46a86db11ea04f426a893a816f069c21080b702920ddc41386f501b225143aa8b67054223d4187834306b6062c50a829710bd03660d3837f08420e4c05b814901b20a841cd894311aa0d341a18803063d03661c980d8834f0e4c06c8393016e069c49f8377104e1bd41508a0f12860fc41f28aa10736235460385e905162eac47f84f70ed10a2e47a828a8737250c1508149128a0bec1a6830f06850e4e0a483930db6250c4a2829d05f60d341a1880316450ca662c8906863f209c09b816b0e0613dc50a89cc861f250c18f8149061e24ea18fc945026e05ac417837719ae1b6c05b8a1516b102de44780b6861f0bec1ca8942852f2d9c4a182a112760e542108ca1161d02de0a486f5016e08d412a8735073624ea05bc3770292069c49f8297061e251419489430dea000449d839b0e6a13045098a0106ee0a5c4a18cd707260c3c4a28149034e24fc19488d50542209c37a8735063e12d41f883eb07be09fc49e80b70baa2d241a48371082e310a1cdc8030ba90ca646a894319ae0e4c1cd88270e2e1d2c3a38267063e0fc41f7883f10ca05e453c83291892244447889270cce2322194c5a90b890c7e4a182a1141e10841ca893a861f052417d851d12850a5e0a486f5049a200c4a1829d16ce251417d8c0a834f250c47b814906ee209c37a81a712860a740a484c8834f251436d88d5027a069c49d413d853a12ac1c68bef04fe041c09e8185111e291a0d3c1a709aa24f20a4c13702b605ac2748149127e0a5c37a882706ee23dc1878ddb1056223c38986f510c21614577430f958e34bc49e41498eb625144a1834d02d604dc14b86dd06ee00040a48a0503ed052622187f311061d6c37a89430e2605ac09b82970dd61b741bb88270f7623d43748637115205ec0b58137052e2cc43f98883128a0bec14e8891161e1fbc66c841508360c7c18781490652345a187c42b12fe23d418747bb849a2854251444382d604dc0ad84e9104e1eec1bb891508851eee553882b111e128a221c941027e1eea1cac29d06aa0cea1bbc13702d6204c221883910261bd4413844312760e541c98943111e1b5c49f823906ee23d45998361135e163c62348398d9204dc0ad816b09d21bd4413888f0dae20e4150894311ea2ccc2c7893b127e08e44da8c47135d110e221893a8f830f9c6814377911e23d459987f306ed1b5e47b86d68887110c40187f30bab0e7c4a144439282055c44786f5088612dc2ea88270bae2cca2eac7c1116622ec45685d509a51f0641386f50f81110e44788270dea056c0b587330e6a250c67a839b08862d242d489451ada1b8459987af0752020c2c7858d11b2065432e47c1911e35b43708b330946160c3e04b1d9282185c600481382b6223c49e84bf10da1bd4000894316d225143aa893b06c21094183881311ea240c3d5898b12822c4c58e4b6982b6223c49e84bf10da250c17d836112752d9e3aa8ac2942f305450b4b55927a1fdc29486b118492c764a08215040d16ce49e84bf0b662c725a4c29d1bc52336466894296431894590899a94230d545084b478be62d066cf894a964f367444a8b2196ea31aa58bc93d06da2d6a584cc03127919f64a182df0cf9262e35985a91a25227e11386a1040d21ce4a3857911ca22046174857820e15e44a3843f19dd0ba644f82e912851cbe42b86ed10e5)) (q (ReplayFast.packedGroup 6 0x176c6e38943053a0d3c5a4875b0dd60d542bc86a10bb610bc50783f1000e185451185c30149001e4a1829d069e013c5a48a0f07be1bac2ed842f02320d541a2836906e21d440c386f90162090c003834f11ce250c14e804f16922fbc2bc8a0f04fe09ac1f886eb0bb610bc069829d069e2d245f786eb0092176c37a84f5141d034e3ad875106aa061c37c80b10d42050c2e18253134a0eec40e8b6f05221f2c3ec80d30e7623040d28c3e800f0f3c5878a4103ea13cc0bc8ce31a8e1c340f281a5117e23fc0038159018d18ee024859308fa0d3c0278325053a0c1444785db1402328437c80b104861bac19a875b03ea0f441e781fb08e20fac1ef83ff1a8e14ec368434f9286251402485db12ce0bec44c89830dd6111421742678df202c447e8355053a01245a48afb0eb20c1c18283251942223c5e887330e6a16146a68a7506f6099c12a8579069d176e536893e859306ec164453b8106365a297c4c10a5d0ae601e82b8853718ec41e40f19286012437a829b031e03c2297c93d0a5235d212cc94307de00ec09980b10df21fcc1508d0f17de09b4160899d16861bd439a87491a221d34135893d10e614a42278bb504b213f46c78cf489eb15e43f988e70ea209fc3bf845f140d13ce5278a1b0eb60a845bb8a0f07d215e435086f911ce1d4452781fb18c217a451182511092240c5e444f188b21fe2273c93d0a522c7c49f86f90fe6220443f89c3089e361c5da44d7927a102c3a084f70391113e49e86a91386116442f429785f60a5a151c94304d20a8a1f1c73513de1ce21b1c3e3089e0d8c298446994ca13d21fbc38d02790e0e672838283d70bc417a81ea8537259c1af829b1ae211ba0f4c1e90a310e461c883bc85330a6401d83f704be34b220bcc5918d626aa1c8c391079613c21ebcbaf03ce2eb21e5c023004223321dbc16d02de31ca1c8c1bb038e31ca17fc01900362332125cc4f076102c6058817914da24fa11bc7630a7e0752115c4b903f5087e27984e70d3502c649d8943016213044a48a13043e15e4350829d16920c946508c170d49087e4a18949053a1df4663420d86aa164c3dd40b1896e02c43ad820d097632c44e08a6d127e1d443508bff09ae286c511856d0ad216443b987470a7608da106c0b10eb61c5c2bc86a101621be4536893f127a090c2ed88e70c2a13ac368852b0ce215840418a150ccd02c64a189450162260c4a440b1843e092c11a8945128624ec0588949096a24f437a820d12921bd409983ef0c460f5c115420d8d4215e41db85c507e216b451683d7045502c64a4893f043e092c11a89451276250c106821f128a12d4058893c841b1a842bc8901076e17141f8820d0b5a12d449e804905fe226423388fd0fe61be45ce8b6485ff0f441eb822b8df211a210fc949128a087c4c18942843f087c11584bf127624f44a1894512921bd414e89490af21a8450783f10d4908ae37c89491276250c4a2835f127e182c47e8901045624f402482ff071a226428d806d08ce020c0ea89f50f72111418d42ff9276250c49f8901045624f44a48049128a0f2c49f88fd0c161be43f986eb082e0bfc28d8971185a13fc4488cf5065a0e443b14417888a10a21e5c94912860a545268a42845724fc305852909761ac433c421f928a250c49d8949045625244a1829d043d08ae17d8cc707961a3a10fc9451276250c39589490dd604cc1f7803b0982283c1e980ab07160e3449d83ef045600ec1af82fb0fde14bc13d821f01ee105a395c9450f66250c4a4813307de276450a872a8f6724f4058c94912860a7449d8949128601241f78a0f071a146c0588ad88e5724fc4a486f911fa0a743958a0e856f250c01d835f04d227dc4d182b68cf32e7428088fd05d619e43d98a6511e5204e12582350b8910c622d843087970f2c4d440b192760d4444c89690162119a32dc8fd09fe196a3d9cb9d0f6508de11b86988fdf0abc50447bb95e20cea302cb390c0a2d023d9ca1f08e11da64848ca68ec724fc47e8a3a86570cac6bf475d92ce0a92248cb99092224fa3a3c5f908be18fa078c0f901e11cb64a1829305ca2842395c85b07a51c8e4a388e70db6273238bc4bd1b811bd6024888c8ccf25fc33381dc8dd7185c48a8ace8d4b174c59646678b1e31f222cc4591a1918ee4e784471991175614c8a0a8a27020c40743b198ae0ec226dc93f189e32f459384a518ad135e25d81fa89572bc42ca4149928e0dfc4a183e5053a0522248cd69095512366b48d7c88871ecc4fa441b9516229a20bc23f08b610d421543bb907a21a46fa887a876f092c11a85c08763262459343918c7618e4592431792920dfc56042c1870a188a0f0c7231a8a1d8a0cdc81d143906664a28269087e0c5a081c18d1875034e4a2872b072102ae662894281371d54464408f81fe023a04bc37f1ac6251a049c5ef125901662c88e008053051c4a080290d6624f402c8025012e24fc0bc89470882250c1f2837f1276106c4b78d4f03c2040c1d883b70776024c22e8974812f250c1aa893a8053251c1bf851300b224fc0bc8441028e050401280290b5a025c4a3851300b224fc0a3813b02822ce424f8e0b116a135c5a5800b131a2f0c270850b189e26044a08025005216b42948157127612340d38817088631644838c9d13122c8444a89ab194e33044dc8d451ade) (ReplayFast.packedGroup 6 0xa6614c894287ef005c1fb450b8a160a6a333c4e1032e0a6a330c751199518ee44881da8b0f161c238462f896e1cd22fec44711aa10b21a1c34319f117d625c89188bb71e243c3459b912233620f7c1ef1921161e2c387f0847b24fc3b6823d0d9113c62cd84f088d306ec30884688aff182c32985850afd13ce27989488bab2e7436245c191fa16343578d188b3f223c37c8d050b060e1435c8b3e88d3163435d846887bb0fe41ee83d8886b10d422d842a886310d421841e783ce19822b6c8911a0915a6401836d06590d3629b834d068914fe1bf842e868f0da41a34503854e140a298c94307ca0a5413282df12bd148e260894c89e313c42384347868e0d12289c5d70e5d14460bd817916c513d61538307060a2742279ca2b14a913c637b86d689cf14fc18a44ad969612b226bcc6309c232f41258d9d19220f5c58544c9871211da258c8010b6512b659c85f30e1d105e20b8ca6894f223c2c686c68917223c562409b9042026a242c4bf11ba312a241c29d099111665eb8aff1782243c48b444f99ea2bba226c93f0b1a223c36986868307248c0c143bb89fa0eea16ac75105a9107e21c8530881725241ef89e28777148c253437d8fee1d444c942d591fa0b521bbc5f316a50dce4218d8a85d71d94175412382460d3e1b38c22849f2b4412785c0863b2b5c514431986aa0a7c1a242fd997631cc6b242f98f561bfa16ac6f90fe61ab206cc6f901b10b2665d83b71ac90b064008a9f0e05001e003894719ae250a15ecd2b13c909b668f826c8537313c4c04291999e0dca13fc51113c109e65b889e084db2dc46984267997e26da12cccbf19a9095e37d898c8017002c4c642379ade27aa111cd6f090908366b782bc812f0e1404b41f5999a11c20f2c5fd128907260ba8a52838b05b416441c38f5217d20d2c01314cd035617f80d483430f9413f4103820624fa0c8c7c1128d061e1bb894482ff04ac4ff41698ece380a0adc15b10d9057e0a8816b179d05660a8882882870be42ea413d8d32250207ac18501e904661f6822281e3061412b40d382e21132040c2fd010102c649f88fd046d02960e781c30859001e003894881331dbc4d9405f927a14040e4404d86aa250a003c0a5009a0dfc0278007127a013447380a5070a02c402f8133021a15dc04c80a5070a013402f80b1000e24f440080d3053a250a069c751021a04cc37c88e712860d5401d83ef0d1e0aec1368a410e6a1f242bc874f0f1e321204cc099053a250a04cc6f91002250c1aa803b07de1eec15d826d0eb21cd417780d280bf029437c80b1071a001c49e8801009a2ffc47383850d4215e44a18355053a017c2bc86a1014a1be40588007127a20040268bff11ce0e143a8875b0a52288c0788007127a01345ff80a50eb6288c294875112860a741aa85790d4202c440088e7070a176c1f8887f11020464511893d0a521be43098cb103e633d42568159091602644e64119823204f4183819100d624f44b0808303920df42a1413d92861be41c58385113207dc23c803104da11c415d87350ad2034a078c8d304a6180c0ac81190c2607ca02fc7bb041a15ec3ac8ca10832107c509803105de03c44a183f119b20aec136816102be017a078cc811446180a069c74f14f5026601e8e06809b001c49e80a5071625141a882fb09a202c404c8d910bb6250c02688991402119c04188c68133034c4a1809907de251409986f90162001c49e880104da1ccc2ed82fb04b20e52069c29d12850266052837f0162250c07885790d421be4003893d100225141a880a5070a176c17d839501a609e409e81870e2a02643e987c90e2632c449c814307c605a422388e111ca0684442893d1002211c0ac856d096205fc23841a1853620ec03c826b17fa0c6467a8ae5144615ac0cd818d04a61ee43a34169910a24f4400894500ee30bc41e891f04d621940e2884702b20c7435484f1096205a20c3c13d000e24f44a282fb014a03c41a880d310020e140a1859e82ff13f42a541698f6e120a0acc6f9127a20044218b5f1429050e4a2814310e609ac1bb41438af225140a180770535050e49e880110d2135c4e1413d800e24f44a2835101e20bec06980a50716250c1ca85790df220041c285db07e221fc440813d0e2a02643898cb1052224e41368735028600c44ce8749089e139c0c6869682871c4c1c5893d10020e1444c8a0108f6139c67a8a230ad6135a09ec93d04f2034c37c8801128a29042cf8cd9028207dc500806d08ce020c0e48bb508161aa44de895708b209ac3ce87bd063903c614e894281a714a419d40a59286331c4a18cd7027a250c069804f053a02942bc86a1000e24f45ff88e702d232c4579820101e104f64a180d3009e1be4058829d014a15e43508007127a20045ff88e70232223c3998cd702d2288c57986030402286a08cc93d09da13dc31782d50391034e2ed894502fe250c14e80a50af2034c61782fb06aa09ac1bb40f1800e375c49e40d3928a0bec1aa8077033102961f88a0e800f0d3c003810d026204cc47385db12860d5414e803b07de013c15d80b10df203c4160826d014a1cd468887330e9e343c1bf877d0aee1d443e4878a814b1fcc57d40079286001c1a7804f00920c9414e830506aa18ec57d85db0b2604f40898a010486099c0d081dd0a2625d2003c9430092))))) (q (q (q (ReplayFast.packedGroup 6 0x60c270829b1262327413b814700da06340a286f91a56164c44785ad18c61f1c2bc878b04022aa4178893f0412063452583750be62ce46b2823b144e0dc402c821b17ba233422d807b18090bc665d8dd30a2a275c11b8487041a1b1467b8d1b07662b546e7845e855b251c220853e84ab385c4a1423b978a2d2c55c8390840b252449f823b055a1e64102893c847725245e2893f06ea0824334806d0476082449f818d0b5a051c0a28593111e349c4a3857914de1be41008ad910063244252866315962b246eb84bf01021f4c1d4845f180908ee0c685ad028e05142c9888f1a4e251c2bc8a6f0df208042cf8ad91006250c627823b193e1d442c885f908be020c2338c048477252449f806d031a349c4a382090b3e0dd42d6888f0af21be4100895319662f145a58b39093e17cc5a9818309c2084c14d869b0f8e346c695866903de09546318aa9127e06346b282f105ea1b9c6a7863d08b608ea12aca81197614246e98492840317bc25b87e707c6222c12a406d927e01b410a86aa80db24fc4a48145028e16b4036894306c20e7c29c87711006251444785510f5e1eac55787e70ead01b60368779127d01b64a1893f040201b44a3873f127e039a100c2150d55039e4a48145028e0d54153818d06fe11d41b28ca90b26292c1fc8345007e1c7a036c93f031a303440c876711ea24f449f873f12920d541ea8145028e16b40c68a4b0fee0a9c1ba806d07ca039c54e837f0b2610ec1a2406d90321d9c47a893d127e1cfc4a4835507aa05140a385ad11ae06341ba85790fee0a9c320820110321d9c47a893d041224fc39f894906aa0f540a281470b5a063452587f7054e190429b834d06ce0dac0368a9d155e1d14218889908ce020c2d185f90bfe1dfc30c8b5909720dcc42585e280db1cfc4a48145054e051c1a6836b06ce14dc40c876711ea24f4104893f06aa0f542d688d7031a292c3fb86410e8a10c444c841508f601b4233831b19ca020c13585f90bfe1e6c2bb89cd08e2211442584af0f7108064a28a9d155e164c1a2831d07e210ec44c847b06c6082425c8565032a222c2e28c3d04022854293436388e217fc041806b12c10c761dd8c07190204a418e40e792920f940a2814706aa0a9c4a2836304d20f1c29b834d01ce0b84162836b12aa0f64224838288770824557835512920a9c1ec888f058a344c15d8195007a222c2e2443192920f6421883f9151210ec4aa4745879210c445f473f927e190439f877912791cfe37a8dd70e260b021c8cac9127a2e6449f8d6507221da2391c2150d551b0e49e852913f513be5578d1310a208d60ca863e840b259c5898a708327064c10488991626305c102889f184e1b0c5cd8195046a1b1a18ece0506390eee1dd84ee8ccb1fdc25f888f0df233d439f46578df21fcc3a288dd1bce0f8a12ac2550b95149e4e6872304d611c41aa860d0a4d186630c84708ca3190405b809f08e114d623d846701060d4c5ce8dfa8597252410c803b1866329429a803b052a177c16580aa8a6b14d444c4443900a16a435987e90d42182c2bf86890a02170420f86650ca2195c3788887121a110c4ab441f8b52182c3578739083d012e02585de8ec72ce45a3422b8b521acc3f48249142a2abc391822b0ac9107e2c6876285e711dc55782f287eb204c2b2436586ca0fd420f47b394da24fa3cec75112091e3e3f98bf68e7708243be44a5973224fc39d84a48f17082459c849f1c1617cc5a58517092119a65cc8669127d1e261c48c388cd319a439d477d81a60b5418a81950c791cc613581a085931cc45184259993a0ec45548c9d128a2a0412c82c90f851dbe6cf848c8edb24f43fd8dd48ec72a1c6d24587838e06740b786bb0b0d1d7e3af86bb0fee1d4447e8aa305d6298c3f4474f88d21de449e42078302081a3a6c1bf008d1d262c686110d761a243fb86c7096618c23a3c6110d761a243fb87e90c611cee2868b4b167217cc6cf8d5e8cd31de45644209841222dc4a442098412277449e43779672127c1258c9106ee2982104c949000e04fc104463191f218c433444af82da2abc257473990d22f6235cc38f0d711cbe1bf8bec8e571ebc2ed469b98c6372c34d41eb9aca07ac20b41ef89c207ba22ccc9d082e32ec22c423f847e328a38bc947184e305c5398a1b0221135e67b86c483df092c0f784d68017133c00546439246002a232c57508c9123624684a50c8625720fcc3cb05fe07e2387c60708e5116664e84588e071fd463646fb927a20042d941fb899a07ea37ac7f31bf91a6e631869b0daf313c554464f98c6359c32745f58bea24f2194c3290ed11a4e498869280b31fcc49f8751090201642c8845f0205116636b819d08b1105e63184168daf32744a28bd71bc2116663184588d1f34ac54d45fb91ba26fc26141c38bf6070a327cc4f0d1d161e53284770b02193a249c9d7046e124c243449b9796161a249ccf70d8a0832159c49b05663164249446982da11a21bec171038e0df20d2c00d03491b4e69f8dc4844734f411146c59a7a3712356cc59131108de6a282368d4b351440342678ede099a312c62513611a6e4cd89b08d3318944d94693933626ca0fecd6903f91a3e48489a08d0f089c10a86928b83182c2e0453186aa1eea119c531046513d627a89488cf314c45bc457f91fa15fa338c8f51405) (q (ReplayFast.packedGroup 6 0x1af40c982030172082449e86bd1292064c44f89470af227740a1847500b2140435d88fd0b1a0a9c1a88d9105f610d41a284d108860bac1b386cb0d56073c0e68a89067e01941fc8385180a33645f08479049e34d468c4203928a250c11d8b7c838b082402c89dd129202e41bf8297128a1d7c35e86bb02860a9c2d68147028a1fa42c9803f0672292c40185c10de224a20c9c94700b2082449e86bb1292050c15385ad028e05142b887e90b26064c49e86bb11fa0d446c884d105d62b5c2fa85d4832725143af81c48173050c10180b914ae25244a38c410f6502e60a1820312920a9c05c819300ea250a0c9c203028625240a381451286019a05cc94902861bf402c86110b1a0a9c4a388d7165215e441289430f3e384c0258307060a1bac3e580b90325080e1018059041224f423489dd0c221a2435d894902861bf447e858d054e086402c820908d2277435d894902861bf447e85ad028e05143a387e91b02084210cc80b0e921b1c25988550c6225144018502842321544a24203927a016423481430dfa23f44a3881907aa11dc104805913ba1aec3f485a90b5a1c8a0f6c3611285079647c86110a02161a0e5ca8d0c4d07162ca8942831b15e435081c48287082402c888f0b1a252447e86f90286182c35785a903162a1c68c81bb012e06344a381cb0286252402c82090d5e129c26089430bbe062c44785a9150e23f4305858d1a32051470b80d3083e05220e5c08112850636447841e8287050c4a2894316fa016410489490b5a051c0a2877d1c2d050e37c805911fa223c4a48943053a120c32d86f5028616b42d38075173a33d44a3873915dd050e02c89491286120c39d8a6d029104e649e84bf0eda1f34468410f8fda207a05cc94511b623dc30886550e9e2224324408192920a745f640599286016410480810172295c4a482a7127e063410c8139041e0654620893d06aa3294228803b07de0e14165810d128e251447385a9139a1fa415d81e5058a198205cc943041201644478949127e02046208205090602e44a240819286050c4a2894901020a9c10480590b5224fc0c6810f16fe0dfc5f682030ea2051c0a280670b2624f456a8254821f0d540a18945127e25240408475054e072c02c86a10b5206344a3857911ce08ec49e8d8904721e7c0258307060a019c44c8b13113a305c27a8b8b0422170c61783f904d6269416f8cab0a322adc0f6810e84ab1acc3f485fb0a09043e087897484770d541538209020629dc11d4103928e1a842d4819d020508ee5ff85a90d661fa44a388e70af20a9c2c8823b06120c1c1828aa30bf22c4c27b8477071e17a442787168477269c3a88905154611dc47f838f084d050e4a1808100b224fc0c68949054e0bec56c8d9106a2197c63f82d905a20b5c04185df08ce22640a189d0840316a435987e9128e15e43508751120a040c55186b908ed040e0e38c950bf608ac1c288a48103250c4a481cb127e063414e808106fe2fb40a381450b263632040c94900b2072c0408945017224fc4a3810311ce15e412486f9111e1a842d4818d0eb61bd43a8820116de32c4238821512b611ec10f8a5f09d622740a38a15010615842c98c0517f231f2081c361060e0c1438340b992920a74104888f00b216a449f818d127a081435988010bf62fa43f4836104060c244a38c4b0af2239c37c859111fe213c2ae82ef09de17e2040c943127e349c4a38579041209240c682fb086a223c2d4829d09062b64401820501021be41a3837118ca08042cf8b9d14a20e141c5889908362c4c4ac85df006223fc10884c10172040c45f873505ee2672102c5a9127a165c29487150e261f6458d41cb928625240e582a700b21a842d483550dfa23d410282a70906197c5844205928a081403a8557128e2d5c2bc89251ab60e7c6138c17127a200c6828bf0843716a4359839a840b051c0a285930409072e4a1888f00b224fc4a48355053a072c14e83550412223c0ab86170b52063442b8483122a28e437c8883040223d4375894706fe0f941348ceb0a26195a0e5c9450eaa072c1bf8bed07ca080c0a381450b260d1440188830aa223d437c86eb0ca21eac23d8b1304be0ebc4af86ed1b55072e3aa88db0412016430b85a9128e23d437c86eb165219fc0e54213927a1acc25842058f3e2c2470b4203929201d40a381451c2d072e4478949073e200c2618c451391039e3c382030bb501ee364832c80b301645be403f929211d4153818d0a7e0dfc01f843900da0d3c4aa406d87ba252202cccb300da25240a381450b2608242d6893f031a01646958bc516960dd459c849f0be62d4c0c184e104262e644a18c4f12661e7c0738361130224f456489471a361fdc25285790f8e0c3c03d893f129201640368147028a164c4a1818d054e0d541a2836708ea292c3a284311132374437381cb0c7901ee4a28c9d12621d446ce82671502241428489d7046e121c10686c519ee374c65d8329111e12fc46e8ab9077a2b7c56e85f70c7a15641c781951b5a109a02cc05916f901d6397894880b3252402c829d128501664a48147028a09545e2893f12920dd459c849f04122d2c2f98b53030608144a28931193a32cc0368147028a164c03a86691286313c1aa81ef068a2a041568205128a1d445e2893f12920dd459c849f04122d2c2f98b530426) (ReplayFast.packedGroup 6 0xfc4a0894309ba2f0c0038b4b1672127c2f98b53030613844c08c63197a082464e8acb094a092c55486931262064c68e86a1012e32cc5408509034e251c68e8c9d18c6313c6598d2b0ed232ec6e9819919ee0a444f28917046e350405c8486832700fc1038193127d026604c8a8103e5083e2848cbb03c3275c6e981e084130bec036420780da0bec4a2420592920e34455420392261c0a100c941122a118a036c06d12860a744a441f384b62fac0f2c9d703c333dc039c23700e507666b981d880db250c0368355067507663628a9b0d4a0762036c03f00da290c49f41d99a760784243406d9292250c036829d06aa0cea036c06d1291034e014802a80e71b14106848680db250c01f8941000e01b406982950ea201cc1f281e5127a0dfc4a085290d6616a43508da10fd216641ec890503b221520f2c9430f3e034a0ecc891038e262a0eac03f12822ffc3ad8a2f007e25045ff87f70a52001c1248943111e1be43ad8cf5097e07ec0e7c35503fd01ce036803f1282251c47387511286034c14a8073000e1a842bc81cf127a14a43fb8da103b200ec1f781d5070a0e3c11584ed0e5507664a085a9127a1acc3f48393128e239c3a88103009507562d486b30fd232bc2cc84c31545073e4a1879f01a5066613682bd046e121c10686d31a562a6a069c0d303320dfc220842e839b250c01d875b007e250412486f506aa11c423d829d06fe250c60f837a838b16d45f24199807e01b44a381938af2290c4a086a10eb62e1412488e7111e1bd437c8471196220c427586d10ac206540bc808303b237fc0ee413d928e1d6c01f89410492250c3a886f50fe60d5423884eb0da20a7437c894307de00ec4a388e7111e0aec2ed8c5f0f2a16442c18b3e81a700fc4a089150d4213a2039c949128601cc01f8941052a034c15b803b0156251c1738249032624f409e86150cc904f60c9893d007e25040cc86b30d4204f20ccc94300e6034c14a803b015600fc4a083ef0b6e0b341e9419380e6250c14a80d300da2d0c189825d007e250415586a1012e259c5008bf281a7250c039829500da00fc4a080070d42025c069893d101205ec65c87f70401034e039879f1285025e4a0891509d101ce4a4806d007e250403989151972251c3ad80970dea32c204bc03f128201b403989151972250c42b894714861a842d4813d032a1d6c12488e7111e1a8437c86f508e21c040bc84eb0da223fc2b080831a462c92039c03f12821a842748073007e250403685a904921d6c5b786f51b5d01ce693894680db25244a289430a3a00fc4a08943128a0d7c036829500e6215c35085a91972251c124809707de2d0c135825d01a60e141c6875d127a14a440486151a85034e01f8941000e251c12485a9195e2f54617837b0b7a11ec4b385bb127a1acc29487f70fd2178425c8b9d143620c437b841a812f00fc4a08943128a0d7c036829500e632e44a3809701a6250c3cf806c81a700fc4a086a1127a202430a85a907260e141248943052a0d7c3ec87d504f6034c01f89410d4224f4404861502f616a41c9890d100a1fdc29482491286215c1af85351ba223fc0418bfb06a61c2c3b986d903ea10241858aaf04d611b42e58a450c19034e44c8479006207d41358b89057e0f241638566812f00fc4a08943128a0d7c036829500e611142174073928a250c375894704d20f941bf843f00e501b64a4894300da14744a2406d80da1f6401f894100da24544a289cb1972251c0698943053a1fcc37c803f1282223c399894706be16a435085791802173c0c9803f12821be44478c010fe61ccc2eb8947049a1bd41248b9d04d6050c10f8a15012e31f45d541938a1e15242e583e9057101b64a48945128614744a1806d128a0d7c03b819880db2514036894701a6250c14e803f1282092444785a90d4225dc42b89510df21f5c2958b6f03e61b742e7850f0a92172c1f48d8282871bd450d84c481a700fc4a080070492185467a817b12860a74447835f040a259c1a286f9100634cc3998b9d1962130452886dd11322e2401883c90acd01b64a2806d0a3a250a036c0d312862514134803f1282223c322850f007a16a43508b3b0ae61f6c3e8806c81a700fc4a08617159e251a058c93d096615342ac8dc280f7250c1aa803b0526323a036c6f90e6612f432088f500f501960698355136a0cf4184880318f5016640187f3073d012e4a285910f960efc6cd84ed15f100fe025894902860a9c02c8739128e01944a4803f0096016439c894706fe051c0a285931bbd019603a8942807f00fc49e8949028601940a3814500ce250a032c2090c8201643088143007e24f41b6804b0e72251c2f588fd0b1a2524153880b00ca00fc4ad893c80cb075405884ff098213c42d585e2807f012c02c8739128e17ac329894902860a9c35d89dd0afe079434481810c1e0dfc23a8a4b00da10cc01f8307060a13d45898403040e298c54482eb0695012e0a1806512920a9c025819300ea250a0c9c14300ca25240a3814500ce250a05cc2ff076e08341e086c4809725240a182a700b208244a389430f3e012c0338325028a309c20f8b7c80cb01640a1806514ae29b44a340658172050c4a48209127a277423a86bd054e0164032837f052e01b421989450ebe0d2c54481c50eea083c1188ab480cb252405c893d0286))) (q (q (ReplayFast.packedGroup 6 0x1b5a0f2cab3182d078653e8666800f001c49d41d5891e2d2c2f9876e839b24545634041855e050402041a783e229846af8b83034e145a0dac26b0a1d069e0038b4a833f11043484191928a0d440c340eb976e03ac0c84007807e001c4a04199833e25d20c6c37f1b19060e096859282db110429f413d90ba2ba4618411f9aca083a081cbeb01cf251c68d887d03c9034e34786d2819f250435785a908c502ae3b0822100ee111405540b98a120782055cc1d01f206d4078408196961d8a039cc9b062d01b649e84b3048e153202dc94912860dec05a8a3e809700fc4a0800700961abc3058943129201cc03686a1148620346ad828106120bec49e89450b521abc47e857f0fd230e2025c06d0096016c040894280b7251c02d89431292012c1f78073052a01b405c81d500da01cc025894312920a5401d894506060c0405582cd092902e64a18949052a0fbc01d8355060e0c1415d8495012f0b141cf405b9292012c039893d0556250c14a820500cd012e01f8941000e025c359804b1a3a251c6598c4f128613745e18b4b1672127c2f98b53030613844c085a9129201cc14a806d00ea23b469588910fd217ec4a9805b193a09dc05c8cdb1ab61cb412d8ac90782275c25283b115022fac67b86c50d4a121c1068157163902e64a2859112822ffc3ac894906fe1a8459788090fee24140bd8613154611dc47f855f0f961e341d6866480b7251c1bf894307ca0a8c02d409780da250c039893d1ab600fc4a0800717862b2c25289490096034c4a3837f07ca34746598c4f09ba2d2c59c849f0be62d4c0c184e1130224fc14a807500b6251464e8931076209dc5408509007e250400386a1128601cc49e8d5b128e01b44a483e506fe034c14a807500b6251404b8931193a34ac4768d1d189e2d2c58b80cf00da250c039893d1ab60cd401f8941000e1a8404b88911a3a251c2d48c4f169605b405c8b4d13ae08dc243820d0d8a33dc0ad81a70651033e1e089d7046e121c10686c519ee056c0d38328817305c40b6893d0196186c06081950a45016e33a808b0a35012e49f804b019e016c17d806c80b72514473806d0eb200fc4a080070d6625241bf894307ca02e42bc86a10b5201cc14a88ed11221fa42fd859101ce13b410d82f31af223fc36f82e70f1a246c1ab80b5074a2c1c02d40cf80da250c039893d1ab62524025837f127e02e414a88ed07f20ff419a82db0182353c0bc8d47019d012e01f8941000e047c3598d1b017232cc627894309ba2f0c5a58b39093e17cc5a9818309c2260435085a9129201cc14a806d027a1d6449888e705f6327413b87c702061fa4695804b007e250400385a90d661fa42c888e70d42356c59787f7040624143b9890d15460bcc29e88ef0dbe15942f887e11b35012e56484a507622a0428489d7046e121c10686c519ee2fac66d804b165d04f603682fb1289047e01f8bc31282001c5a58b39093e17cc5a9818309c2313c56584a5061e250c039893d1ab6346c05c8cb309ba2604499811f1262189409e82fb00d904f664e83b1150214243e38d2b13ae08dc243820d0d8a33dc0ad81a70651047e03682fb128902e601f89410c2e1a8405c893d02ae368205cc073128600fc4a086eb1ab501ce4a4806d128600fc4a0800706120bec4a285a90d42223c039818b1b4e0e242c882810df21ff2039c943129200fc4a0800700da02e408a813d128e223c5a58b39093e17cc5a98d1d0b520bec4a28931193a32cc1848cdb09ba313c5e1893f030613844c0827704b601cc0368425083a00fc4a0894312921a842d4830900b225040ab84e90dc211fc4588083032a0e5a039c0730d6631d46228c4b11fe1ffa039cb4b1672127c2f98b53030613846318c4f15961294554824b15022fac0cc8bd71976359469582ff076e33dc1e082bd00e50456182830705f625244a1829d06aa00ec1f7850f1c22020424a82bb04de0454138839f080e047c202413d80da0bec4a288e7061225244a1803f1282001c2d486a1027a1abc0c5818d1b4e0a0463d8477155e0fd209ec03f1282001c5a58b39093e17cc5a985a900da02e417d89451262327465983091292250c66d8c6309ba313c5e1893f1732060c270898104ee04f43e3888f032612446af84db15022fac28a81cd1286252401f894100da223c49f86a10b520c2420e842502ae206423f819500b21b8431f84ca839b2ae40e686b318ea311462588ff0ffd073601f8941000e17cc59c8b4b178624f45658adb189e250c1de845904fe08dc243820d0d8a34ac6b9419396722d2c28b413d80da02e465982fb128a24c464e8c4f007e25044a184dd1786001c5a58b39093e17cc5a9818309c2260413b85a911ce0c244a4829d19b6346c12d813d00da109401f89410c2e24fc35085a905f6251418489491286016444786f916e6055c23086e110321544485847f0f52065435387211b0d04f609e86b31002223c37c81030fd22fa41778a5b1316213c2f4413d96962ce424f85f316a6060c2708acb094a092c5408beb0f8e09e411b8487041a1b146958cf6817300fc521813d128601b405c8947010325241bf8c9b010104f605c8209040e25240e6813c82b7374c6598cba8133133c5cc893f189e250c0c18a610cce07bc04c40b9807e2504003888f040e1bd405c84bf02b607ea05cc207189e) (ReplayFast.packedGroup 6 0x250c01d8e11009608841f7813302aa059457581788387251c1f3810507560cc20dbc94706fd061e4a18295160503a607481868347250c1aa846f053e00c449741818eaa312a061c8fd0ea21fdc41b8be3120a344c3f480b5114a2a8c2258c12816b163468987e908ae221c4228465154502ae55e8c510f1d005e5c186ad14da0f0a00ac93b002200540c08899008a25040ed88911396244c486800112860fbc1c38a2d036e070c0bc80ab128a1d4416687f30df20e7400b826b016a1c344ca88ff08be203c0d18785164a1eac13e85830b1211dc2388cf5096e073a00bc2d3002e004400a80c283870e1c536893e836f0c143f98011002a226431183ef145a0e1c01d81db1122000438688ff0b8e1d440d18355057606dc22f86f9164a317c6e641b78ea21fcc49f86af038a2f2c54b8a5b096e06dc2f081c313d106de35784ff0d9e17720d1c8ff0f5e29744f4411f95022aa408f4181922a12620b7c65b0b0a162c227416b91220f3a0a3c899161d051616a8314827324fc3b385010395045e447893d097e1acc57e898a810f1b740c34055863601540438b0c81872bd45fa40ad8ab225ba044c93d0a02258c5e582ce810b0c243a889a680cb24fc0b58df8807f00fc4a44045929200fe49d803f03020854022894505f611141a88cfd00ee0fec2ce8191010a2a1202fc9470a0e15b458c4057927a24fc28083530e0901362f58564808b017c49d8057127a019425f8045009a0c141848307162620045be888f0ce21be4551832b13b50136032888f008a0dfc0c08d8d152a23fc3aa8057127a12fc02f81a3158a312a022c947008a013402b893d0112019425f81a3091502a61c2888f1a09022602b893d100212fc02f81a3127600fc0c082150b2202b404184f712d611dc00286df011224ec3a883611285022622f8a33126e27b402a80a910ee33f406181b30f1a0224046882308e60cec06f87cd0a8d02b649d80ad0ea20d844a140ad80ae24f425f88010346151402f85911276117c51986ff08ee30a42ce813903d90136536893e808b013402b893d1002251c03284bf00be068c49d8181042a0c14184830716262df402281b70612251c02f8057127a02b447f8c4b111e1be46dc40ad928e015c49e893b042a060402f8065009a0c1c1828b13008a045c183830516260c2402b893d1002019425f81a3127600fc0c08215000a1b7c63d82f90f56020c22f80ad126e0c1c02a887703ae06cc2c780891046081c363411796fa0c240d18117126e24ea08bc145162624f44008947097e16440a38b13127a111c3cc8116828f10b446a8117054225e438d816e828b05142fe8146836f24fc2808a5918f60b3c3458cf3088e06dc2c889371566051a0dbc93f0b0219341bc85e6828f24f44008947097e045c23b82ef15620a3415884f712861bcc28f86730d16079460d8c290ade170c4b741458f3224f208bc93d1002251c25f820718ea0c9c38d8c170db60d02056c9ed088e33ec2164045860e0c244008385071a0c9420c88231492223c37c8d0505de164423b8b110f4600142c7894301860d546a88031008a21da026c057127a20044a38065097e068c49d8181042a045c49f804d060a0c241838b1316fa1a0c342854d0a86020c05683250832223c1098343000a250c43b8355006228da056c057127a019425f81a3100224ec01f8b7d0d0a150c041828d0a9a1a0c49f805f030208540b78591189611dc22f88af000a1b7c4fc8447126e27b4056805501be21dc23981d7011a06ca026c04d0b320514341806500be24ec02b893d111e31d4625873d03d90516026859900ae24f4032805f12762df40a281470b5a223c242873d03f505be4478c74809b045c49f8057127a20044a384bf00be068c49d803f030208541c2838b111e3414026805f070a01944478d050b221be402b893d100212fc0d1893b0302085434186850df6150c36f88670dde020c2518ae90f2e250c6de896b180a28cc018817c809b2df431e8b1300d606dc4b585e9010611dc2a28553009a02a208bca6d128d019649d8057127a22dc4bd893e80bf24ec03288b7127e04fc105817102de085402b893d096a200402f8c290b3a045c4a240659276019402b893d0fd2068e49d8057034624f20fdc4ab1285068e0ca86b30c7905ce50a8aaf08ee160c2d240579276015c4a44069861a24fc33084f90585015e4a1829d03f60d541a28b490f3e2c5402b894703020854032806900ae29b44a34069927e1de40bb8c410e0e00041c58ce9132a1cf440186f90dea30d4214842711fe203c59f8a8b0a9e020c557831517f219ac0d185550b8901962d685a916f9015e0fd803f0302085402b860702e601a449f8949162a0dfc4118d8d16d623e4032894307ca2e9c1074065957a062c2d68b7c80af015c49f8949162a01945be85ad16d62af40fd818106fe363447c8943041f11ac5a4888f07121e3a032c057127e07ec0c0894906fe363447c8b1516d618844a1846b053a16a4032888f16022a5c26440579292250c1aa803f08820a240fd817712b60a74383814711320f9402b41fb860a0c1c0fd8b13129108263f986f912e22a2c273420791221faa0fdc1fb12920a744a141fb92b624fc536894700ea250a08ec7ab0b221e443c987190c5d045e39b8b808147028c08b811d12a907ce6ce889516ea)) (q (ReplayFast.packedGroup 6 0x3944a1850f1c220fbc1aa803b1a9e02c413580390576018417082e3128a00d4223843702fa029c2c8848108e6037c06d854712aa13041b580bb195900d643b82211c320172017c5a9000224f401684fd005e000449e86b3008a14a426987d9122624343e787cb0d2a259449d838d070a012c05e802d09ee29246c9806713a601bc0bc80bd005a36f43ca8035112d01be5b086f70f2601bc0bc83850442103c20c806b01fe2fcc44b84790c5a2a0a037c179017a1b9c01a889680cf24ec0bc8001127a00b427b801f0d6614a405e806d1a0a217423b8589036a0f5436c88ff1b7a1e5423c89450f1a164c519403580f20f6c4a1402f803e000449e804512761acc29480bd005a03940ed8caf0b52259426987cb0f9e13f427b8a4900da05e45288945021a00bc6808a1b0ad900be607859111fe33c43c6401586fe36342d4817b09a600542794001805a020c072893b00960884017803501ca019c22380fb000201bc2d4808e80df24ec0258221127e05e4037893b009624fc0bc8307066608841f98e1100b610645b6406f8b260c940e4842c805f25141a882fb133e2b6403b806f015e24fc017846f14da0982017c13b005e02cc569408f806a0004016850109fe007c357893b00960ccc06e8305066a03ec047810d00ce111c04180e501461634260886f09520c9431d40a38176031405f8593064a35ac068847d01f210b40a181ad07c2028a000c0fb011e019c49d80bd005a020c072801f12d600041c2838b071a22641528ad30982223c2d48119111e13044718a3311fe34143f98a5d11d61be459887350e9603d439941199b6a24fa07ac6b50239000649d8035005a020c4b5808f00ce111c4ca842f03a624fc07a893b030a03ec07280011ad60a9456984c1040e1b0207ac0f509fe28ba07ac93f0d5e01140728119127e054409580f5011d04665b784d3002a0dec4a140fb80ce023c49d8447006a0114016808301ca16b409d8c9b12d628ac44c8001002a10bc0e9893f18422cac29580f59436126a047c93b0096251c0cf808f053228aa047c94701ca0c5a033c0e500ce251c18b80671276012c4a3819f053228aa033c93b021a088405e802d01ca250c70883ef06aa00ec61f80a70576158c07a82ab0f3e019c64d808e81eb012c11080f514da1f2449f8aed02f2228a07ac7f307b627b4154879315ed029e6e18942806b00d42108307066624ec072805a806b011448a80e501ea251c1f3837f145a046407a894706fe24ec02580eb088208840bc80fb05121a742b18035014d046649f86af08c503d608c893b005a020c4b580f5036e03944a3826107ce0dfc51583d0823324ec11080f5122a02f401680e511aa04340d782a90f261ec43c881190506188431488b9127e03ec5e38bdf19ea37a44a186e30fbe23041ce4119922a2dca07ac91512762514022804b05f602bc49f86211656113205ec76701ea05ec3b580bd0ea22514393812e817b1dac49d80bd009624fc3a880ae81eb24ec05e802d050a012c022876b0ea21d940578a2f127e1abc6f240bd817a24f435987d50fae01144b984df173902f649d8767009602f430e893f01fe1d444a240bd973a24ec01682850ece05ec49e87d30ed604dc23c84d9007a02f41a8844513fa2fca05ec751128900b601680bd14da251a05ec0bd0b5a00b435780450402039405e893b0096067c515801500020dfc64d802d0d5e36340b6870d02f623fc51a8ddd0c0102f607280bd14da00b205ec317128d023e04780f0805b00b463f40bb82762b4a016c119127624fc0bc80f511fe0394098813b005e159c01680bb017a384436a4131927623fc0228dc7026223fc49d80e5002623d4386833300b504c62c9870d0b322454490411981ea039449e8131127a24ec49f817901ea23fc0b480e50fe604641bf8dc7128e00bc6de86f9111e17e405489450b22250c62f83ef06aa0aea08cc0f501ca250c1f7811907a104c649d893f0556371c0bc822112860fbc1aa803b00ce046415d8c3f01e6146208cc8ff193623d438640f581ea1dac4b840f598fe03d449f40ff82f208845288445144201ac44c40fb92760d544a140f59276012c057875112e102be1108945015e0d4470a40e5853a250a06ec3ed1ab902be4a283511135007e49d8007044204cc06e8947020a0f9c220837f02ce070c3f9801f015e164c07a870e815f02bc06e89470fe6007c1bf838101c9007e00f893f12760abc098852f1411037600f8a6d127d02be00f893f0c4223e4057893d16aa1fdc3588138815f250c1f7829d12760d5401d8e11044204cc61f816515ce05544a380ff114201dc67d81ca803f05e400f829d1285007e0e2801f039e001c08c893b06a201dc06e89e7044206dc17d8cfd088a1c040c182ed005e02bc07d8ad8839f24ec003822106a20bec44d803506a221c200fc0ff003e037449d8945036e072c22381830082384423941c5927607120e5c93b128a04343a8810501fe041c1108133185e305c1c2871110d206bc2c880031c2211ca0dbc75b122a027c6c240dd928e0f9c50781b6803f24ec00382210032007c010805d087a10dc4a1893b00e2088414e8355007602bc06e80db047d06be59a817c80ff078c038893d048601fc54787b10ffa22f20c1c007044201ac5f98899030501ae035830712d606bc0df842a838b) (ReplayFast.packedGroup 6 0x9ec037808312d622640fb847900620124205893d120a13f4238856f011e327422280770dce10d422e845f056a1e0c3bf80f703422672037c38500e6082c03d8751007224fc0b6894712861be43f98355053a007c366880f0f5e28cc03f814100de284c018804919b2130449e8111015a152a03fc93f1b8e31fa038c70d1a8e294450788ff101e117452e8c9d081a09dc0488c9103de2aa454080b9197635944cb807100fe1efc5d840919672069a047c0070416013c6318c4f102a01145e18b83128607c45308c911552138407189810d36251c3e38d1b053a01bc0f78cd91502141c17e80b880f7001c105803900e624fc0bc89431a9e0d5414e894519d2111403b8a510dce10d418d845d04f603bc15a840b028207dc6e38961010631fa039c943053a29b45f789468073328419b894300ea251c4a18d4f0072082c17d8945009e1fcc6508305066a0cdc3b586f90816023c19b8ca11286082c00a894708161f1c37c8d2b1a36353c62782fb128a013c3f98c9d060e0c1419a804517862ce432d893f02f202441c287eb1a8e0ffc0378593118a044c039824300f623fc40786590a7502464a187f305f625146508333066e007c04882fb128a24c464e8cb3002a2ce424f80071706127412b865b0ef6082c027804517861384285827718c6313c65e893f102a2e644a387c71a56346c4a187f30ed6026c448893f02f21be44a38d4f05f6251465083b701aa106c47f897f010617e43d78591142a141c09e81e502c227cc192409b9b3a2a0405c8cbb1aca2aa464881f114c102463f58cd9064a141c0248a13006224f42608be709fa152c2c8855912dd023e04884790e2a35ac2c98325185a05ac1ff8a4102fe1304043808f127d02464a387c71a56346c6278943002a001c10582fb128a013c6318931193a32cc65083370ed601145e18b39093e2e0c24e8471143611f44808593127e2e643bd804903e22054333893d14c209dc4828c9103de2aa454080b91976359463985070b36363a047cbd111fa05ba043c93d1a8e32da03dc93f02f206642164073926232cc24f80071706127412b877b09c2142c13b893f102a2e64631893d159213f4247880f14c2090464881ef17ba047a037c94302c6284a01cc2fb128a0cdc38989430072328403a403981c2251a00fc073003e021c4a1401f807201ec00f817b00e624fc310897d128a0dfc220842d11fe14b45e586810cee01ba043c37f143101be03780aa80f725040224073928e007c49f80390fae1f6c02289410a5a2f2c039835105f62b0c0434073808a250400f893f0a5a00e45e589470eb62512037c6330c6a1ba200fc01f0a522504022401f928624f401c877900de251c296828702f61f5c3ed87cd0fa21be450d807b00e61b64191808f00721f6c0378947050e24f43bc852d14361f443e687d702f61be403d80730db20c444338171038e0d5414e8a5b0bd229ec63088ff14660aec018801e811f25146de8be080f72a2c6de85c9128901ce0378947127a1de400a8039050e14b450d8157053a1a04336867702f61f6c18a80491b8e007c5288a0f03a625141f880e10f8a180a037c039127a012c0bd87d70fa2018e1bf894300c6019e4a183e506aa0a74220837f04ca24bc48d803101ae03b41da80fd0b2605dc5d4406386aa018c2be8441051221dc2b18473007625bc5e380310f62117c35f403b82ea19ea01cc045128214b42958039143600ea01cc0390ce2251a01dc7db008a2504295852d007601144a08039128a0bec0c8826b1bd216bc2b782511b7a27543374039928600e44a28067127e01144a0852b0a5a0bec2be8191128e09ac50d8de90ade057a033c067007225144a187db0a5614b402582fb08d601dc0c8844502f2251c549826b04c621dc50d849702b207d2033c9410089018e0668b4e8073250c031894707ca00e414e87d70fa20114025807511da0dfc4a08a2d005222440ab8067128e11046a7837f06aa0a740b6868d0b26117407e82e90b7d019e49f86af005e314a031c7db008a2504295852d007601144a0852b0a5a286a01dc0e108e215bc0ac403992860a743eb87db0076250c14e898700c604fc4a08529127a14b4295894302820d5414e87d70fba00e43ad8ca108e225c41a289010336020c1b4893f0b1e05e46e381df084e319c5074063928e23b201dc075128e082c294852b0a5a013c50d893d00921d6c4b8847114461be400f80830ad62bbc4b581468073235404d402f8bde17ac61c402d819a2d4200fc7db05f6164c4a2847d0fca2dba00ac00112820112000c001127a007c00a852913f5005649d804b04420114000893d0d6614a4072802d128e2edc220819f020a16a400a802d128e03940394015802a25940bd8063126a01ea016c001127a00b4072801f005e0a0c01c847d01e20e342c7803b115e32bc5398b250dee11c201dc067088e24ec0258039133e2514086838d01f204d4017817b0442000449e80bd005a0394280803b127600e41c680f1002600b4000893d01ca140449f81bd0e1a0ccc02d403b927e06cc0798cdf00762bb2033c039071a24ec025899f01e203e4017817b0442000449e802d0642018c0d6809100ce10b40d8842280cf01e44a280bd01ca24ec53f803b8c12250a01cc02f02f6000449e802d0a0224fc4e2893b009608843598529017a)))) (q (q (q (ReplayFast.packedGroup 6 0x37b4174856303ba031c260815c80fb346c4a382fb128a24c402c8cb3193a0c2459c804b1706313c0718c63008a2f0c4a087c700fa138465e8095053609dc04b800719b634ac12d89d7046e121c10686c519ee2fac5408d9d049607e464885f314da2e640d3409798c62ce403e84e1197a1be468d8945126232cc64e8b4b012e096c2848cdb1502367412581f903aa0ddc5658d2f1731025e2d485f31696318c59c807d09c2251c3e38d1b196632744a28097111e16a45a5893119662ce41eb818b0bf62e6456583770c0a07545408ced082e056c69580e6812f026c56581d5013e096404b4095989e318c0228bc300962e0c59c830900fa138465e8d1b05f625144988cb3193a038c4a08c79135a09dc6ce8a810a12028404a800719b634ac08140958b52223c0c585fb0129028617d894516720c2437c894700b2028437c894705f6251418480451282326463d83a1096e08a2050c09505de35e425a888f0e69027e44788fd0f11026e44785a90df2251c177898b17d212fc3a0821b0dbe1d0c2f6884f11f6237c6734097928a24c464e8acb1b3e0f0c20b8cbb1a5602e204ac04b127e20545cc8d1b19660bec64e89451262313c0718c6318f226b413b804517862e0c184807d09c232f46ce8a81128e1f1c565848f14c232445548d65197634ac05c407d893e12743bd8a7d01b2114a037c04b1292250c12f835504660a741f2803b02f237b40d6806f074e0e641ec809508de01f4183409592860a741aa8b070052025a031c32918320f0a004c0091291016e27b87af13d1015665989311ac100260318009127a015449f805b0d62188447c80450a02200458f8b9f097622cc11e84d280c7055c02dc03f1281002649d800900b62b1c031804f128901fe074831a80c72d74004c0630012120c4a14009928601fc4a280451276018c02d8049053a016401c8b491132385c2128ca10eaa250402a893f11f2055c05b86e10aa205ac2ab8a230f5a1ea426584a30b1e18e4690800908fe085c4a3407f80aa01144a081290899018e02d80451276073402a893f1282188400f86af0d2d016e02d803f1281016e0228055127e033c45988b11216244402a893f0c421abc47c858d051e223c56685a9062a1b94087884080ab01144a0815700c6015402d85a90135016e03f80a312860a74507405580fe028c02a8943053a283a02ac09500aa24ec031804500b622044a1829d1c26028202dc05b053a250a02dc09f00b601144a085a9012a1d5402a893b00c6206405580551276356c4a140ab911e3414251882d01421a8c4a182530159027e68d809f00aa24ec6ad8942813f02544988cb31696016c59c849f1c16190c2f9809f193a018c02a8cdb12761f1c0228bc31a56012c5368b8303261ddc24883c309c2142c12584170d362a0465d825b17d62f5c4eb81d88143206444784a310c6341437c88f5128216a43aa8937067a200c2b4894f0aa22a2c07a407f928624ec022894100fe16a444783f1012a1d5402a806310320f941cf8b490a0e200c212841d015a253c5998235188901fe0508055127601fc4a18049095501fe49e8801008a250404a804f016e1d540318157015601144a0815700c602544328863009e02dc3aa807e815720642a884a30f5a221403fc941127a1c2403f8551141a1ea435b8c4912161152050c88f031e0fc402d809500aa018c40c8045128202ac1fb8113009e041c07e80b711a6141c4318943053a028449e80b1032a1aa435880af15321972057c709020e1d5419c880300fe154455d80af04a502c60228941014202540278157127a23d437c880110660602055c0950eaa015449d8045128216a405584c3188a02b44a140af8d461ada050c0950eaa015449d806310322d24121839f083a200c37c84cb0c7e0282055c93b008a2504359893d0d5e063c02a8943053a0f7c1f58b49073e0d2420e837101563152056c39f10062cf2055c063103202aa053c0f1025a163c2d48be880b7016c0228941014e250c0518cc6814f16a4022894100c6055c04d405b9276016c05380ad02ee208a056c063103203c4055c58f1665029e15780631032164c078858f1665016e02d80a380aa24ec21083951285016e49d807b00aa250c1aa805b1691027e49d805505f62d244a1409b927a1acc447881911ea1bbc37d4095928a0bec49d80551692250a047c2af135101563b3807102f201144a089151276018c0ab81b7013e25141a882fb088a01dc66186dd0c5616a44a280770d0e025402a406380c624f402289410d66023c4a3815702f211042d4831f08fd02466e487a0811f023c031893d11ea251c1bf893b008a25044a1804b02920f9414e83550eaa110414488c304ca11cc0018c4b11da28644488c74811f01142d4894080ff16bc2d882c080c7251c0bc893b1286012c0a4875500fe05243aa89471276012c0bc87f300c501fe1cf880300c501ee183817680e735545b04071809624ea037c94306aa19e201cc93b001a004c70b402d805a24f2003c007007201cc49f816d128e1f1c1058015189e250c071804517862ce424f8b83093a1dec27089811a3605e440a8b990df21fcc695829d196601ec3a8804f1262318c0388007007201cc49f816d128e01ec3ad89310ea232cc00a81791672127c5c1849d0ef62e643f98d2b1286353c14e83850716) (ReplayFast.packedGroup 6 0x11401f8067128e03644a28005128211dc2c884f710021be433884cd0072156c3d340d78d6601fa067c067128e24ec15380d680ff1fa46a940679286019c01f888f0df224ec4a1805901b225140038005008a25046ad893d002e1d4c177898a80cf00040bc8a6d127d005e447893d10021acc25f84cd18361c6c37d40079276001c02289410b5224ec03f800501c224ec03f8005008a250400b8acb097e037a00bc93b008a25040028015022e2b6c03382fb193a007406e8943053a23b44a3886b1a3601c440a8bc317062ce424f849d1c1629f427081970be62d2c659802314d20f2c6cf81d5131e09dc06786af173234ac00b81f31502028c65d8d6515720aca067ccb3003a008c534806705f632740228bc300e22e0c00a8b39093e12747058a7d09c2065c0ea898f04ee2d2c6cf893b1282001408b8adb01ba250c14e88ed128e21ac68d88150b5217cc03f814517320f0c6958017157207cc62784e315020ca406740e1927e1abc0a240df8b521acc3ce8db080cf250c0228941127600540bc8067000a1e7c08b40dd81ba224449d807f0ea200140228941009e0fe41fe85a905b60b5c08b820911fe23f449f817900f6037c67180c10d66031206fc93b00660e341c583c50345037602289411276001c2d4807f000a03740bc80011285037649f86af0289036e65d80a281b3252405bc0451282250c4c1803f111e0a7422282fb016e00fc2d4893b031629b447e820f128d02de49f8179012a01840008dbd128e0e1405b86ef022d035e4a183e50cf9035666d864f0d32096c4eb809f0d8a33dc5f58cb31501034e68e826d057a034c04f40b3911e02ca068c1a9132206ca05ec593017a11ba024cd2b128e346c3e38048819f247405140cd927e2e6426a40c790061fdc5ad407f928a01dc22282fb06a201fa062c79d1a25030e0bc83b8817f089c10a8da08093275c02440b19276069405840bd92d624ea058c93b05f6111404780508093135c04f403f9276001c4a1829d06aa0cec49d8007009224f401f82fb0612251406c893f02f2013c0004049927601245a48d5b0162000205dc1270242048a054c4ab127502660548098813f02a404f406980d22512044c089127d02e66e3893a80cb04ac03240b7904a24ea000c001127501ee03d893a80db2d7449d400982f200246a3403f841624ea01cc12b026e04a459b893f02f216d43598525007206ec4a1888f12762524000803f0ea2241201fcd5b0df500e64a480391282011201cc03f007224ec4a1888f097604dc094812b0a4a1acc2da8a73147a1594427884910a601b42dc8c6080db0a741aa84bb100207fa01fc039111e302449f812b025233d4116822f127623fc4a1804502f2250402980010d6629cc4a387290e4a1c7470985b310921eac64b40398072250401f4039929212ec44785b50d66233c01c8751043500e64a1893b06aa04ac09b8129166e24fc0bc80010df2200458280b7128e12ec44785b50d66233c2b2852508f2356c01c86fb00da226436f8867189635e43ac871d132a13640ff85b918d102de25d888f0b6a1acc467812b026e04a459b893f04361d6405240b3896e0912054c0a9090d02c60c28592815b23f42ff40ab861202ac02785a90d5e0d5414e80ad0502007c66e893d0a02148429288fd0b1a15ec66886890fd236dc2ff8c3906ba344c4268a82815b01142d486af0d2e1a54225869f015902be68d80a2815b0a741aa80ad01560c2447e804f0b521abc55e804f0b521abc0c48c4514e902b640187cf067902ae4a282fa8097012c49d40a980120832000c0090001019e0048066814f00240c6406b801201aa003c009000d021e0048086814b00240b640a3801202e2050c0090869027e00482368133002411140978012029204ac0091a4d0206004842a80fb00245284075801210ca030c009085d014e00487fe80a300245f940418012281a01ac0090e0100ce004842c80230df44a086b101860bac325400180ea24fc022894100ce000401c8e110096016437c807d002200cc44c85310082104c01a403380ce01d449f80590df201f4008829d02660fbc1e84011927a0fbc1aa829d008a2504000803900960884708850f111e12fc39a88cb006a018422080111132029c0404011802200cc137805100a609d2040c29d0b2901f61aa829d008a2504000807d169101d6022894100ce000401c829d06aa01d449e8b4900fb08146a5811480eb25ec06c894506122944047889880cf0a741aa806700ea001c19d407580b22ce424f8e0b0096019c0c68d1b128e353c5c18c4f053a0d540228bc3128234ac37c888f14da24fc5cc881514c2324403a8385015214c413d86c30dea0da41b88dc7006201f42228dbd086a01dc59282b50b120f7c5ce82bb18be106a03ecc631552251c3e38cb31672127c24e8e0b14fa13843338d1b128a327412c89310ea209dc05c8cbb1aca07ac63c808101362b2a03acc4f18c601145e18b39093e382c5368b9914c224fc40a8c9115521f1c44786f91a5632cc24e8a7d09c2199c5a58a51084e251464e88ff126202641bb8b2504ee336c54085830ea202e454582fc80cf012c6a7829d06aa01144a0830905f6251402c807d08820f941bf8cd700ea23b42168a2d1122046c47f86f9101e1e9454580830f562abc18a898b032a1abc49e893f00ce)) (q (ReplayFast.packedGroup 6 0x1c64e8179000a03040658017000e17cc0388b83008a2f0c14583c3189e0ca200bca6d16890046125856319762a0414480ae801f164c0284009808a2f0c0388b83002a2ce424f849d001a25044a2804f1c1629f427081970be62d2c3a88931193a001c49d801f054e32cc2d68943189e260413b80211a360024007841300222b2c0ea8d9f07622a04284801711fa02ac31b8970801f00844a387c71a3625144988c9d196601c45c180151672127c24e8045178600344a0804f1c16065c53e84e1189e260413b89430be62d2c2d6893b0f3e34ac49e8ac9001d005e5c1804517860f0c194815b0091004668d89471672127c705894500e22e0c6598bc30022033469587c7128a24c464e807117062ce424f849d1786382c0cb8a7d09c2260413b85f307622a040518cbb0326018a008c7f712821acc3a8858d11fa00440178c8c8027127c24e8e0b032e29f4270898104ee17cc5a5800f83aa367c1d880631502036a004c021128e01c449d89431a9e0d544a28751000e05e4153800d000a005c009800f071a022c0288009006616fc19a88ff08ba078c0df887703d200b40018187018e00dc3ce8aa304d60aec50a82dc802f01c40038021128e24ec4a18355001a01144a08945009e05e400a82a70b5a001400b802100e224ec4a18d4f06aa00340228941128a013c0038179002a0a9c002845d08b600c400388ff0042251c038893b128a1d440bc8005003215d424b88770df2000c5528b1680330034012893b12860d5401c80190036061c398889280732514038893b1286353c015800d004e0094003845b08ba23fc01083550ea201144a0804f02f20a9c0028039000e11744a3893b1a9e05e420c833507b237bc1ef8087111e019201cc79f017624f4512879d04360874240805c8063164c0a5806100a205341c5806b04e602ec10e826f0821005e0198081070a0e2c1e483250bd2009415d8d2d05ca09bc43b82750b7e042c084808d137605143ad8975002d00ae00680271276001c22e88ff0ea201144a0804f02f216b444883f9079a018419a80870f3a17ec10d402180e224ec4a18d4f06aa001c0bc82a7001a00141bf844100a6029403a82330e5a0f9422e803b01860f642c9821d00de0094080400d807e00c449d800d002a14c44a1400d800e05e402180451786008405b894500962e0c5a584cf1672127c7058a7d09c2002c4a085a906fe0e2c1c68385193a32cc003805f007200841c280b7128a0dfc02f8045128216a4018838d1276003402d84470bd2250c1aa802b0632021449e880301ad016e003802112760e1405b894506fe017c0228941006205e404088ff12860d540158085127a016c10d4039817202f449e8ac901061acc3f481d50b2200e402b40438002250a018c00702f200841c6893b06fe251c1c280b7128a0014022894106120c1c1928413104600fc4a1804b06aa00040158031008624f443b86b31002125c2d4805f0fd201fc2c886df0de2219c244892b18c20aea010c007004205e400089428083034c3e3827f013e1b146958d72804719c460885fb1a91008601182a70fd624ec1fe802107f2001c49e836d1286353c16d8086804705e40034021854e1fac60b83d1016e00840258945193a22442008023128e2d2c5c1800b008a25046598bc300ca019c2d486b309861fa45a584cf0ef629f44808dbf11fa12a4020850c80cf138402b806716720fbc4a14067893e382c4a085a90d66130c3f48bc3019a07544808dbf11fa01042544057926212844c7827700ad01964a28045128216a435984c30fd216444a387f704061d443ce80c515461b7c47f88ef0066111c6cd81110fc61f8442785e480af346c4988cdb04b601245f58a81189e0ec2020c5411591008e02289410d6616a43388cb50fd21212010c179000d007649d82250f01001e49f88fd127e16340118021003a001c1538045128224ec2d480410a02277404985110c8e015c49f858d008a25042d4809300ca204437b881b0f5e2162032c93f0b1a01144a085a90126019428086af0e0a306c25c8abf06de164401c85a119960d6c034885480af251c1bf8441196a029c66881e7035a03f42c984790e0a20042ff4041927e001c00e8021008a250449e82a706da19842d4858d0d5e0104022801d000e25042d4893f0d5e0b22020c02f098d00e63a887728047008400382a7008a250449f86af05f601b449e85011a2a0d4c47e80650ab602b40444021816e251200ec007054e24fc0228941003a001c022804f128100764a282fb00da24f42808d15003a176401088fd05d6015a010c2fb008a250449d808f0162010447f8510803b01144a0893b118e29ba003c0d9128a01144a0893f0d5e24ec01f888f128600040bd85a90df224fc47e805913e22a1c54b89c70f1e0c245a44005816601145e180cf00962e0c01f8b4b099e019c4a3837f01d62ce424f8e0b14fa13846318039159607546e58d9f03c217cc00e80210a663474003802314d20f2c0028d2b01aa033c0bc80011285035649f8b971522252c67680d4816701145e180cf00962e0c01f8b4b099e019c4a3837f01d62ce424f8e0b14fa13846318039159607546e58d9f03c217cc00e80210a663474003802314d20f2c4a080b3078634ac06a4039808a00fc4a085a90d6600e425f804512821acc24540398fd2) (ReplayFast.packedGroup 5 0x1b1404c4019927a02740604017893e2d4c5e185170919002e5a5800b0ce223f4066805680230044153800d011624ec2c98025002e0e8c1d38d2c802f01145e18b830012003c5a584cf001a326c59c849f0be62d4c53e84e100160a9c00381790162251464e8cb30a2e123402b4015800e24ec1948c4d00b2117a008c009054e00345c1800702f202c4052814f008a2f0c004800f1696133c5358ac90a1a29f4270800b193a25146598b3903aa015a007c2a7000e01144a0804f128a05e40584009854e00342d68007008a250449d807102f200241a882fb006a111403b806d00fa028422e838d07160f2400e80bb056a04940078011028207dc05e806b0106089c49e87f7144a231c2e981528023003c083800700e205e449d800906a2003403e83c9003a01dc17d803508ba111405082a7071a0e2c05d82b5024a01b449e87f7070a02544a38dbd002a007c2d6804512821acc3f48a25007a009402880bd00d6020c1138b7b118e054c3ea85cd0ba202445c3400f92760024038800702f201f4036893d0fee0e1404a89471b7a11140028045128206ac2df887700061be459787d500e500260038071001a16b402289411276251402787510012111c00886b30fee1fa43ce802b005200844a28931196632740228bc300e22e0c00a8b39093e12740068941009e382c53e84e1001e2b240ea8b4b1b3e002422385f3002200ac014824b150216b423c88e300320f0c35987e90f3a065c4c782770f6a34ac00b8d1b014632ec6278328804316fc010801b00a6026c6bc402b800e05e40108033064a0202010c0450f3a00342d689410d661fa43fb8751097e36b2007c009088e001c0388179001a001449d807b06da003c0038071128a00443ce8015001a01144a0804f0b5a1acc3f487f70012111c59c849f1c161d445c18bc3127611e401488e3003203340108945008a2504027801516722d2c28b8945126232746598045178601c45c180151672127c24e800d1282013c7058a7d09c2065c4c78277002e346c00885ad0d661fa43ce87b51a5617cc1258a81014632ec6278062804316fc00d821b1af219c404d400f8172003c019808b0b7e21dc0dc874c8037071c2ba817280331e743fb89410d661d4447e88371a5e33441758901016a20d200bc007128a00340048029088e0a9c49d837f00a60d641d1802b07b1004603880070012111c695804517862e0c00a8b39093e12740068941128a013c7058a7d09c2065c4988c9d02f224ec6598005127a2b2c58b807b06da075443b898f0b7e09dc045800f0052009c3e380c10022005459c8b4b1596367c0228bc300e22e0c0ea893b127a))) (q (q (ReplayFast.packedGroup 4 0xbec00685ad0012003c35987e900962e0c64e89451672127c5a585f316a600441538007178624ec50a800b088219c42df801b10a9002e00e8413001617ec0268575114a007a005cb4b124629f42708cb30016215200fc4b917a500760228bc300262ce424f8009001e2d2c2f98b531246250400c830905f600342d686b30fd2012c5c18a7d09c2001c64e8945002232cc49d85bf0036002c42a401980120a9c003893b0032023c0d28899088a018200cc007014a251464e8009001e2d2c0098b39093e17cc5a98643008a2f0c4918a6b1592367c0fe84e11966012c5c1848d00ad004e0068009027604d405489428023012c00482a7000e05e4058894512623274006808b001e2d2c66d8cb3000a01145e1893b1706133c00889471a3a0dfc338844100a6029465a81051a56164c59c80270be6127c5a9819714fa1384009849f001e2d2c2f98b531706001c0bc82a7000a01145e1893b019a075404b81d1159233741b6809d0191004e4c7827704b6006400380a51a560dfc0bc8009054e02c44a28cb50ce224c464e800f196600342d6804517862504401836d065e24f456486b3153a1fa401187b5112223b4626801280330cf41cf8c4d07622a045f58cf7057a00640048945001e00342d6804512821acc00e87e91a6e34e443a8c4a803b) (ReplayFast.packedGroup 3 0x542c8888f18e9005e1b680468017002449d801f00320bec4a2830900260044004800f001a16b400380451786250449d86b30fd2012c5c188150016148400b8ced095a2e6447e84fb0c3e139442a8079017e006c068401780320bec64e8945126232cc0228bc300262ce424f8009001e2d2c2f98b531246012c5c18a7d09c2065c00b898f04ee336c00e84411a36096c1258a8117d6010402a8c4f0651007e49e8d5b1285007600c82fb128a0114004800f12820c2400685ad0d6600740ce81bb100201fa005c0450012003c4a0801906120bec00685ad0d662514005819d0376200403f400b808a250400980190612)) (q (ReplayFast.packedGroup 2 0x1c00181790002250a001c00b128e1104025800b1a3a251c00c82fb128a24c464e83090012003c5a580131672127c2f98b531246004466d8cb3001a16b40038005008a2f0c4a0893b170616fc029819714fa21dc0e081b9037e13840018b17019a263c13b825b002e2b246cf83c304962a045f580d300aa) (ReplayFast.packedGroup 0 0x1292))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480008090000000a0001000000004080040084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480008090000000a0001000000004080040084000000020000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480008090000000a0001000000004080040084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 102, 115, 122, 156, 173, 175, 204, 207, 215, 231, 234] 0x480008090000000a0001000000004080040084000000020000004000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
