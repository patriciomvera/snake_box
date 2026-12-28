import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a6ed2a4)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xb215422815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c6584b)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x10e18d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2984b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc53837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c48851)) (.fork (leaf 0xde1a433863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10317b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e891) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1762dc59893)) (.fork (leaf 0xee1642b847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c71863)) (.fork (leaf 0xf61d439833) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1a432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a224446889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21742a84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e43b869) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21842c855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439835) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x2023f478881)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xce19431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15224444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1816fb2a8)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0xea19431845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b3)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3a472865)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2744a893) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfa1d42a835) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17def42a6)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa15422815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x10616f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219431825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1cc33857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f81f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xe21b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1578fe)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439833) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc35863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722d454839)) (.fork (leaf 0x1b21e42c855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda13425845) (leaf 0x5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0xd619431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x10d1a7) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1762d459833)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ca19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1161ed)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2844e88d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61cc31833) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c234467891)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462895)) (.fork (leaf 0xd219c32829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5d03a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x153876)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1aa1642a815) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1a432863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19e2444788b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2981b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc39857) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10e1d1)) (.fork (leaf 0xee1bc34867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x10817b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x1762dc59833)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x109147) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a4728c9)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1c619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15226444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6785f)) (.fork (leaf 0x1da1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15587a)) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021c434851) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11018f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec5683d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4781f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1b635469853)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x14622c41803) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c678cb)) (.fork (leaf 0xd619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x154878)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0x10a16f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6384f)) (.fork (leaf 0xda19431845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xb215c2a819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xda1ac3284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c17827)) (.fork (leaf 0x15629451883) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x18c7112ae)) (leaf 0x1e62ec59893)) (.fork (leaf 0xee15c29847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc39833) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea19422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101bf)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61bc3582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b61742d853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1d432855) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7)) (.fork (leaf 0x1ba2744681d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xe619431843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15623445883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21bc2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe1642b817) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1b434865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x106a0b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744681d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2bf)) (leaf 0x16e2cc53897)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc29833) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x128820))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6704e)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d636c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17aeee2a4)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1642a845) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6588f)) (.fork (leaf 0x107163) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1141f5)) (.fork (leaf 0x10f18d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ce1a433863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x104a07) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c23817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a228448889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c54869)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x2023f470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xce19431823) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x181efc2a8)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c437831) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xea19431825) (leaf 0x12681c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10d18f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4781f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635469893)) (.fork (leaf 0xee1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722844c889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x10c15f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x12622c41803) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b5)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0xea1942a835) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1de1bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e6f52a6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1d42a815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4758e5)) (.fork (leaf 0xee1cc33837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642b855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18bf102ae)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61dc39863) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d436865) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d42a835) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x398370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x85)) (.fork (leaf 0x17a2744681d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a232462889)) (.fork (leaf 0xd619431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1101a7) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0xee1d439833) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10218428821) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bd)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39863) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61ac2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d633c6584b)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1538f6)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1742a815) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xd219431845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0xf616c2581b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d21e434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f81f) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61cc29833) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x10e1c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10a17b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xee1642b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1a432845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1a625449883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba1542681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x10914b) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1101c7)) (.fork (leaf 0xe61ac32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19226444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1558fa)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xca18c22825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11318f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10e1ed)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b849) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429843) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2b9)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239462865)) (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0xfe1ec3585b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d84b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5b036)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1548f8)) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437869) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b817) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021fc3b86f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1151dd)) (.fork (leaf 0xda1ac3282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18ff1862e)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xc217c2d857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1b61742d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d432835) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61d439863) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1a432845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e43b875) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642a819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61ec39853) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x73066)) (.fork (leaf 0x1be2844f897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023846e8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8e5be85f9076106660cc9012873f0664808439993e2131c5be4397961a2c145c6439592ca0dba1c8c7550f390e3e59a8b0d114a2d721c6c7f9167e2a121c5cb4313690dee2098be708290dd65ba85f906490dce7db857b1f710dc67fe86751ffd06668068199201d0dbe416882b02c90d864b1836086db2cc45ae436990f230d443f43678ee22dc21b2c7f915090d8e5bf8a1504750d864b08164842308445ba434d93c626ca101c20316fd0ce65838b0f17190cde46c8924866b14e45f3853a866715ac5f6856c866325940b2432f876a2df2196c343067a058a195cb75031e17c40ff42ed869e0bb2194caf715b50c9e226844902d10c961058b74864724a461c892c863b2bdc57c840e8617287450f816486132df447d8aa312490bd63ba8b7085e727044de8b8c85e31de45b842ed868e058a175cbdd106d0ba64958b7c85cf0f8c1ef816285cb2dc425382e381160402170c3bb078205a216fd02f207d08061008e7685bb080473a42db840239ca16cc2011ce10b561008e6e833f067c6c542cf833e3622165c19f1b0d0b260cf8d84857b067c6c141a7834e35f2150c1a71af50a7e0d38d788507069c6bb4281834e35d20d5c1ab1abd09f60d58d5c84f706ac6ad427583563562139c1ab1aad098e0058d4e839f073c67e4261839e33ea12ec1cf19f1096e0e78cf6835306a466e41c18382333212cc1c11995071e0e38cbe834b071c65e41a1995e06840d28ca084af068464e425596d62312129cb6f0e2109065b7870e847f2dac37f423d936230f44da423b96fe2c4c11cc8e1148908de5b980ad0467131408f422d92ba276c4d7422b87da058a114cb7d0bde0c6c1d640838106058a111c17f0e6a254c394412382462dca102ce891d16080e471831d16f9080673580011cd907fe1038b7483fb2dcc08f802d024907ce5518b7503df015c5be41dd944628940b241c9967a29f202ecb7b06fe01741c341ad99aa026466b40b181622dda0d5cd53030235520d3cd711ae606465ba819116ed068e6b08bc71ac5067e6bf81931b01067669f8d3d1a262efc68a400b9a02002c0e681cf1a7206746768cfd1a1a002c0e781a91a72067469d8d211a46344c68a8d0919f60774675419d9a5634a46718bb919c9002e0f781f3039e33fc0e68cf1039233840e08cd3035a067c0d181a703560674005903d2076318a005c00b18e106760ce8c7e835706ac64441a7834e325a0d1c1a3194d067e0cf8cb6835b06b466241f39a0234420f7c1cf039a06a46928d271a2634546808d0d19fa33bc0eeccdd19aa2ec466b41a18342322c0b68c8c8343068464741cf99e6062c67a41cd8352072466f41a9839a073c0d481a5034232c46598cab193e328464d8c8f022232320e7c1c7198107360e08cce839307240e381ad198507260e08cd0838f32e40018cba8383331c0bf8cc8835b067c0d48cb4833f068c0cf8ca48347069c0d18c94834f06ac0d38c86835706ac0d6903b207231820d6c00b18dd06ae0ce8c7c8353067c0d28ca2833f068c0cf8c928347069c0d18c84834f069c0d49039206e317a0d4c00b18d9069e0ce8c7a834b067c0d08c90833f068c0cf8c828347068c0d29037206a31720d2c00b18d5068e0ce8c788343067c64081a1034640cc8188c588347002c63341a1833a31d20cfc19f034240d48198c5a8343002c634419f98ee06765b68c7280172da463240098012305c005419b8012305400541998012304c00541978012304400541958012300c005400780122f840054005800a2e740034193800a2e6c003418b800a2e640034003800a2e5c003400180022e54001418180022e4c001417f80022e44001416d80022e3c001416b96de2dac5c4416996da2da45c3416596d62dbc5c2416396d22db45c1416180162d94004415f80162d8c004415d80162d7c004415b96b6002a0accb550015055e591800a82ab2ad40054153955e002a0a8c9ff0015050e4fd800a828323b4003413391d2001a098c8b7000504be459800282571fb4003411d8f9a000a08dc751000d046638d8006822f1c6400341158de2000a089c6ef000504463758002821f001c3708004821b001c36f80048217000c36e800081fb000c36d800081f7000c36c800081f3000c36b800081eb000c36a800081df000c369800081db185400440eb8c1e0022073c4d90011038619c800481bf0cdc00240dd866a001206dc33100090366197800481af0cb400240c986560012062c3290009030e193800481830bb400040bf85d6000205ec2e9000102ee172800081730b8c00040b7835a001205ac1ab000902ce0d48004815f068c002409f8342001204ec19f0009025e0ce80048107058c000407f82c2000203ec0c5000901ee061800480f303040024077817e001203ac0bb000901ce05b800480df02d4002406d81660012035c07d000101a603d800080cf01e4000406580ee0002031c06f00090186036800480bf01ac002405d80d20012019c067000900c60328004805f0184002402d80be0012015c05d000900a60198000804f00c4000402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x241b645ab82fe1ca21c8c39116e50e3e004838e86a30d241a08351045a2df22d3c43f17da110225ec5f5001212f435b86d08b4b110c5db843c8b472dc43b98c1d05e1066e24d819b0ba21ac436541af832615e40c2821502ee06ba2cbc1e3178607921b4c36916f1031e0c580c68acb15945bf4593800222e22c8ca4716fd162e5278b7e8b1329245bf4587948a2dfa2c2c92516f9160e0cd86ca8b031dc45b8457f8ee62dc22bec87b16f115c643b8b788adf06445b787e685df00041774195832a2802191c32316f915b64978b7c8ad7249c5be45698302059a1bfc17f010103fe07f8b70820304045b8410382062dc2083c10716e10df61bf8b7a806b05b401a420d841a2dd219dc37d16f50016002833a8ac7159c5bf45618ade2dfa2afc56d16fd15762b58b7e8ab7064c0d7420984122dd2038c00300e115660c087d285130a245bb428b85162dda143c28716ed0a361468b76875f0ebc5be4387870e2dea1c2c38516f50e061c08b7a8aaf066c5ab43b7876e2df21d6c3ad16f9154e5708b808aa32b645c0454f95c62e022a5cadf1701152656d8b80824304845b9411f823e2dca2a3c79d16e515160bf87288a831e645b9453b8f3e2dca29cc87f16f114de3cd8b728a6321e45bc427b90ea2de212ec0090da1071e13d825d1a8e352469f8d3d033a14c412e8d47033a34f469f8d490f5a34ac6978d191a02071a298cb71026a34a46978d191a02071a12ec25d0a6214dc12e8d01038e346c681825b096a06b412c81a509ae095c64c8ba3193514de12e8d151a3234040e345319a26346468081c68a5f2de444883fe8a5b270c11e435b86aa0d6c0b1452b96fe1a545bf818f035514a606a80d302c5149e5ba8183042a0842292cb7305a2014408f441987aa0c9c20c452389d6058a092c12516e50ec65be83ad07620c3c290c06102d1135e26b8cac86e30dc4801451f86e2400212ec25d1a6906b60d68cd8896b12d4673451d95362a1228dcb7b0086018c1c0451996ee02b416882848a2b2df454e8a8702aa0ba218fcb7d063e17fc228451384da2f24138450f9fba2a947ef450d9dbe0f0c770420b82fe0f8c105450b9e5a2644797450385ae13243cb81208a03277c5b944ff83fa05a227ecb7b06fe03641c044fb9ca20b5c72744f99c46381c6ff438387062dea27bcb7102022ef407f44f196f60e1c5d0838289df0c0c207405980b21c2c5b944ed9522127a273c32709cb0f5424a8416841f083c5ba44df85e626d226dc3030ce614d2084c2ff0aee14e2082cb7102122e8408244d98d2a0a12239c7f50ff605921d9cb4f0e010b5e5bc83b305ae2dd21d9c8a716e5098e1d98b7c839b1ff43ff8164835717fc23941a982da1bd20d3c953129e0592094cb7302462edc09441a38896111c5c5419f9366310c4d7400b834613640cf81a7038235bc0d5800b1a0206a46848263033a3472005c263033a07346908d370016354226cc4cd1b31068e6d58da909b2068c6cd44d9838235ac15082cf04fb13346cb41c184fa136412e8d370382073469144d99a9a09746998d291a56352c69f8bc11a7909760e08d1f1a02071e0d08d04838306840d48d0a8343097426c84db0382071c26b81a089b706b466d44d9896a33a226bc4d909ae2dcc654870b195513665be8b751956016c65444d79952016465540079cba001c72f44d59d2e001474c44d39d4a240475344d189a22dcc7b484c91ecd13467b383991ed1133e7e984231fa9098680f819b2041073e8138009205107360d48d0f039e12d40e68cec8353098426781ad0351133e25a8cea899b36345bc88011b1d0816745820516fe0c8474444cb852e024c1364285850a2dda263c33102ca23c44d744c1830a085410742b79c260adc70a44b599c602c467244b19db23bb47778edf1dc23b4c5fc8ec884170234040420787ae0bdc20b409796ea081c04b820a895f05ac256c18b02d112ae18a835505dd128e000834505f20bba24fca85187e29fa249c6f90de912261e983cb02d1121e5bd85e500b9120e5bb809d08fb02940b4447b97022b646228ae084570fa4115428f851e2dda23bc06d00e609aa119cb811626285456c40c98872032421f41f396e62a8c0f9823316f911ce18d856482372dcc3cd811b08e31e9c0b5446d845e08c40b1446b95e6281457144698eee2dc2232cbb304dd118e0da846182ea08540f3445d852a05d4138445b8462020222cc8f311f2059202cc05916e9115e2e784e90a6911562bb857902d111465be83b3076e2ea41cc8b7282372dcc3cd811b0f31113e1708380886f0a54146409d850a0a2c04e8435852e05a2218c891112a2dc42538095020110be1638876884f3edc52d8fb8884b09ac5d6826e884717845bd433582ee0cd220fcb7f062615dc20dc56f179a15a2205c9d313c22e32204c7c70f922e32201cb7516fa0e8c2fc8375075a081c062809702d10cc64b3833087ff2de43f9882b10ed0ff6802869b200d0fde4b389b087eb224443b43f38ce6103a1f8cbcb04190fbe1d88b7c87d7371c6ee43e79c260a6c70a43978f521eac1cb43e593c626ea093c12716e50f865ba8211179a0c921ecc7d90fa50f467f381971fd10f3e796844f1e5d0f267db8fb914c2298c0b543c595ba30d457143b59e063c521d5cf75032a3dda1cfd009073d0e9e5bc8b4310f5)) (q (ReplayFast.packedGroup 6 0x53e2ba8572829334fc69e8149029e05a236fcf251e7519ee02a867a8dbb2a345498b8c8db711cc53f46d991c22a8c2b646d79fba18047ef46d58ba213440cc85d704fa0e7c16745738ae62e2a368c6d116fd1b4e6f88e068da315cc2f5855e8d9f1cc42a246cd96e61e943a185468d971d242a246c985f2058a363c5190d861b160c885868d872ddc34a818f0a311b0649f893b1719033e06780d102c51afe46085b08d7b2dec2ea804506f91aee1448bcb05151ae60f18bc503d11ad61808449082d1ace27e865503c509ee13d8c270af91abe5bb829503061a2a356c1b902c51aae05880ad0a811aa645e88cd0b25033625d80cd091d1a9e3fb87f302c91a9627184e102c51a860b1846d0d411a8e5138b808ccb2dc4067866488d70fb4067846a8d4305bc0d885688d3f0e045f283848d3b2ddc14b80a505111946294865087b31fcc1ec4685940e1a1234bc2c51715089634d8550843f087c11283268d230b5c2be468f8432010c2cb468d97661052345cb77051a2eec14743f196ea0fc419246758cea1522344c7f915222a22343c34901a2191a342c8bf0b61148e27485228d070b341698b8a8bcb05ec2ef830309b63014299425596f60c1454a82550bca2a6233fc89f110a0da233ec2f705dd19ee01c80d1036600d233cc31905dd199e0bb81e68ccb2dc415f80890201198e5bd803d0c9d198617d82ee8cbf0b5c13d465d842a0864193465b831215a232cc5df02f6195e0ef8bd103c1195610a821902d1194e04a840e8ca312ec247464f96f60c0c2ef837c8837106c5bf446b81560224235464d808608640f244ed8ff213b2325c2bf02de0782324cb8115e6282c2a44647807606fc01a464586ba0d7c0b146439422284c0b2464191b2164a31fcb3d11fe26ba31ec4a916f504c609781310b0d18ee1e78f3a8c733e547d442d99f123d7416c46379e663d1a31ac2831e4518ce7848f228c633c2478e462f9dca3bea316ceb91d9d134e75c8ed485ab0b54269462b9c3238ba2e5ce191c69133e2678e028b9337b470145c59bda3822266c4cd1bb909ce1398db88b7f367c6dc45bd84e636ca27dcd9f1b65135614185cb1e3d0a0e14185c91e150a0e12c85c51df9096610284fb1dcd081600384d51da1001e10282590506001c7404205840a3aea12cc5bb04b216fc72345bb8b6616f471845b389ae16ec70d44d7899e16cc70244cf899e135c6f744cf899a133c6ef44cd857a13346e442bd84e60af46da4273850209cc6d04629838a27ca257c3d3126e25041e584ae8bcb27dc46544c9955a1c5a1e8cb510e290b7e5a78944834306842f241ad834234bc0d684c91a890a060d0828105be34c21b8c3d106e117661e885d88ba317442ec46279f6a3f12312cfb31f89188e7da8fc28c433ecc7e1461f9f223e8a30ecf911f41186e7a982dc8c333ca47a046179e563cfa30acf291e7d184e7818f168c233b6c778460f9dba3bc2306cedd1de5182e1658ec4840338ec10046099c7a0802303ce0f1c4917ee7088e268beb37946fc400b801637522f9c00b1ba517966978280834317940d08d068bcb340c68d41cfa02e073a167d015039d0a8680b901a84fb405480d41c1838236f212bc1c11b75002e0e0800b1b7d071e12b8da28383179413e82cf0542071c0e08d6c8bcb095c6d345e184ae36920e7d019039d0666805819886e33fec1b845d99ff20dc228fcff70a3d175e7fa851e87a33f441e845d19f9e0f4225acfcd096913467e584b487333f241cc42dd9eca0b7216dcf6305b50eae7b083ab09a23dba1d5c3ab1ef9172e78385c99df2171677184fb9d9a13561028eb685973a1c16542c99d0a0b2214fce83053d134e73f8282840b001c26984d51cfa081474644d589aa3a6a269c4d31d510806726820084eb392c13a425b9c92096a16ace4504b1001e2df82d5000e390c27d8e52800f001c73045bf9c5a16f670b85bb9c0216ce6f584d79bb6133e6e284cd9b620af61398d9c8503350c0d642738992133415e82811aca350413944cd899a3642264cd2d05bf340c68b41a599360692130cc990349073e16f81cf04c240920e7c1cf20590b7e16f84c904c2408a264c1cf20550f461e88fe5099e3f6a1e8c3d11fdd12d625a8fe3099e3f6225ac3d11fd90e661cc8fe1099e3f5a1ccc3d11fd50b7616e84d11ee50b761d58f8085b70b6c2688f7085b70eac7bf42d985b213447b642d987563dea165c2cb05b2081474a42d989aa3a8a165c4d31d610b2616482cb040a3a4a165c4d51d410b262698eae853f0a7c16482051d210b2626a8e9e853f134c756428385060a7c1028e8e853f135474e428389a63aaa100c201050613ec72d4283800e39a213ac2dd04ea13ec72c4275800e399a12dc2db04b613ec72b425b800e399212cc2d904b213ec72a4259800e398a12bc2570596071c6b4829e84af13346ca41ad835a0b2414182751acd06b62668d92834b096c25a81ad04b2069412b84d6808f1bf40238b70838b0e642648b728387070c5bd81c50166113a249c47308b205943848492813b02745bb445b82fe029c22d4167830206f40c481668b63000447888db117112ae00084aa8b5f2de45a1887488cb0a540ba846508b916b60b6849287b306041ec408182fe02ac040446b82fe116a19ac579066910de2358b8086db2ddc0c184368013) (q (ReplayFast.packedGroup 6 0x1a164a786848b7f0b542df4821938626d240fc8ff11fa059240ecb130a9d206e57b854a9033205c2a4481182f6099a407cf4f05b5041e5b8803b020d2036023837c901728545c048078e520e1a11dca15154608ea093c7330b5504965b98125174e049a402c5e10c39200675a8ebc8ff7109c5bf405980b22dd2036c06d00e609b2082cb71011e0412344ca0315461a223fbcf370feb1d5c7a583aa8d77007c00b8b77086a028435d47f382721eb45b947f18d762dda3f7c07700fa09b23f6c07500f209b23efcb7105ea306423445038fbe140a206c63d138610341818b7a8293007c00e8d3f1a7a052409c8b710e6a2dca3f5c8f513c626ba3eec0750fb91f9e47a89ae8fcb0dcc1e48b7e8c6f3b7c5fc8ee085b318dc16c47e391fa07323f0c4271f563e4c7cc47df80ae2dd23eec07904d51f6e5a68b788fb31ff450c8a7c8f7f278c4e189ba86132df44708308847307a45d281e6829f04d43df8b70829b2a8c11c4147829e051c0a684548faf03740b447219c0e3872380cb711a2a1c02258c4b10e4113062608b748fab276c5be4435852a10d22b2c56501ae157a3e9c95b12be05923e8c03b06f908a65be834104511f3e5be826317d20fba330c31507ae19823e6cb13086d1f2e4a887c9938626c239bc63d0e6d0c8670983211c29131e26389ae8f8f2dec1c18be3070115ee5bd85cd089d13be31e89c309de2dea001c57b0b322dfc0b48a610005146e27e851b02d11f1631e89b48f6f1d547ce47b5815a1e7a3c7c1b90f1d1ec617e81688f3b2bcc3ce47af813209aa3d3cbe308251e965bf85f10ac91e8e5bf85f10abd1e8608f8bbd02411e7e21f8be908791e76253809508251e6e5bc86a707e91e6602b83a28f2f2dcc3cac0ad087d018e5be8b75009e17e41f7806306e91e4e445873b0b011e3e2ea804503c1113e5bd8341089d000e001816a8f1323742c94783845a276c263c8f7098d1dfe5ba820d174e083a3bcc16f057e09a23bbcb7b094e1af231fc9af0c7e23f41b742c7858e09a23bac2d116ed1dce02081688ee30b440ff476f940a2c4c572476d815a04823b5c1770af214fa3b3c413082e023417b81628ecb024c2094123824601bc08f468d9d923bac75a862c8203040403a8102840f0f5c17b868d040d11c63d284708ec70c0c18e476196f60c0c2e6837c815f078405781e28ebb2dec17e83868dab0f5c18c867c80b723d436a405980b601645be47118b9a136a130cfa70c4217440cc82611f5e3efc26885d7073e2d043884701833a0a043808d288e6f2dec19d8bf307091b5e36b840c8e2b025439b86730daf2fec20746d593c626ba30dcb75030a0854106450f832605aa182c30516f5071e2878daf16ea366c10e81c71b6e372a130c2610da9178638a861a85b31b5c38a82d8873309841cc43ab8e2a0eaa16ac50f0bc1069634c82d4800f143c34c81a5000e3b5214fc699053d16ce28781a50b6638d2164c6990591182e34c860a84af143c12b475b8a1e071a139c1a50a1e09ca0e0c50f03810a0e0d286990a1e0a0c78e42058a1e1a640d28204899f143c0d284ce89af143c0d284d689ab069434c850f09a909660d2850f0d32096477d45bd834a143c2de45bb8a1e06942dd4759834a143c2d98e2e899b143c0d284cc857b143c0d282bc8503143c0d28280833b143c0d2819c8beb002c2fa46358a1e1a640d286348ba309842e8437184c20dc22ecc2610bb112d613084b489a30984268461f8dae187a30ec6d70c390b6e38a82da85bb1c547aa82dc8eaf1b5c7c647558dae3e3a2b4c18d0ad11d4e181849507aa103a3a8cb7f031e0a321b3c5df03c2011402483668e9f0f9c710474d95162a3c5c6432190d621a40b542038642080a3a5c95712b205923a3c20917a608423a2c045057e19623a1ca7114ee15c23a0cb71093a00ec080473f9c260ad470a473d96f60f0402083848e730d141a581628e6f0254339840c8e6b34fc3d68d3c835b3c141e781ac8e5f2ddc34a818f050d1cb60d2850f1b5e1332395ca0b167a153a394c3bd077e2e2a393c9db13751c965b88103175a041a0f5c17b03d51c8e0c7820e8dc719cc37141eb808a177c0f547219d962df47768eef0a1a3b4c38fceb31d791c767748eeb0a1a3acc316462784c23ec437886270bb2134438dc1990bae0e7c3884719839a29f238bc4b707aa10e22f9c891012a2dc218fc451063e080a005c50f0be6002c10e8dac8017095c00546d79f061a8c7c2450f9ac205f46b142618a1e2dfc36b8b74834b2dec130804903491c567ac84a91ead1c4680e81ce8e1f17bc2b240398072173c385c17b03c106ae0d58b7e8c0318042f88a808ccf085433347078dca1ad40b445a5862611242d247019a7e04d469e46ff80a201545b989e316f91bf63d487ab171900de01b804b00691b262ef817b0cb214d401e86c88df729e453b85508def0bec18b82ee895312a45bd46f5807a00d2379c5650abe0c4c05a816880132c3c00446f19f7e3f041b98fa51f551bbe1e9833a8dc7025437146ed9f563eea375cb7f030a15e419941ad9e1a06867908f36833b06840ce81ac8dd33ba4373cebd1da51b96048844d06f508766e0821d1b851b6636c8b7c8dc705ec1344009954e0022370c60116e91b565bf8fa706e618847d78fbf0da91a6673c83071cf515ce589869916fd) (ReplayFast.packedGroup 6 0x251c35e440b881626ea477c8bf11db236c2c944378d3610da099c1330ad913d60b784f491d71a6c2a748c18586224446042b19c260ac470a48e9903e277c4dd48e7830e156a29ac17b0a69239659e88e391ea1efa42dc85b05e9226e52e8a5f171915b65be82e9183615b20b5c93702d520fe1e782d88baf175c1cf483d928e277c41045358cee2bcc29a43fd858615c2130c3fd04c1189e1fe86268e5b226c680872c8c5f20f431740079136340441f80068b67340444d85b28c2720f430943b5907a0ed2139cd0104e50a0e41e8d01113620fc14144cf9a02226c26744d79a02226c26b44d5907a226c680883f09a916f668085bc8b77340444d85ba8eb3340444d8758899b340444d84cc857b340415e419d9a0206721f5c89b07d517d644d85f48017226c0058de51bf518d641e889b1a0220fc31a419987fa06621cfc3fd073d237e41e8efe91bb226c6f148d391363782468c83d1e01233633b854891970e1c02e80df0869085e15c821703cd22065bd8881070d1af647a86bc919323842c5488189522202403c827100d231e4e18b4913612316050812090b712a41be4727807a216a35ec9c316921c9a12ccb7b093a1af2102c89b107a3404102862f0f32096238dc3fd0bb21c6a461c3e71bf923060ba8239016609ba45dc677012a1b5a45cca910ff229fa45bcb8112a2192245ac6950f491b8637085f1039122ce4f188b191ea26ca156c2ad1715172e2e5825a9157011445548af884629fa456cb8115ea206219dcbef067522ae0b885df03c122a62a58c5110851f5e07080b702d1018603d80610fad229e5bd85df0675206e5c08951103521560bd885491471a545bb47999d9218dc76543fd87fa2dda27cce0d09f108863cc8b7c843f087c11081a2856b2e0433b867518aa152a158c2b5056205a2450c7db0ae122760db8b748cb705c432d489b9bae08d46ec474f96ee37fc705874e846b08d45bb4899827e048244ac2f90a51223e02183c10f8d113e021844e911b1edc7d7487991e223dc0b247d1894e1f42356c1bb0d5911962328878910718ac0d2457b96f605a4020857a910301242c045e786821ca45c585e7076d21fe04f80b70d1521f6181838690f718c416c4879886a05a40498270888311045dd84428e4337a41f38df10e4104e6253813890ef05dc0f2487582ca1f4c2c9416782e6059a380cd0116e634a439a82bc851f10d414742819a020a0438048519be6381c42848158de63b5a38ac17b107110e60b180ab08711566409881502c90aae17082ab0e510a06140819d0e6a34aa261cb7d061e130c1db453d8ffa156209cc3030e29042617f8109179214f2096c12d02721f7a413c491104d21ce76f84891dc121be12d8e1d1c65143e76f850f1dc1017e02f802f024111d631e8475047921b61eb816290d705c439c443b88722fec21d4869835a1fd22d2c3270b4a10fc051816890cf05c429a4077881e01dc20b425b907e096a0d2c83f034909d641f82748c1320fc3044201907e0802102c83f0409096641f825890cb19cc0bd8533180a14d21a6c63d11ea2cf41a64863942a21865518a8690bf17342e1485d96f22cfc297485b81aa014401a406b96f21bf459788970a6101a6034806b0509123e24a83d5091d12c676c84b090b30f541ee823c86532e044a8832890af2e045a1895d0aa1142e2858f1890ab19cc13448539dbe2504770485187ce38722c8cb7f0b0e31342c840039f6e3ee453180028edf2bcc3b7484f910a224c5c6484d84de09ac161884b81321602387c70f16fd1e965bf818f0f49212614c82931715211e5be85ff00ae0eb2422c6050b3e2a12421c3dd0aa12106345829509051f0605684bb08711eee3dd87c1079120fe72082c31c7d07060e08daf1b6d20f677b83dd1de9000e7db80031f71181630286e116fa2a8c5bf47b98cee2bcc20947b38f661ee40b5483b8cee154a27ac22f09ea15a241cc095057e09a441bcbd704cd0b8e5b88163019e0b8a186c30d05dd20d65bd85cd05f20df2419cae70e5520c65b884a7008a13da3f7cb75036a07fa3f6cb7d00ae12fc1d6421b8436085c5c5406d8fda1fbc03680c6905f2a1c6148a7c83fb2dcc25d81fc83572dfc0d585ff063630142b1482996f61254181805c805b00b402f82088f93069c3e4447381f211ca413c49b1715089e1378bb304e108861108227064d1d564ae89df135d11ce23985ac882b10545d984168db70714114469995221b6a2fdc5fb1c1637fa30fc8ff14fd1876008801504560c5425b84388bc3178430f42dd85ba187a14fc2dd0c39096e12d829e84af095c6e741c18382374230fc7550c3d0eae3aa8f9e85970eac7998f4c85930b2434c82cb1d8d1d5e1648ec28de70b2476043ab87561d5a16dcf5105b518163028b7488071bcc5bf430580c6100a085c10b1446116418285928c7f2cfc31f466186b6058c29186608f3b12dc0e288208def0d4c1ef86f6829b05345bf46538ce6194a3a8c6770f3915ce5bb8b130ae61d42395c72b170107ae15f81ea904b227c3d485368d7f281c35f467f8cfe2de2411cb8115e6281456d4647869e191a36ac34709e61b52287c9370912250428740038b36000a255c4e907ae0bec25547478e8e2dd2004c9e90011128e27083e90632128a13dc27b16f1159e5bf80c501be159a34fc69f16f5)))) (q (q (ReplayFast.packedGroup 6 0xeb4114892304061b124f8c0ab0d5e266c1d68923134605a42108085018d1b16362868a932f1fe45bb89d702ce15c44488b7108d62dec17c899682cf08bc0b349ed82c611b40b349e988d6265e4cb816293cb22442b849d7967e2e024e9c2d116ed1e8e5bf818f0f4527460de816300aa0caa4e7c2d713950b1e41b82c68f9b2e044a587cc939b2bbc2ab49cb91220da24e4ca8d151127164f18879033d27060b482e1009e0ee24dec2d106551bb65bf8fa706e61bb20dec1bf037926e604f80b50efd0ace0c881fe855f0acc1578168936f060c14849b5843a25824d6cb7300ae0b4448a457b969215ea344c0550f9d098e5a4881f1375036637c85a28187030c06c826280db023c036457b91ea1a2206dc0db0869132e31e84cb133215ea4d5c05900ae15024d3c0c301b20ee24ccc295133124565b984c51229268e1b689a2934b266c24149a38906036c22144df93aa137a4cec7f9168622442978903105a15c24cdc04f07821f3a0dec1bd02c526660bc8424932f01543434995902e22242b849938a9631542a44991911615c24c7ce1d04e919e633c8162931b1a8c53e48498de621224bac3d104a504fe09f816890372e045a1881a907f3bb43094353850620fa177c35305dd0a9e5bd8343054d1c2e5be8ecb0a1a25d204dc09b02c514fe15f870a839f173c0bd86730a7d06660cc81ce930b37fc12d4973840623843e049199e6e0b6a292c91905b5009e01385249193221c17a44f58eae3b5a204cd3f081234f20dcc1b909e909665bd834904b10b3e5bf8b13119109f613e82ce91a30b4405684bb0139214e0ce84fa90933b5c3e4ceed11b90c864ad88df10a618b419088828b8b37a46f885c512e519067938f3a824b02b409243cd8a5214921b8cfbb06e10f1e6f484d71106230c3ac42ab90920f341e342a985560aa439442b78ffa19040e642ad9c26385415b82ac8c1303bc3e442c98c120b22100c2010591182e304860a85430804305419983320a8213ec19904f9184e468861292ab234478948dd91a23c4212bc25711b907060e088dc84eb38e413a48d39b9a234a477c69b16ed179e2f38b7c91cb12644aa484190822dda099c13316f922d64c28b80815302a45b948a992a2239244dca0711dd223e4478b7a8fa31f445bd4845916a2dfa412c8a9170111ce07784728db7278c36d410b889a1a541ea84b7014a0c6c22240fd81fa042a3ebc6a30ce91bde211884489c3138437b433386662dfa3b7c82516e5090602c82408e1b01645b7870c8c571dbc5bb407d80fa1f5a0d2c62b03491c9e44d8fb88ddf0d2c393445b811a116a325c1b10c950dfe02186ee8137026c1bf41b3836606c40b147598eb20692393c1b30e4d262e04980c6928b25147db48c596e61fcc4624379969223d453e4073850a01cc146437786ee0de24c4c82d103d2206440838290a338742e5476f9bfe21421e3c3c7086916ce59f876e84b716cc12d47938f262dc23f3c9db0fcd261e1f585c48c57133c1f3862a930b2cac577854e91d3270c47441a183420b6a4c1c1e7173e07920e3c1c711a5237e77588de90d721ac326451f8caa07921cfcb751b5e087410243998e721bd21b8c3710732066428f82a1073e073a3e4c0fb0f9114e644f85388cb706c432d497d843201c229cc57d185614e211bc23716e512b64be81a487933edc7dc83c90b361664256415b82b62dca48ac91516e504ce5bf88d50266162a3d0c043114d1e5625d87948c530b4408f415b815a0b443d041438286056c3c28628854f00f41c142a39c26385415382a305c126061d58fae92ff01242c0425380b2094a4bec9390c5525e675a8b7b16fa3b2c286862e82d73b7c770885302d52566101843a8d1b366c5ba8daf043a256231bc8df0c6e1a324baced312b525ce5bb83e71c3904ce0a081328297052c0a3403f807e07a24b6ce3704e925866e588d28cf31ce433c4439845610e24afc3bb0eb9256e77488de846f0b4411b43c7878e21224acc4fb07d5255604a8418800b0eec0024953950630ac543494d97ae0a1a4a4cb77045e062428c494592363ee24a0c26b178609b249fc3eb1be524f605287f09277080c2c3493987d6172249ac3d512670c9c221492f9d7e3b4a496c5c911051c7677488df1e19178e38e88de827b1a3c1498299027a178c5c5492b96fa0c3c1dd832e88fb00f40f04443888610fc187847c925338cc12d437f810a0dfa493c0ab010203240428168924b2dec02183c10705248e5be8297086a0b84187832e9243246c2994385870a2dea177c31505dd201e5bd833f100d1ba637488de870b0e1c5d283848b7716ec0d240a981a602a408f491f817a11b248dc5990b3605a234bc2bb0d2d24667878f21079e3cda065c0510196191a381c1650e1206a21e8c3d10e05245605687a0806b00ec01a49138a1a3aca317c62d0c5d24465bd849d06f9243659e832890331e845b9466997022bdc40c440b85e6102a074c6690e51039607480e506f9242e47a8a8892132de459f87f9102e15c2483c6af09052416582854e92072cf440f87ca91f73b7c3608ee08ad7235449b856a91e32de45a487f90ae10276064809c8dd33b2c5be8b7b1d6a143437448bf93861602320c4590c810de61bc85968c8322fc50686408e3712d438d476f92961dba38ececb16fa3afc769871c8d7b) (ReplayFast.packedGroup 6 0x24c05bc2c31021027e05b809f050d0fb65bb81830a310fae161817b03c10e2e5bd84950ec10da61ee83d513610bbe5c08b3d12ba08ca155cb811626215a01cc2bf0071096e10c804f07e1084e193865d10ed054e2ef8b7a82632dfc352841a825f2dc404a82bf106103966f48b771bfe0f9c496409785020b546db896109f60fac2e28de909ae096c46185ca808f1bb425a400d801a0d045bd400d970200344448908801b2d245c08047001a2dc43fc831f0a5e20b4481400d96ee00345b9877500ae2452036cb8115e6084a006c7f9008e2e044a88b490bf2025c35184dd16f604bc5bd8b49012e1a8c5bb8c0709d2011c5c08951001a13c415583c1077601b421a823508da10bc46680550c8e03940bd8266825f2dc43e589c30a5a0e2c5bb899b170225445b8879d01d210d44f389d5139e224433f831f139608d43c282a90d16168c47781910df2153c1b78aef15d204bc0988b8d02a6162204bcb81008e025c4ce8b7081b30dbc1124097808e2e044a88b49001a2dec2e682ab09e201b411a8b7b001a17345a480971702254429a899280db0f041de83bb16ee01b406c40978a562dda023c04716e6015c006809705762ddc11b81670a51025e2748096808f1fe425b8b81099620b4415823516920fb421086a316ee0fbc5bd800d16e2224460385f9139e1abc177869b161a2c1425e82a9008e168c3d487ab09250bbe5a483ed08421a8c26583ef16e22e0426c854f15d22bbc416882b11220da433f88a5103e270c13189d5171a1b7417744d992a22e02265c3ef0ff22d245b888910ae110861f78b7111220fb45c08b49001a17e45bb84b7084208d4415882d16f617343fc867f139e14c435788a509961a6c62a8b05097a011c2d187ab09260aa2265c00d07da2dec2e68b49170225445c08a150a6a153a249c6dd08b22a8c54442a98d5e03a44d2404796f62ddc023880d0706126c17082a91279114e5bb818f09b110861f78b7111222d243fc857087df0fbc5bb846b0cf6148a1f7cb7702ce003415d846b0cf6058a1f6cb7f09ba14ac5bb43e982f202d429942138c86152205ac0b5013e084a194c3ef018a0eb218fc8910ae10c1e101891707590ace16b82b285df2a6c54442cd970215242a782350ae50b1e11a879a858b0dbc2a442bb87d20bba074c3bb01d10abe1da8614818706d4061827a8557171c1df84f0827f0eec1e0813e85530efc1554229836a1954109413f855e0aa2096c0570a0103a618783b681870b5c0ff40bb85860b1a031c1910b210036006834116f500365c085f9001a1a8c0318b7300ae13144d380bb168625440478b7b0a22145c5bb89ad015a0b445b881210a5a266c06182350d5e1f740b440c3912223c205dc063001a02ec04bcb7300ae13ac294823716ed023e5c0881716860ca2031cb8100c6030c5bd85f9001a1a8c03182ff0a2e14445c08b4312a219a45bb808f046a20ac4168425138a266c21a408f96f60034351806305fe145c2888b811686254433480bb00b609ec16b8b770bf2266c21a8425046211b40de8055012e05a40478267058623c2061c99d16e1018e00680c309ba2dfc0748b7b05fe2e044a880c70a2e144425b8b710a5e25444488b770ff2273c2b88531046a20b45b889c30b72238c13180630f0a10d43d787de81d300342758b77017627a45bd40c3967e2e02006cb8113ae2ddc006895101d22e0400680c316e204b4415882d120504b644888f081d32dcc4d68057098a02b41688b710242224429689c313620ffc074882d120503a64e1889100ae06d42b888fd060a1a9c399812c818f2e0440b8af71325030e5bd800d170225445bb852b13ae17e40638235102e20ac41689c51336030c02a816705fe0be43fc8163086a02ac04487f10a2623bc45186930d020b0c15d82c50a6219fc39482d7114a1a2c0c88a150c7e22d42a789d5063e2ba45c68a9b0b0d030e2fc8b7b1702031c41589d7001a20b44e2899b102e08d44a88b7701861f3c1df83bd0ff201b406cc4350d5e05a4241808f0d261a0434b851280db0b5c16982cd06d20b0c036866f01d1031e5bd800d170225445bb852b13ae264c33b8af705fe0be43fc842f00da11b402a89d7001a17e45bd8b770a562e044a887f9085e197c17c82ff13262bdc33b823117ae06f404b805b133605a4047817b04cd01b62fc899900da266c265823c80db10d40368168801b2ddc0068b7300ae08dc5bd8167112902165b988c5027d00363fc8b771702265c11a85f916f62f940b382ff05f227a45b889cf0d5e0034027805502d210d40b1822b010a1a2c04081f9091a170a006c0c717022dec5bb899702ce0be44f48b71139e0bfc416882b0a5612dc1838a1508a600341f680d908b223b424940d9970208d43578b7111220c1c2fc899b075a08a449184830d1610cc0c889f108421eb406c836e88a7285411a83070bf2058c0de89d102da07fc1b781910842236c07e44218d5e17e44cd83ad0906080c477859314da161a063cb7b16ee2e044cb881702ce0be44f485f917ca2dc411a89cf0d5e22444e582ff105a20ac25b894b12ae0f743a58ad1159205b437c81630b4602ac3d687810b5a1b1402789a302d210d43498681010a1a2c28980c703f2108422985c309261ac415c85e68d8b0be40b3816d13d22dc411a84b70d5e17e42498a6d1336)) (q (ReplayFast.packedGroup 6 0xe2e5bd834907150bc6178867980922dea334cb7b069e198a332c22509730cc45c0425d8972097232dc59700460fc22e2c58f0345166615f86e28b1319dc146417782ee08544c14037806e058a2c3cb810e9619a2135c67304d515ae00e801707ba0c9c3cf4535882e18f424a89b084af095c6e081c10eb6366c5ea8dc2847f2dec024823e85530aa45be450191161a6a266c8d116ed132e1188926810b1eb4042448193a22dd223cc22b0cf1114e4a388e880a7014c5b94445839a140206ec0dd16f50fb63a08b7087d7133426543c58a6a2dc21b5c9bd16e9096e12d8b7486bf1a5c5ba40b7911602da1aecb3f0df10d6644883ea81d303a45be431f932a2de2183c31f16f10a464c88b7884ab266c5be420b8ad62df20fecb810aa631242a441f3878a2e020b3c4eb02cd07260e2830682b30d6433d413396f6125433141258126170a08fc81d170103ae5bc8817111615c205fcb7708da0a3a009c0131701020e16b828480272dec19f8b7d0026240459e8083017e23bc34a8b7f154628543d58863039204cc2118b790fb21ffc198892d07ca0f142d888db02b228e44b881250ad902fe5bd833f16fa020c4f18013167a0d7c5ba846f0902122c48080bf154628543d588630392108c44e811f11521a3c0648435122a1ce40c4816f042e1a2c3f8869d05ae0b4c32a81690d56079411c855b00b20dac160820d082a03ac0d1411f80262cf45bd833f16fa24045ba80bf0f56218c2118345069611bc5b88045023d04960aa8254823f2dc4325866502c5038610a845081930bf42248414817f2dec5ba835f06962dfc05f80ab0e721a9432d40bf96f6122c5ba835f04160d2c39c86a50cb5020e5bc835f01c2122c23c8b75024a1204009835f16f60cfc5be8901010607f45b982d1017e1ea403c80ad023e01640f98589019205a41f640e196fe2dd45b982d1015a114a05fcb73015a2cf4477869516fe07cc50a87d90392177c3ff8331125a153c05f80fd0cee161c2c5819102f61664147408396ea2dcc1688b3d16fa282c07088ef0d2a2dfc0f988630fb2020c3ff8331125a1cac51c85b081c32dd45b982d1015a047c02c812503fa0d745ba8b7305a202b430281f316fe063c14880e108690d762228b7516e602b40fe8291086a0084189835c888b2dfc2c485c501921d840b440e196fe0c4c2b180e108891ea65b980ad0fe119164f38aa1071d14d63d488c886bf0d7c1a58b7a86bf11b41a28b7a86bb2dcc0fe80ad064e14d2092c12516e5004e1af835d08da004a0fecb7305a207f220fcb7f0d2a107a009c35f06ba2dd4322801308351de633b8af5012a1de2496cb4306620362322c48b0c8a02ac10549238d261a0410d4917864e110248ac0ab041502fe46d80d912e5020e1bc8b78805302fc014808291db28545bf41fd96e602b40fe44db82f6136a473ca0b1159136e2ef84da91c7281440e48cd96f21fe41b789e49187181454248c185c222e2162c2c5170122e65be832f17560eda45ac9931701179e33982fb0bcd014e25f80528ac33eec7f8871a8abb2dfc2b08bcf0ab909a6046823104d1228e0c887ee8b4711c42d1442b885210ac143489585ae14c2440c295042a156a2ccc5990a65215614a81ae906f05ec339883710a91d9614b8764839f13740b484550602073a136c46d04d91a6e44888c10d3521f640b8af50aa521de024838081bb0bf43ae80dd0829194e18186528fdb0bdc207414b96fa0d5c3f64147809e0c920a2c1470296051422a47ed8bf21fb22c1c6b10b05022e24c808b081d09ae049826a8ecb024c13344678cd6119c3b2486796f2222c2ac85708f5728543d5402f841e00bc0ff45c78b8e2a02104cbd104112116049844d0825117611a881708ba2dda418c04516f50ebe5be85ff00ae0ebc4234741819e1d040b14821941622e20f7c755045a07bc5b9428f851e2dda25ecaf3097920461ee8951082914b65a1852c901b2dcc26281208f632dec2e6887c827f0b8409f87af812625020f9cb73015a07ca3d5cb3d0f4f2a8c47a882e8b47168c178857f013212a420747a1838a12ec4d9479d96f60f043d04785838a276c21f433793b60cda059c183041e02cc345477f96ee02b43f84761852a26da3acc03100560482278c4f111011cce4a88820889f2dec2ea80170032113a228c63d064e170c20b80930f610eee5bd83bb061e1ccc4f184508e6726cc31e875c8afb15f416b83048e4f01541f8418596ea19540b481850efd0a460c782d105211c0e32a820e8df3016c376c7fd0ffe0cc2362c30b02ca0cc42d8469b8d1e05a2296c9510a5908a60c182288d2f08540c1820e8c8f07344c846438b9e219a315cb7b081e0df404c897e8c530ae413745e782f6115a281c5030af90ebe5f783ae8b8f314c53f45c580f601bc21f45c38f4e10422d6c2d516ea36bc6db89b48b232dc439d89c305e916265be89db11ea23842c24573858608d42b845358d2a1112029cb7302c614a402981228a57115428bc169086a239a280c4590e05136619f8b7a89af2dcc05185a700f60482265c28105aa36dc4b0862a86332dfc18c84f3108912f65c08b4312a21522249cb7703060a541448287046a1a42217cdff0eb110863938fb6814f2dcc05386288837148c4f6428d97020cc459e8548831b2ddc0b1846d031a0a321f7c88b0ce6) (q (ReplayFast.packedGroup 6 0xc1a061cb791686129c5b887f9060d00960118b7b16ea08bc11882ed16f22d0c0da85e709b611b41b586630ae618f410d8a7b06d1008e5ba8b7b045e08c41768b79168608d450580cb0046058c25e849505ee0b9c01280cb004608bc1738b7b0462058c17b849516f22d0c11a827b0002282c5ba831905561b6410380c9089a030c5bc8b4316f62dd4118822f0046058c18c82350db200044b382c702722dc2061c675044a1fb404c80950be62dc43cd854501621e2c3c6877d092618743ef82f102d2268439b83d3064500962ea81b50eee1a3c06e80250cee1fb403b824308c205a2012cb7b092a105411a8549133e11f432e81e705860914315402381962dd4118822f16f22d0c5bd816d0022008c1ee895112ce2594198821b0d4e0b1c1ff85730be60fb2011cb75037e032c5058b7b045e08c41768bd716f22d0c11a85510a9223bc33b8af3092a030c5058b79168608d42a48af316f62dd40658677045e08c417685f101c2009401180e5086223c2072cb7500462dec24a81bf0baa196c27e81410ca903865ba818f0be22dec24a81bf045e08c417682350d0e0cac1068b7105a61a4444882c30336175401e86f50cae1acc242824b08ce0392061cb7f05560f540a080e1038a278c37f83a316fa15f418283c10bf20b0c13b8279018607a421f40e196f62de45a1854915e612545bf83d5019219dc0a0855111de2dd40df82ed01c2012c012802302d20724218810716f210c41ff4107892602c41ea8b7b092a2dd40df816d00b2012c02a8025004601442a0853b02d22df416b819303060a1c0be841d091e1ac435b821f041e18142ce87c706fa082c20084710f66041a070cb7b092a05041ea80c916ea06fc11c8b7b16f22d0c01e85f916fa2dec1ea8b7f037e2de447a857b0b3e26ec34780e10b2d08e632a83f0843706fc2ea803d0d1e164c19381c98baa08542cb417d95e619dc257875101322dc42d5847102ca21e435440e588be086a065cb7516f608bc11882ed16f22d0c2c2824708da09445bc8b75048e11b411881bd0d1a2dec181824708da2dd402a85f916f22d0c11881bd0b0a2dec11782ed0472032c7d2869509021b6c13c85d5007a186c153837d05c215ac0a840cb9d6a38a41f38daf04ae002c1188b75048e06f42fc846d00aa37fc30382a116f6161411a8b791686032c2d68f19141608bc1768de91bea382c710896d0de61c8449480e512ca152447e89af03920932072c4271e8608d45bc8b430db20f3c7828b7b0a1a183c1da86151d6a3af425888dd1e4a3cec40785e10c422dd402a85f9019605b47f8817d12ce0f3c7828f431c522dec3f5870b035a1fd41d58faf1f7e1c6c7dd8fab1f360b6409c863116e225e446680e482fb2dec5ba816d16f22d0c11a8165039a16bc2b982b30a7a0f640be85d5007a195a346cb7d0af608d45bc8b430db22dec5ba85d5007a165c32e859307ba1faa128cb7f0d2a17c40c7868d16ea2dfc11881bd17ae08d438283dd16fe1a54118822f0902094413c84488e0b25445bd8b7516f22d0c4b2896707ba2df40e6834d0cbe0324397867b014a1952346c68d00aa094436d82fd0ace05441c2468d8fd62df22c9c24b0cae091412185c28497092412585c284a308c45ba81bd0bf211b402a83f116f608bc5bc8b43046a1a5424086db0cbe09e432a856b14f626ba11cc23516f22d0c36c856f07ba259c4b28238849b29042c940e58d1a0392065c19d050234a40658d12848f12ac5bd8b7916862dd411a83190db21c145be4239846a091c128824d049e06d42e1840f094e2dc43cd82388e0b0bdc5a182350af60d741a683fd040e11f40da82398cba08e236cc951104516165058b7516f22d0c11a885705561d544778b7f0b0a1b6418b84f30f491b66118822f046a120453d865e8b0b2de45a1875511ea2df223ec24904961b5a1b5c5d50a4605ec23e434f96ea06fc028836a837706ec1a786f48adf2e0450288ac8a4f2dd41078bab042114863fc8b490b8d01e63f58ecb1d6a2052037c06f00f20a1a016cb750bfa063c01641018202148434f4337866e2df21e1ca0b078511261898449087912be2e18b7a83d32dd432e8327041a05d401181e880db2e044a5806c87872bd40fe43878bd217dc5c542fb85f6115a1b1cb77015a0a3a042cd3f010a34f21a8cb7d098a0c6c4234309913a181412d428981620a2216fc4230b9a171a167cb7f15460b3a0a8c4950f8904ae4ae89db11ee04ac59e89ba82572cf40a8812a835328545518a7c82a303d4077878316f623844ed811302a2044c31e8b7b11ee06a4537858512620f0c3d841a98c7a2dec4318aa30846161449883c306060e1a0a8c33f061105061ea884482572dec47b8b79103a0d4407a863d11c2276c50a8aa31512108c0d480590e0a1c245b98b75154628545448b7b13b606d409585f916ee06d41b582d111460d8a095c6d902a205545bb836b05a20d8c1678527025615bc0a084af05be1fa243bc94d05090b7e16f894283532dec2c2893103520f0c43b481d81f203bc38cca1515461c623d4c2350aa11d86589811f185e1542190c95b064224dc76f47418fea0f3c79b4723846a205c2cc46f9814a262a371caa316f91aae3dd84208d37205c4458690871f2aa41c7425d8d6e097234bcb7b069220a21c7c9ef071d19ee5ba85f10e45) (ReplayFast.packedGroup 6 0x184a390c1b516e914e644385388083127402046db852e1eba321c7c90db609863cc8ed2841b083413044b382c6148c32142a592b62144373428b814a1a04152828a877b024436b43b796fa0ef425983b68e3718145ba82d1031e01340ff430196f6177c3e34109852e115408440df8caa074418080df0a651c4632a81690062165a361cb77015a1b0c5eb872e8e1f0cfc5bd42818502234c6d784fa83ff07fc5ba470b8bbe165a34fc7f90e8a2dd2020c0410d3d1ace4c3886f0d6619f61f3867c8e0b2dcc69487048e130d8408f47058e6a16f237fc21d12c1006e25b801b061e12f237cc21d12711bd65b982d10ed913ce10c821504f50c5e27983170e1d04b609689aa8de713ec49c467d9bfa24e22facb771bfe0f9c703898e835706ac5bf419d833a234c6d78852888717d42214661801617242fd874f0cf9181e3038b8084e7198413946db9dde237236cceef12a9184e77786128d973bb44aa45ab8eae16aa360c7571db11ade37985aa8d6b1bcc76c42759c3e09d2359ce1f125107060e08df48b9307046fb400b8382002a2dfc72d0b9115163968df285030a042df42d585020b520cec19d0b7d026e294809a87d715140b242c787d60b1a354c3eb130917ce2f98b748d4f238c5c045938b262de22b9c57317011a3643e8b8081872bdc061417d845e05f2343c95f16f5199e36c8b8088b723bc3bf425784ae2e020a2c14516f1034e069845a87870f0c5bc45cb8b962dd2002c30f0009194e35187a884af2cfc47342019b5e095c0e386531c5208044b68666888717ec221467d92da0802221c4430401199e6fb874e88e723e42394661833a0b52276cb3f141613b2239c70908e515065bb8dff07ce15020d5c18f0355196e0e08653801637dc2fd43f587ae0fd231bc82b12050c465bf84dd0621077e33b81f280bf1d6402f81de8c5b0b0c2b842e3808a0b8a0a2c889121100b60a28b7516ee0b4c0c7802d00de115222dc3e308b5029e5b984bf014d122624488a6859f115448d82ce8317062c4a2459f8b3e2df2053cb7300ae029a28eca8d0a3908de5b98057046d160e1ea80c887871fe459f831e84132dd42ff818f0b060b4402b820883bb2e040ee83c28c571c2c31b895a8aa70a5c22686f886332dfc18c85528c370c54294409b8456026a307c95b11be1e643164585894e194a2c1cb7500ae17fc2c243f3811a0fca019c03300561d1a24bc6710582125c2c1460d8d821f1a303cb43116d17ce02b83748b9706d4010801d003217c40c245af9702023c62a881a829f34fc69e8149029e143a14dc29b16ed16b62548495116507fe10481fe875b3b2c5be85ab0c22244c379435791ea21820e1c1c303bd052e505849e818b2df40a58357097e015c06283a286ab2df418a83550759110e3a7896c878724345c042a996fa12dc15440ef81f203bc1e14369838a278c40c4063864e2ddc49988ef00c50496193812502d10a3e1b48b7480c72ddc22184411776080c1878063051d030618a80c1088102ce5ba80b316ed1576487886286232dfc18885770ab916ae306860f0f323b5a2cfc0570bf20eb227dc28109f516765a488b287a7063c1e940f781ee04a22c9cb49052116165ba818f0ee115f66db89608a0f141c7db4573940a0aaa2b5caf50d2a2dfc50283ec895f23bc1ee8824880700bc201820e82072df400f8021095d0016010801b0009040608184fd020115a645f8b708abf2a8c4854527894e149a2a9c1b902c5042608484348a8b233c45e88748a83382c710453d9202223a29bcb430f95149e57988ba891f2cfc24744bd87aa245a258cb3f104112be25b8278891f07341504485905a20ac150447d9bd20f9c2dd4467969222c2230c9c308bf1cec3bd40979b5e2dd46cd8096886323dc162436595220d9220ec88f1265101e59f867710760e543954005864e0bf400244018192241a041c5370a7602c404143f98c0a17e41c643f5862a19f21f6c8ef0aa50da60c182150a4d0d1e5a18754850f2dec50184a706d20d1c19e828716f90f663b08b8087a72dd42ff81fe87971a8c2d088ae87870734143436b88462a443474369884620c41be432196862a3c44b89c715da155a183cb8110560aaa182cb81105a0bba16cc9b3188e26c2163c4cf07ce172a159c2fd07090a9e1e18b80812f087404b42a188b206a2143caa306f109fe18184e684f712dc49a427996fa0cfc460427791de20ea128c8f50351091e2ef824684972d2447a824a849b0c9c2e1424b86ba06a2123c6670cba0c9c02186b884732dcc0268898843f258c365421b96f6129c022864e841b3e4c3db420b85e2216a0a3cb750432051a0f4c30309c906fe1ea86b483372e0450a811e830f0b5c2d7417d82e615a2083c3cb16f503963028aa30f9d03865bc87f907e9032e5bd83030f39030e33b83030dad02de0c3855e804b256c1908ee080472dec0118025092a2dec117823105da179c331846c804b00944a8867316f617345ba8bd7046208bc5bc8b43046a032c31e84a7080e0fe40a8823d16e207144ef8b7d036a02dc2fc800d0d1e1a44330865b0dfe085406140cb96f6008c117823105da032c33185228197136c5bd40c38fde09fc4994025804a2dec0118303046a032c2748711018611f2065cb79168608d40128b7b06061734117823105da11b43e88b710ff2))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec26d825689930144352412f96f604bc5b944b387ba1522245c8d50a290fde50a8b3f04a203bc3fe833085b7222c40b811507ed083616d82dd102e08343768592841b2dfc1b98b3f1f8e3fc4456820c89133afc769862a821b0434317445f87aa12ec2d243f786060f54123841485c72dc424c84a305c50b965b884a3008a0b940d9408b96f6177c0bb8303043612641ea8707011621aa14dcb7f062615dc2b1402787ee205c013888b074d05ae70a829b1c25043e010801f0e5d0436086810f02d50fde40b83f7111223c21fbcb710e8a2dea1e9ceb5024509065c0881704810f4678283cf10f50ece11a88f0875f01140bb83030911052e59f814a874b2dec02284a70606086c5f788a6871b016430281fe870f2d24229437b96860cc44d843759702285459f8049103a161a16cc3a1074a0a9e12d84bc84cb183c78642539b6e1bfa120cb3f054d08fe7db8507128a141403b41199bfe04645bb404196f60cfc1e0804084530e1c192422386f6099420b41dd845205a20d5c65d064e0c941d2888e834f24fc2fa415b804e205c5c040a796e614a4053816282870c0c5bd413592b61b62094c3490dc5049e3fc89c8822f23d408b41239d7a03da08cc93f0ed9045e5a1822c822b06dc2b8411396fe1a540d54111836e06d40d440f78d82190a078ce290ec1033654e8a8d1501028e0e284bb135d012655187d8804f009c4e1804907ba028c3c0878b024e117c08881dc8147045402483dd004e0f544634049804e270c02487810f16117c111811103b9012644580270e76016416b804901e215a408889c301ee094c38983b3047e200c5a482908093009c4e18b4900921e043c8878b08be088c088814311fa1f8c4334049822a2dcc0518b4916f6009c4e180f705ae01643d08049019a0d2c19f83450152122c5be81630252060408c8111026a094c0d3871313760ecc48e823f10062a02066cb49004e1824463894f039a0a42024c02713862dcc5a487a10ef6222c39d8b7b00920b5c02c815b0dde02a406688a1091a1fe40918116819b2dcc5a489c301ee1cec44580cd052223c42b481130eed056e0138b490c12231c4a781cd0521050e5a489c31376253c3234115804e270c07b8059022a094c38983b30286222c478823e82872dcc47a8b7d098a270c3c9815b16ed04d608888090eed04664e1888b026a1e4a08bcb7b0bbe13f41be82f902c605c428f40a39692009c4e180a30f021e443c5845f0446044408b87e30521045e4e189bb034e1ff414840f78232045c22f40a381ee24045b98b7b0baa222c013873b00920b5c02c80a301ee2dcc26288f516f9028e0a182150146146a0a1c2d700b20dd447a8b7c8147028c40c8143024103de01380f716fe16ba0a1c7f30b2103de01389c316e61e845bd85d5036a222c39d804905ae01641f082410b9603dc1a4851b0d7a135a07bc5371701012602280490ad1009e445805901ee0f541ee8b811686050c5bd8027094e0544254846f038a1e4442c89b112562dcc5be81150caa1c3405187130a060ecc14887f30afe045c401823e804f050c10a80f707ba0f5c1ed82d7111601645bd83030bbe009c48088f50cc6086c1c28b7d02c60b840c0881f0e621b3c10580b10f161fcc406402796f603dc1ee82d717022d0c1ea89af0f222dcc01382570bbe0c0c432402796fe28544218b77004e23bc056887684832df418d83ae828703dc5c08b4307b60f5c0d983dd07aa0b5c4458059064a0f84108860516fe2dec01384a702a212a43c8885913622df408a83750e1a132450a82ef13ea09040a1857e804f0f741ea8b7703121d1c3318027120226ba013c1c50f222dcc0568026847b2dec1818669096503de38d80f7092a2dea07bcb8101ee0b6447a8b7d022a240438d8b7b094e1294250823d0cba2f4410a84a905ae222c02c8b7712460f4c5bf8a15055628545be8b7b00b21ed43cf8b73014a1e04170857f01ca090216cc71b09522e045a489b107ee25940e6829081ef2d245bb871b095208f432e8b7b0942129449180f714f60a4207bc2d9136607143c8879681e303c407b423d8e362dec253849509520b5c445805917022d0c3be832507c218145bf838d05ae01645c0871b16f60dd411e8b7c871b1dfc50a823d11fa045412085810e620734148423d96861254254823d12ce25940e682908483045c1c6824107a208fa3bfca15169226c453e87d902260cc238dcb490e351a365c08a050d191df60db82908ef72274148438d90120e323bbc975047d0dd60da83748e372dec148811305ae01643fe87f9036e0c0c20a865d048e0f845bf8b81066222d412f87628dc7240419f86e314f90db6477836d09051ab6492846f0f3916f655185bc8b731a8c44e85b914f916f638d8b7e8073058c3568038895b34a45b88d1316ea12b439a821d0dfe24fc6d785bc895b2dc4689873504e511865bb8dff07ce12b209ac13508c11dc63dd87e50f8610823b6ce070ec30f9c43746b39bd21aca394c303071117be3158b7a86232dfc2f7831088df240431e846f136101c610c804f00e11ad675e86b488bf222c22f428b96ee0b8414587288eaf13ec49c88831d922df4317814f04091d4675f84d28e8f0f6c436408184620202186c16305ce0c3239bc1b50baa1a3a0b5c16b16f614345be472f90e62dea396c83f04c2) (ReplayFast.packedGroup 6 0xb5c5a18b7d009e2a8c50a83310b120894034808b04260c9c0ed809f0a6502c65b88b771116160417a8679016101965b980c70952088c123806506b9031e2c0867907161672061c3dd07b60f5c42c82b5095208f2032cb7b0606173c5c0838b0d2e267c0ed8327116a0ad422b85330ec608f4032887e816300942e78b81102e222c1d382d716860a440da8787015a1e8411c8213087e23bc02783310df5019e01285f916e2222c0da8b81102e0e9c16b81471702205c2d7888b074e0b5c5a18291009e029450a87ff051a0cc433b8af50aa22ddc47784ab051e09ec19389b1095210345bd8143047a019c29a40a591fa23fc53d85590b25024678c863b010e3c92047cf19079e1852043c6cb04c21b62037cb73015a12ec1e6404f90261ff42c94025804a2e02025c7f915262cbc2e340279b5e13ea012c817167e012c4458025036e15c2012c025167e03ac0254025809e2cfc5bb804b0d36009c1ea8025096e205c3fe87ff051e01bc4998b7f142a1992027c027004a2ddc59f8019010e013c03788ec810f021c01240278096205c0138592809f096c30286f70a7a29f2013cb77167e3d0c0278d1305aa002c1e7821d004e3b2c0128fc71e321ff43fc87ff1b36071c6d7833116f63ad427d85c90a1a24fc2fd84f90c1618440898ff1018e15bc7828f931bfe069c1da8e07102a18543e488051e4a3cec40787b70c4e3e643fa81ad01e21ba2043cb7b0ffa1ffc1988b3f00860f0406583030bbe11bc1c1406f896e17fc18d82a6809f0e94012404b96e20e94012402b861e040a013cb3f0056285440b802700962bdc1f6404b805601bc1258025167e021c4458817022a12dc5bb869b051e0b6450a802704ee054c5bd888f04fd009e015806f0496009459f80871116205c08a84b716ee1a6c14782d9004e09ec027825b00960e6c05880ad049609ec1ea84b7167e2dec20e8043084601c42ae87ad0a75021e5b883a5004901be5bb8b7305a200944d68b71046e222c40b8b3f0ae206dc14787ff0ffa02b42628057005628541fb866508ea2dec2ef843b03560e841c987b5070a12cc1fd80c280971c5c27983a9064900ae012811316ed00965be802b0f56205c59f804b0efa2df447a8b7d00562cfc0d4802506ba0f54025838f010e054c037888b142a009c5bd83030b5a023c048867715e22bac18e84e509ce0264109819305e21bf42458470812300ac5be8b3f142a207455187d9102e0a32047cb7b06062df459f8153154620a4326808b068a0d2c0b882e902c6236c0bf8718804b2ddc5b980ad1a5600ac043806f1a26012c10e8d9b004e205c5bd8303011e19dc57a8af115d63e4c012875309ca097c12340258eb6002c14085c90bf6285459f8daf09f624fc27c8eb50c163fc45be881d15461f644318f05079e3b2440b8fc71e323d0c1fb86650aa201a46ff81a7161a055435b8409076a0b1c26786151d7a0f4c4028ed31e4a3cec40787b70c4e3e643fa81ad1c520092047cb7d167e207455187d9142a0a32045c37f16f5021e5be88f500562df41ba406f96fa23d459f8b7d00562a8c50a8b77004e205c045806f010d022e0158b7d06e9012e5b8802b16fa2cfc045811116fa00ac59f8817004e2ddc50a8aa316e2012c03780868117240410d406f82a605dc1ea84990dca2dec045821b00de09dc1a2834b06460ba40e28203097a10e40b8864c810f2df459f81531546285412888f501de0fdc3fe81b706ba199415a8b73015a01a45bd806f094e0c0c1de406f96f6129c1d7406986460ba40e28958809700ac50a808e80572dec59f802b0ff20c7a015cb7716fe1a540c78817167e04bc034812f07aa2ddc5bf802b00960294226847f0b4d01a603480eb00dd01a65bb8817167e03ac034406f892a2dc4022862d012203fc32f806e80d32dfc59f8b710c5a01a45e884a31156033c0434069967e2dc431680450262034403481b105c504c65b8804505ca1ae2043c65517a22dfc34a818f04ae0a6a034c5df03c5012e0158817035e2ddc59f888b0d2206dc0978b7f0d2a063c18185df00d2021c3518a0b083e0cd432a816907c21934025817108f1021e1e78f191d9206bc0438b3f1b5e366c5bb8b7f025e06146948853038e087471481190bbe079468987351bfe069475f8ed3095a1d6c2e4874f0bea13d424486d91e4a3cec10085ab0e5a18543ff87fd0b0e06b4106402b902e06bc5bb8b3f11161a445bf8695031e00ac03785528057205c0d78b77167e222c34881b7025e2dfc34a818f03fe095c1f0829d16fe0f54015803d08aa0b6c098831310aa05a2098cb7f0d2a10f4055813085b72154193429d836e1c2a12bc3d516fe1a5432a81f7083e112427180ab07321a920f2c04516ee06dc0f2841f0d4604bc0d78495167e1ffc3fe8587057e0b6a0f2c65502f607920ffc29b0e0506be5bb812f16e2004c10d412f835e021c5be835d025d06be3a28b70825f205c59f8290810f021c5bf8b7716e604bc4458817167e15c40c2c3d5015a12ec2d3865d0d2a1f04168818f036e0f84107804d0bfa17ac2aa845f035e0a740d1866d0bba1dac1818b7a810f04bc40b8b3f010e25944b381cd0521021e5bf8b770d2a2dcc0568b3f025e2df447a80a308760c4c4d884a916f6205c3be852d05a2063c18182570fae155436b81ff005e061404384c884af)) (q (ReplayFast.packedGroup 6 0x177c0bd8b7d16e612fc02b8b770dea0b44054802b067e2dfc50a86af021a005c35d813705ea0db41b186930cde064414582ea821b00ac5be827905e21c4205ec681104d029e11a82328143080c21986c680a72dfc5898b7d16e601dc25f8b7b067e2de459f8a1516ea2ddc16883030ce61254069817b0bbe04cc26d89250c9e0e14299868711960efc0508235045e11b4421847b017a105c0298279030610aa050c17b0ce614cc5b984bf05a2015c31482f508ca05a416081cb0b2a201c30183e8813f08d407040779a260b546f481c10a82002c714896d05920eb45b88b791e86018459f8fc716f62dd45b98b7705a20f9c6ff8b7d00ae3e947c9867300ee24041a1833d098a14dc2368daf1e0a094c1da8df11c0e21bc1e9817b05ea027c78c83cf030a1b7c402880f111a1ba47868f210fee3e640d2409f8bbe240429b8f0516fa0c0c7a18b3f1f26257437486ad1e1a251410d40778ce62dec1818d1305aa37a40e08541001638a44b682c9075a3d0c0308b79167e3f1c5be850d16ea2dcc02b8fa51d963e4c05085df1d6a249440a883f00ee25441ee8f0503ae1f2400e827e80ef2df45bd850d1a260b546f481c10a82002c714896d05920eb47658b7116ea2dfc5b98b7700c22de43398303079e3ad440a883f00ae131449582d10bbe249421a817b0a6608740568f43167e28547e383e71bfe34ac03b8149118a0acc1f7820b046a0ecc45a8d9b012e36bc4bd839f0dd23af42178f051e1e021c086407796ee01d403b8235044a027a050cb7b06062de459f8b7f16e62ddc5be8b1312ba05ec2ef84db0d5a194c15984c516f22cfc5bf8b1312ba194c5bd8b7516e62ddc1688b7d00ae01d203bcb7d05c205a406b88b880eb24ac357816880c32dec5bb8b7516fa2dcc02b8b710bf2059c03084bf0dde0d54053406196fa2dcc2628b7916fa17e41a08b7316ee0b4402b83a306520f040ee801d014204840308075167e19cc185840d0ffe1ff453d837a80a7014c1ef8076861705ec21a81dd07de0acc11a857083ff04cc14d41d796fa13144958124821b3e4c30b88051f4a2dfc0ff81d7021a0f2217ac4770fba0482178c31503650bb659f80e085d72dfc072893b11710a6e181849509b60a6c29142e991220ffc40f42e5905620b422c400b8382002a0ecc1d906f90b8e161889103cd0b2e1e082ca83af3e4c3208633101e1fdc4468f99034b189437881d68317125414d40038316000a048cf191e1a02440d242db9d6a134a16ccae912090b2e02180ea858f20b41c342b59a261c145b842a58ce6179213ac83f0e5a143438f41e3931e19f413a417f9e323c840f187db02fd09ce1398f0c83c73c64048818503c5097e477847a83b70a9478641a59e42076a0bfc1a5101e05fc285825e80073edc001850905670a5c13540479f36011a0d5cfbf0355011e7d386251f563f040bb8199008e05c20d6cf9b035907960d781e4854f3ad4102429d86e61fea11ec6d7011a08f214dc3e307e50a464ae8b3d0fcd09fe4a2820c8187159c06141ab8356158211cc23916f1083678c83cf0419095e27a825684e712245bd42619702257459e8a1507b1083630a820c83b7246414f81da83af05f40eb425f911a3efc26886170fee20147cc81af1f560dc2082c725020a1dca12ecfc709a1096e2f882ed10bd095e400872c849f207c34c420d900a083211cc2390e8a2dea11cc7f911122d242b88817170108461688219009a16f42dc821084470b9c03b421b879e07fe30b8641053e07fa0f2c17d03c9075e0eb8198842708742be411d843a0472106c6df03fd080675a86b682ff0614790880502fe07fe310880f02fa22340f2c1991f7e075a0f1c805101e076e310888d02fa3efc13e81d789a205c20e3cf37059506ee31c8fbc835f0eac31141ad87563ec20d5c7b70c4506967938f3c830b3c9430c417f9e4a3cf2005c00b0bf505f67f885d082ef3fc42ec41719fe2175a06fc1d701bd01be477840680cf1c245c040218d26019a008c01100dd006e010801a805700ac5be415b90ee2dda0aac31716fd054e29c8b78828f174c24b414589c605f20a1c33d07e904c61408544825f1ce4186411d84e62582081ca0315162a6c4a940ff876a185a075c5df0e51033e4ef8b490ffa29ec3ff87d3135d031e026821081872dec24a82b2816334ac5b9816b0ead029635587bd0ee1014602881ba811717a40d1406992a21efa033c2d304b900965c08145004a1d145bd406580b20caa027c9d30d8500960128b71170201945bf881716862dec148806715ea013a033c4dd09b5013e445804f0e861ffc1464065970205145c088170b5e019c5b88b430522019404c873100d215bc4b281cc80d32df45a1881705221ffc0128b43102e030c185806916f61d4c027858880d3013c052858909de0dea032cb81102e2dc45a182910ffe2dec5bb8b81102e2dc444583a705ae2d0c14885af004a06d4032868d0ade2bd42b583dd06620474339817b0e6e0bac0348b77015a116c249824f049901a65b9802308021abc31e824d04be0d9a032cb711702205c2d78b7b0606019c5a1888b074e0b5c1488025036a2df40618065004a019c5be8b811686205c061806716fa23d45bb80ad1702205c2d78b7100ce2dec18180b10952088c0128817036a2dec12383030b9e2ddc44583a702b6) (q (ReplayFast.packedGroup 6 0xe1412384e701da014a028cb7516e62ddc5b8800316f62de406a804d00a22dfc3518b3f1546018435187f916e2224437784e909d6148c294822b010202642b488090abd018641788f911e60dbc070405196e61bbc5bf86a305362cfc55188f5105d01367d28b7f01aa2dec2ef8b75043a05ec5bc8eb500063e4c68982d51bd2002c0e08b711e8614b45a18f050ce60c0c2998117009a366c1408df10e9e182c5bb8dff0bea0f9c70386b7076a024c7c98f19079e3c1468982d51bd2002c0e08d9b05021d3c3058df10bea1adc1da8615100a2dd45b98b7705a20f9c6ff8b7b0bbe19cc0bd83030a6634ac0018b71036a1cdc71480611d7a048c36f880f111a01440d58fab0b5216dc7cc886900fa3b4c2698ec91106131402b85bf016a052404282e101ae0ee2049cfc704a206dc6d7864d09f6014449c885102460832028c673128a0144049844d081a2162054c08d049901463398fb9128a166c049824c809b2dc40018b7916862dcc5bd8b7511221eac1ff804d02da0144334833108e901365b8800316f203545b98b7716ea2dec29684eb0bce06d43ba83030ce605ec291874708da02341f982690d5e02a44a0824d094212940ea8299009a08a206ac4db16f5017e5b980ad05a212ec347805f036e0ff203ecd2b16e6256c2f7814f057a01f2063cb7309760be417f8529013613fa060c3270822114442540bd8bbe05ec32683030ce607a43a984e7088e112c123858f00a502ce181818a814b20b44b1855080fb37a45bb8dff07ce01f2047c4e1090101f637c888280f32cfc41587fd0ae1012e10c80c6806f06c40a2400380060a945bd4027865a00da001cb7b0006009c5be833f0bbe20a2013c67300fa000c5ba8b7b009600ac5be802700f22ddc21a84b716e205ec1378267046208bc04f86c90cb200f42368405018101f61618b7d16ea2e045bf8003142a009c03c8b77009601f411a825f022a1a44147827a80fb0ae4160800316ea2dec0158b7d16ee05ec1598b77086a177c0bd81690caa060c357855b05a6163c2ca8303100d01e60018b7516f6012c0158b7d0a1a3b2c68982d51bd207047148079088618443a7896d1e3237c45b88027067e177c10e817b1f4a3e4c78283030ce6136c24a83cf07aa0ed429984e50ea60b2c048823f0c2a112c03e84470562163c5bb8dff1c0e21bc1e986df053e1884029826f013e366c0478fc702fa06646d7817109f6134423086e91f7e25e4292888c80a72ddc16082430d0621fa025cb7f170228545bc802700962dc40298b1308f620b4415845280f3344c16a8daf0425012e5bf8b7d16f6000c19f85df02f612541658b770d0e01e45be8b7b16ea000c19f84950606177c165867302f614cc160804a80f3119411a82ee80972ddc33983030056139c3a984e50b2a060c2c78243088e10a43418840804f2cf45c0400396ea08745c08b7d16f614340298fa516fe3e4c68982d51bd2002c0e08b711e862cf45bc8e29000620f439987cb12a2279c4ea8a1516ee37fc2a0896d05920eb4013800316f22dd45be8b7b17022cf45bf8b7100a61f2c4808a1516ee1ccc0e285f904aa03a447f88fd14f6008c1b7865f04be241a013cfc711fe23f403c8eb506de0b146d7883f01c2054c57782131b3610846f884fb1c0e03c423086e91d7a25e43658f0f02fd000e7148b7916ea2dec5c08b3d1e8608740298fa516fe3e4c68982d51bd2002c0e08f0509b6035478c83cf00063f1c5bb8dff0a820f9c4b682c9075a0ed430a8805004e3c1468982d51bd207045bf805316fa2dec5c08b3d09b61a8c0018541001638a44b682c9075a0ed45bb8b790c8a3f1c5b8817b01aa3d0c2868fa51d963e4c07088910ff2027c75a882d0566205417480bd0f9229fc02580cb041a202405284a90afd009e6cd82811be2381c43783d30dbe203c44681a51f3221a42f1802708c1000e5ba8b7d16fe014c5bd8b7909b6177c0bd80d5079e3c647828e2917022cf47a1821d1f4a3e4c68982d51bd2002c0e083410bf206d412a8b771bfe15041f3896d05920eb41da8615100a36bc1098df11c0e21bc1e986df101e22340018b7716f22dc407087f9013e20b44e782b301660ba41dd81688007366c27d84610bc621a47cc8fab0356008c00140d58d462e044ae89df0c7e0aaa05ec9451f8e3c147a18fa516ea3e4c68982d51bd2002c0e08eb50a82182c30883b5041a1f2440a85f51be236bc10940a9852618a2048c3d50ce621140df8168811f059c339817b05f606d42e78b7d0bf209a40f381e10eca106c1ad80df0d1101ee3398093089a0f5420840718782010c038407785060f3c0e3405380a62e02030cde91a56018203acde9130e078a030c19d1be2381c437816a80a72dd45be8b7300ae34ac7d28b7f1d963e4c68982d51bd2002c0e08b7116ee37fc2a083e716f601847e38a1516f22cfc03b833f097e014c11b80ad0dea38a406a896d05920eb40478b7d16ee08dc5b984bf00ae1bd401583d5167e0b4404f8075002e01ec1b184410312186a03acb7316ee0b4435787f916fa12fc02b86f5015a08dc19f8b3f142a01d413c82e107621d6409d83150c0617b437b8529129202f41c0408f9b3606746f88e0710de13d413a80a9046a11b417c82bb062a1874060832f04be01ec1e08f05128a3ad437483cf1d7a023c24680908153) (ReplayFast.packedGroup 6 0x3c3c02f806510e2227c45281fd15ce2bb447d806c80cb00cc03c804716e22de45b98b7d13d6047400186cd0e6a34a46898b8109da025c6ff8b75043a366c6d78b7708fa3afc76482d51bd20704109874f1be20ad403a84f516f6122404383e71c520a9c787805f0ffa1ffc1b0800b0592080409080531f8e125435e806d0a1e19cc0a0400982962a2c032811d008e2dcc5be89eb16e22de40018b8105ae197c0048531105a20ac443806f00d501965c0814b151e2a2c5b989eb141625741bc88f507ca2a9c1c689bf0ede019203cc08316ed01b65ba821d16e22dcc39a8d291b5e04740018de916f2011c7d38b811a26020475a80f501f620ac31a806d1e0a01e2041c11316e902065ba821d16e22dcc39a8d291b5e04740018de916f2011c7d38b811a263ad431a80791e0a0b1c3244079821a0b74040807389aa0f3c0e3403396ea2dfc0198b77069e034c18c406b97020c84035826280df25745c0406b937e01965c68339106500ce023803316fa2dcc4f58b7116f204745ba8b7f0be22dec1a48003170206d4047873716ee063c035882d12c61d2410f809311de019416b83910d21019626080650a761eb4061855302d101ae5c08b7b023a00cc5ba808f0e6e2dc45b9804716f22dfc5be8b77004625740c781b50baa27ac2f88349092a23d41f2806b16fa23d44ae8a6f039a236407e83370ada0e141be8059020e0fc421a81d303a2089a035c06b105601e40c386950ebe020a035cb7b0baa2dcc0198b7d069212545bc806b00020bdc070844480d72dc40238b7900662df435e8b81023a000c5058b7316f62dd45bb802312ba2dfc0dc818f0e6e051c2ea89eb0692125403980f911b203f41c2837d007a0b9c0b180dd082a0234099843501ce19ac037872b059a1a0c1448b0f160e0b5c0cb806b0a8d01ce4ae88f507ca2dc435e8003141606e40c78b7b0e6e06d42ea8349092a0594222816d0cf21da40b181c90b2e225409980728107019404140e18cf20df2047c03316ea2dec2ea8b7116f22dcc5bf8b7d069212540238b8116ee14bc0da80e10ff211cc1b789cf06c2236407e81d90cf500ce5bf8b7b0692125408e8b7917022dc45ba83030b9a2ddc188818f02ce023c5ba8b7b16e20f0439b83890ff2273c019408f886a215404e8169046a08c41f78691011d04ee2c18124826719dc1f1808d811a08c4026411d808e2de41208b7f054a2dea08bcb710e6a344c09d40f7869604ca039cb7712ba23ac039851a81bf2dfc5bb818f01261a542b2836c817b20b431b407b823a2dd2023cb7f16ea013c5ba8b7116e6011c5bb811316fa22a45c0404796f22e0459f83cf1e0a2dc45bc8b730e6a36bc15a8d291a260b545ba82130b9200946f4874f1be2000c78c8fa716fe2e045bd8e29088625b406f85ab076a18540238b7516e22dcc5bc80251702000c5bd8b7702262df427680bd16fe2dd434a84dd0f4615d40c786d102ce1b542f88673060602cc0f4807b037a096c22384030d621a0a05ec2ed0fd611cc1ca40479b3608741e38ebf01ee03b405e8f43022e21a44078981010a0b747e380470be2137439b80d70dd6051205ec17b0bbe19cc18184a3016612540f4807b0366160c32e80bd0d1e145c5bb414592f20c9c5bd87eb11660d341ee881117ce114209dceb5040904867648256822f0b6c2f741158dfa27640ca40db96ea36bc06d410d879e2462078c84901d901f603e8b7881db3c641e786de804336bc0108b7481bf087435940db843a1bca06bcf1907a1024e5c080930aa103561e78918810b0a74042405183060142063c2d103b902d629581d308c902760bd88550566073a04ccb8116262814579894b03e5024e628854a81030a740404085901e0b74040cb8113022cf40f2407f9e320f3c0d0407d804a2dd2030c6330e81017e1e7864080a70f3c30b405182ea2202026c9410826036c207401f802e007a001c0031701007e5bb801f0d3a2f2c48340298dde026a010c2b50df1000e00182a516f500562fb80208007000c5b8801511522dfc0018051154628545bd83030ce601340598b75167a136c02f8053120200a439c882f02e602f42994053860619cc41484e702f214cc50a87ab00a5017e50a842306ad01460268b7b069207fa026cb71009a00544548002809b00545bf800300a22dec1818673009a005400184e9069a08f2028c24b16f1013626d8b7a802b00541528b7a802b01445ba8b7b16e601343778b7f01aa177c0bd8b7900062dc459f806116ee00545b98b77015a0b4425d86ef0bbe05ec0da834909d213ac39b85230b6a11b411585290102194435780990d7a124424d80c70996248c1bb82e309e1005603e80150d1e017c0db8484802b2dfc5518b77015a0b4459f84bb0d46024c5bb80ad05a22dfc3518181002a08bc03f89490d1602fc477825f052e0bfc416848f12ae236c0ef8084812708ac04988ef04be20ac416848f01f2255c0ef8b7f15461a8c23d865306de000446d80fd01360212049cb77013a247c3e040859242162a03ecb7f15462ddc16886a302f6252c4708b13029a194c36381df0322097c34580a510560a5c22c848f042203f4167853280c32dd45bd8b7316f2035402686ef167e01445bf86a30bbe05ec001829b0ce60c0c299805396ee19cc0f4844b088e1d4c24a830311ea0d5c0098111090e)))) (q (q (ReplayFast.packedGroup 6 0x15044c780090006280c5bd87cd1d6a3c1409180470f4e01dc5be8ecb1c56143437388830e3a25e4031404796f22dd410e8d9b022a37a46ff8d131a522dc45b9873500f61b4c5bb83e717022cf40a0802110a23ad416a81c10a82263c00180090f9a3c14091800714060c14183881f1b5e011c23e897901f6018a040cb75043a366c00381151bd237fc6898d2916e22dcc39a807b0da62ddc1f38b810282008442882d5038215044c788a91d6a36bc782847d024603ec0834007822a000c5c0800700a62dc203bca9117022cf45018521060a0c1c47e824e80e7148409888ff11fa26a406c4007822a2ddc1f38d1305aa37a40e085411bfe34a45b88b730e6a01ec369898f00160b245c08b3d0282008442885ab16ea000c0048d9b043a001c03987cd1d6a3c146d786b5024611f43a880fb00ed01ce5bc8007022a2ddc1f38d1305aa37a40e085411bfe34a45b88b730e6a01ec369898f00160b240a0802110a216ac5bd80730a1a3ad435a808116f61ad400882dd01da1f2409a8f050dce037c765408180223d0c2f040778102017c16e4073822a2ddc1f38d1305aa37a40e085411bfe34a45b88b730e6a01ec369898f00160b245c08141004221442d58b7b16fa3b2445484f51d6a3c14008812301da0b72008cf19079e02142868086800f2dd410e8d9b022a37a46ff8d131a522dc45b9873500f61b4c5bb83e717022cf40a0802110a200240018a0316f62de400382ef13be25743e68305060e3ad431f8f051b5e207c23e804712f203ec5be8ecb0c66143401b8e2900e5001e5bc8b75043a366c08a8de91bfe344c6948b7116e61cd403d86d316ee0f9c5c08141004221440048003084e2dec78c83cf002214340468b7b0022143478c8b7917022cf40048007096e2ddc00d8b7b067e2dd4004818f0bfe1a5418d810b0e2e13cc4e080ab00a2150c0a186a103661c9a003cfa5014a38a46948dff1a2604546f48b7116e61cd45bb83e71b362dd410e8daf000e2e040a0802111060f3c0018eb501ee01b479081c700ee18c40588eca811b3d0c1258ecb1d6a02cc78280671e421fdc0d7808d021a38a40b88daf01260d4c0d640b397022cf405e88b680230f3c78c8b7916ea08746cd81151bd237fc6898d2916e22dcc39a807b0da62ddc1f38b8102820084428800916fa22a412580111b5e3c1423e80f91e42071c3188e29054d019e07d8daf0b75019603d86d310a23ad444180fb073e0182031c63300be0352023cb81167e280c5898047154601244a9881d0e320d840338a390f11010e3578062806f2dec19f8b7716f22e0459f84950606177c3ce8687016900465ba8b7716f22e0459f8b7b092a002405283030ce6004405985df02f63e940218855006e1a94032822302d1037e5c08b3f022a000c57980091406037c3fe87ff0e96152441680f481bf2e04004838f167e04540018af316e2280c5bd81290352177c24f88f911e62a3c545836f058a11ec4b4896b12de2c141cb83c50e9a11a406f86790c1903d607a848e823b2dec08a8b750d762df45bb82d10d5e0b8426280570012000c50187cf125603942f6860303f6120c1b2813d0239010e08a800309da00245bd80430d1e195c0db811105ca0ff20a0cdaf0569033e6898daf019d04ce2d9882d10562cfc15b82a082632dec19f8b75001204540018a0316e22a4407383f9055103de75a839f12f213b46cd40b5822a10d45bd8495001202947d280b509c203dc23640b582f6048413580b4825f203c2f080a482430c0c2ef833b0c9d045608a800904c104761e0804312f904565bc802516e9021676480851d6a1b9a03acec9125e01d2086c27d16960662083c0ed00fd02c64548f0480df3b243738b7d1bfe2dec6898b7101f201bc78288a9016102964c08625011a06640b880930fc2029207dc75104c903e6764827281eb116444d40759d6a01d2037ceb500dd02061e7808081cf1fe44e7405396f2217402989890961038635a8123026a3c1437389c311663b2a003c6a9085e3afc00340df82be057408a40cf85aa084c5ba40c39f8205da052cfc104b9025e7e084b481273efc12e408f9f363eaa046cfc702f9021e41f8614810b184c30a4083907e185a040c6130c2d01e609884f880eb183c36c406f8c1e3c3a036c95b1e1d01ae11d8b7e80cb0bf40974055884a2132029c2ed16f1011e0528b80805f0b645c040218df22dd2008c0f716f5003e007801080132e045bc8b3f1a260b5408e8de9001607040018b79008e2e047d38b7b16e200247a1895d16ee37fc2a083e700ca2dcc6948735107a277c03d8eb51e0a05446f8860b1c0e17d435b83b500422144091805300d61f9c3748f0d00be01b45bf8b75170225743f38b7d0bfe2ddc34a8093031e1d5448080cf0e42055432f802f06560154236836d01be1684343406d9f8e021403089791c52220a035cb8112ba18fa032c04700122ddc5c0895d16fe1f9c1048b7c80972e045738b070a9d00260048b7516fe013a019c04b16e9002608e8b750066000c5bc804716fe2e045b8807916fa2ddc0c78009006601e45b88b730e6a04746948d1300062e045bc8b7d09da025c16a8de903822dd46d782130e9e002c6f882b5043a01d416482010242011c6ff8d9b16ee11f475f8ec909ea2dec244808700a60f9c5058fc70ffa1ffc1b08e29054e) (ReplayFast.packedGroup 6 0xd0412a81c901d6196420c8243027d002e004807d00062de42bd8b8116ee2de45a1800716ea002c1eb83db10b218f4334841a8017003c5bb800716f62dd439b802305a2002c11a86af064e017c5bb8b71000e2dec5ba8737001e008c02482d1001608d4357805516f206d42ea84a509422f8c49185970cf219cc0bd82e30181017e181841480172ddc01180ad16ea0b440078007036a2dec2ea8b8100fa000c5bc8b430016118c0c180510d5e0ae4160815b0486091434984af0b86022c4dc400b80923d0c5ba80231a260b545c0807d1bd207042a0800b1c5225b41648b7707ce37fc6cd82810da621bc2d58f19001e3c141e782af00062de45a1800701b6220c1e986df101e0b7402f8859095e18f44a486690e8d017e7a182d11e0a001c0da8b7b0e6e17540048b8116e201f40018a0516f22d0c02a8277024a093408782fd0192129425089230b2e17cc33c8eb51d9203e4060862f05c6035c030824900a5015619380ad16f22dec3c284670ce61142024cb7716ea008c168800f000e2dec39b84950dde160c02482350d5e0d8c19381690312081c04d404996f62dd401186ef001e001c0a3849507aa2ddc00a81b50e6e17540048b8100fa000c5028b791686015423182150572012202ac49507aa04ec19382770f29008e68982d516e22e0403e8de9038215040058e2912da0b245bb83e71bfe366c14086d310de16ac78c800f1e0a0f3c1578b75043a001c5bd873716f22d0c5b98d290e021cd423083d30dbe008c0078b7716ea001c0da8b7b0e6e175400a81470095008e7a1880f1d6a008c16e80fb1e421fdc029839f01ad014e0d68033013a3e92024c2c316ee060c0038b7b0d22083c35785e9045e09140d18766801f001c5bd8b750e6e2ddc5b88b8100fa000c5bc8b43001214b44a88667009210dc11a800f16e5012e24a83030ce605ec04884e5042e1714028400f801e13344a4822a80932e045a18009140a2dc44a88af30d0a10c403440478e8e02a2021cb79004a2dd2019c08f0c4a030c0cc8171012e3eec01981ba806f23d459b89e1033d00ce14e8f92800f002408a8003006e001c03b8b78800f2e045bd803316fa143468982d5022a37a40e0854100162ddc1f38dff1b360a04369898f05920eb47658009167a00dc4ae80a716262dd410e80070006280c5b883cf009e3e945bc832105de1f3408f804b060a0c1c7828677103e036c36d810310a213d41e9808300862dec5be8b7716ea001c16881150d5e0b842628057006e00240018a03067e09e407280a080873d0c31f87551d6a2774695840900ce38a402f8065025d00ce0048115006e2574003800305222de40998b7516ee2dec37780d305a212541ea804f015a0324035819102b610a410381b3006602fa01bcb81022a000c5b88053022a2ddc1f38d1305aa37a40e085411bfe033c369898f006e000c5bd8b7100862df4765850d16f2011c08a8b77006e37a46ff80cf0da60f9c68982d5038215044c780431d962dec5be850d16f2366c0098e2910de012459e800716ee02b45ba8115000600244a888b7086e08d428c811d0fe1012627a8f050f9203b403f871d125e036c44140479e8602cc4078eb51e0a03c2021cd9b022a2ddc1f38d1305aa37a40e085411bfe033c369898f006e000c5b880db10a22de4023800711ea2cf400481150006280c5bc80ef00920cc40518b7515460d5c5bd811106d62ddc02782d107aa38a402a828f008609ec11a866480ab344c6cd8dff022a37a406d8b7707ce220c75a82d50382150406786d3131e214435a8daf16ea087401b806f00ea041a023cf430166203c78283d301d900de5c08115000600dc0298b70806f2e0401b8f431a260b5408a8de9038215040058b7707ce37fc6cd82810da6263c1648b75000e013c7d283cf1e32000c0048b7b16e22cf40238b7d1d960eb42868b7901663ad478288150f9203fc2f080a50fee036c0ed8f20808f2cf408a80090006280c47a8357147628f45bc80ef00921b14416828c806f2e0475a8b7b008e2df42868d1305aa04546f481c10a82002c5bb83e71bfe366c14086d3131e0b241d68ecb006e0f3c78c8815010e0b7407681350dce036c4284047806e04545bb8b791692344c16a8de90382150400583e71bfe366c14086d3131e0b24004800314062dec47a80ef00923ad406d83310d6e214435a801105ba03b40918f0515e6226c1624037806e04545bc8b490012000c50188f506ae03bc0248331147628f42d882c4806f344c6cd8dff022a37a40018b7516ee2de45bd8b4901b605ec3398b7d0a1a00ac7658b71092a0a0436983cf1e320f9c75a80370196048471484350cf221bc373888312f201b479081c70c623c144e188b7004308d402a4007822a2ddc1f38d1305aa37a40e085411bfe00240018a0316f62dc45b98d290e6a01ec369898f17022cf40a0802110a2001c02380630f4e020400481150006280c5c08b3d0f4e2df45b88b77013e2a440398b7881032df47a1850d101e3ad407080ec80c7011c5ba821d1b36001c08a8de91bfe344c6948b7116e61cd403d86d316ee0f9c0a0802110a20b540e08541131e2dec0408b7d1d96143427a8daf08fa24bc09a80ed00fe01b471482a6808f001c08a8de91bfe344c6948b7116e61cd403d86d316ee0f9c5c08b3d0282008442882d50382)) (q (ReplayFast.packedGroup 6 0xb143398b7700c210d417b826c80132dec5ba802100162df45a48011003208d40118049103e2ddc4d8863d0012006411a80210b3100260048005000e00a4405811f00ce01742fc85d5089e1a1c33b8b730db6031a00ccb75003200743a2800d027100760108b77003200445a48b7f054a00dc2a486770e29006600482ef000900460208033000a0f742c2400b91ea2d2401e800516f6129c34f81390082002c00682df00be011415f817b000214fc3c7805b118e17045b9883509ee022401c400b80a2000401e800500a22ddc2358b7f16f6128c5ba818f057e002c06886a50d41002e5bb8b75007a23d45a4800516f6129c028804f16e6004c0328063027201a434f800b16fe2ddc5ba818f007a00145bd806d0d3e2d2447a84a700a2013c5b9801300ca03342358695027201a402083e50d4630141e5898d0d4a0164553816d0076158c48881010406144402a899900a60b14329815705e5002e20f8b7516ee11ac5bf869516f6128c0088019003a05e400582950a5607b40fb81f5006a0632008cb7f16ee2dd40c7869516f6128c02580110846176c300802d066500460368b7b020200c4079803b02120042032c00516f61d145ba404f96fe013c5ba4051969200f40028b7b0272010402d8b7316fe2dd4027403d80de23d45a4805100ca00f2037c8f51692014401e867300de090438a8b7680df0bbc5bf82a516f500f60048007007a000a01fc2bf043200fa025c04b16e100be0178306805300a4003401188da144a007c00f002101b60078010801b00345c0404380862e02034c069170101ae2588b8080cf0d1c5c040658e462e02031c4ed170101862938b8080bf06a45c0405d83de2e0202cc6e11701015e3dc8b8080ab03f45c040538cfe2e02028c22d170101264168b80808325445c0403794162e02017ca1f1701008e4158b80801b25445bd8041004600345ba4023804623bc0298b77142a2cfc017803700821fe45be8aa311ea049c5448a93081619fc4428b7311e20ffc29880ad046a20b416b828516ea0004263836903f207c40f54023942a2cfc020847b0a9e008c415881f000225dc4d84037808200dc020800d16e900de5be8001006d01065bb80550786285459f87f90a3a014c4a887a70c8a00bc5bd8b7d0cfe0bcc024804100a22e344ea89bb11fe23f4162836f0cee015c2b8404985e6254459f804880af025418188e502f202ea028cb3f15de2a4c4498556809301240288b8d0dba273202acb7700a62cfc50a87a716fa26b45ba4053800a02640014051909e22140244043812a010c5bb404b893a0412024c16109bd011e007801080870afc0ba845d0cea20e2000cb770042000415f8095106d00f60008b810ae62574095836f0d7e0962000cb7116f60024002801100060d242ea8b81140a2c4c4ae8b75036a2de42b98b4303e62ddc11a8677092a1b6c00085f9007a17e40da895d0baa04ac1b786870d7e19541c2839d07e100f601e85f9069212fc062822100ae0b441e081dc807b2dcc4ef844f0d0e10d40b486550a02064c0c1805114b6083c1f882d700b204b4298811b0512235c2a68a6f0b1500060018009170228140028b1312ba2de40f98677013200442b9823516ee1b6c5bd84951686008c1838b75036a17541a48b7d025621e41b783eb00021afc02e837d007a0f5406e804316e22dec24a837d0cf2017406e81690a02064c2d1404382d22dcc0c182d1015a02fa019c95d170100a60028b7b12020d043ea89ae803f153c2a4823511de007a012cb810ef21a9a011cb8112ce20b42a84021801e004200ac423152220c45bd838105c205d405781c304e1000e0018011800a0984004400f84722dd2005cb7f0af202da002cb81167a002c5be8b7b000e003c262834116ea08840028b710b3e17e4074825516f2003404f8b7705a2241c3578693085a05a40928553026e19c414540058086000c78c83cf00163b2c5bd8b7d0a1a344c6cd828105aa003c5ba84c5000e0d042cf831516ee17e412a80e91c52198430885c90e9e25b411082a31bfe010c6f486d310de13d40438b7900ae0b440ee80111e8600745c08b3d0baa0d447d2800500163b2c68982d51b360a042e4874f16f62df40078b75098a001c1a08b771c5225b411082a31bfe010c6f486d310de13d428681351d6a1b9a002c0ed101e0b7406d8015000900465bb80ad05a21bbc23680bf031200a2007c00f16e22dec003800b16fa0d045c08b750bf209540da8b79004a00345a18b7702f612ac073809f06be0acc00882e10d11001678283cf16fa14347658f191d6a1b9c38e8f210fee260401980d712f2220c39f82b105c20c3c002858d09861d741db84a50559004600381670ce62dec023841a801f00845b88b730e6a34a468982d500f617246cd80790cb61c045ba821d034e0b2400583ad16ee0f9c6ff83cf000e06d45be85f916f60d0412a85d50a1a3b2c5c08f19001e3d0c2558167167a2de4714807d023237a427a801108c224bc09a80ed101e0b7400a8f050e3a3c843fb8daf022e035c0d68053006608d4118846d1f4a120401e83590d21008603e8002802b02cc5b8400f96e22ddc0038b75036a002c5be85f916f60d0412a85d50056051c5bc8015086a00940bd86730096003c4e186070cf20082007cb7b060619cc24a8007028e06d40058b7d0bf2) (q (ReplayFast.packedGroup 3 0x40038095057e005400840138002004c24c8006802719dc5bb87cd006600040038095004a2dd4026815905cd004653f830912a50016004800b16fa2dd400784b7000a202c5a48001057e056400987f90e1e2a4403588c30c3e2dec47e89a901d20954008401396fa2dd4002800f012a12641ea84b710162d2400c87fd0ffe227425c804316ee006c009846b003a00fc0b7801716fa2dec038873d04f2038c05c8026803b0c9c0b48057003d00665be8159057e00044058b4909b22dec015804500322dec1e08300803300645a488ff11fa26a4008401994fe108c00c82f7050d0066325816308d62dda008c037012a) (ReplayFast.packedGroup 2 0x5bc8b770002002c5be811316e900060008b7116f604e4006874516e900060078001000619cc38a8b76800300240058b7d16920014019804705de066c11a8013000a0c14017881f05de08d45bb80471692202c004800b16fa005c5bd8495067e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800100000404000040000000004002000a000000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800100000404000040000000004002000a000000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800100000404000040000000004002000a000000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 85, 87, 101, 114, 154, 174, 182, 204, 219, 235] 0x8000800100000404000040000000004002000a000000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
