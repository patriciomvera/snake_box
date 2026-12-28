import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x106a0b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xecdd2254)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11de34270)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x107607262)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1408d0)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x5602c)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc3d802fe)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12ce52278)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3545a895)) (.fork (leaf 0x15a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11161b434)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe05b924c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x144e82502)) (leaf 0x3d83f0780ed1c83305606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x102a03) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf45e1258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x125643484)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ce12266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12581a)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13ee76282)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x11620c05803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x101147) (leaf 0x101dfc260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcb58f240)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x133e604be)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0xb215422815) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe65c5250)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149e8c288)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021e42c839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10313d) (leaf 0xf05d9256)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11b806)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121e3c272)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x110197) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd65a5348)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13be70280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x73066)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf63ea)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc758730c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x130e5a27a)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215429845) (leaf 0x11462126a)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe35bf37c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1448d8)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf85e925a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc05792f0)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xea1cc32863)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x134838)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdcdb2362)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12e25449883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e003fe)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xcf597242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1378be)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1298a2)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021e43b859) (leaf 0x14785e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee5d53a8)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb5563234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x102159) (leaf 0x11fe38270)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x108e0a264)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd4da2246)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e280)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x6604c)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfcdf23e2)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13d8ca)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b452825) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1358ba)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x145e84506)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x10ea1b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12d82a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126e46274)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2844f89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10de14266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdbdb035e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10716f) (leaf 0x140e7a284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12222408809)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd212423809) (leaf 0x102dfe3fa)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcd593242)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x134e624c2)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x117e2844e)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe75c738c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14be9028a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf25dd256)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xb956b236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a844)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10ae0e41a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd85a9248)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13d673282)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44680d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xffdf83ee)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x120890)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x132e5e27c)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11562326a)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xe45c1380)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a288)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12e8ac)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13c848)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x110619430)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdedb624c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x142e7e4fa)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xde13c1780f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04262)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd159b244)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x137e684ce)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb155b2b4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11be3026e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14685c)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10c177) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xb4561234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11ee36270)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x132834)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x123896)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x5b036)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfc5f13e0)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12de54278)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x111e1c436)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x145683504)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf55e3258)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125e44486)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10d613266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x142854)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14620c11803)) (.fork (leaf 0x11018f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd3f8)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x121812)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1346614c0)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14585a)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf15db256)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb8569236)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x122e3e272)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x124898)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x141852)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca15426845) (leaf 0xff5f73ec)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc8589310)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13e84c)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba15429845) (leaf 0x114e2226a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe3dc037e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689288)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023fc60881)) (.fork (leaf 0x18622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf95eb25a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc157b2f4)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x129e4c276)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023c440871)) (.fork (leaf 0x13e25c4781f) (leaf 0x154878))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10fe18268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b3364)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14267d4f8)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13625c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1318b2)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x122894)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1376674cc)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc738e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe9dcc252)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14d69328a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e434859) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12b826)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb6565234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1398c2)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15a29416825)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10960b414)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd5da4246)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13b66f280)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6a054)) (.fork (leaf 0x13623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfe5f525e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12fe5827a)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x113e2026a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x146685508)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf75e725a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbf57723a)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e615266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15222414809)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1035ff3fc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x13666527e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x118e2a26c)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe7dc838e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba56d236)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124e42274)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1338b6)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd95ab248)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13de744e6)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c868))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x130830)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xca58d240)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13365f4bc)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1288a0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14968b288)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfb5ef25c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc357f23c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12be50278)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1da3345688d)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110e1a432)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x144681286)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x106605262)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd1d9c336)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1386694d0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x138840)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14ee9628c)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3545a875)) (.fork (leaf 0x108177) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xed5d3254)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11a804)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11e635270)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10760740c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x123816)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x5a034)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfbdf03de)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d653278)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x111e1c268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x145683286)) (leaf 0x10f1ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x104a07) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xba15426845)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ce12422)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12589a)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12620c09803)) (.fork (leaf 0x10d18f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1025fd260)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x13466127c)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe65c5388)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c516)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10813d) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb7d68236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12263d272)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10a60d264)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x124818)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13be704de)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x79072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca15424845) (leaf 0xff5f725e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc7d8830e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13165b27a)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x114621440)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe3dc024e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x147e88288)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 43 3 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf8dea25a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc0d7a2f2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4781f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1348b8)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdd5b324a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x14267d284)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba1340e80d)) (.fork (leaf 0x13625449883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd216424809) (leaf 0x131832)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x122814)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13766727e)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11a62d26e)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe95cb252)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeedd63aa)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb5d64234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x139842)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10960b264)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd55a3246)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12f82e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc658523e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12f65727a)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x107151) (leaf 0x11361f26a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x146685286)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x110a1f)) (.fork (leaf 0x1021fc3783f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d88a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1035ff260)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcdd94242)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13f8ce)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe7dc8250)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14be9051e)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12c828)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb9d6c236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13a8c4)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x17627c4d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x133836)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd8daa248)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x13de74282)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2444788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1005f93f0)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc9d8c240)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x102169) (leaf 0x13365f27c)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x115623444)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x128820)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a512)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfadee25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc2d7e23c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c8c8)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110e1a268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdf5b724c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x143856)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04406)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd1d9c244)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13866927e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xb1d5c2b6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1468dc)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 21 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xee5d5254)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4d62234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11f637270)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1328b4)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd45a1246)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13a66d4d8)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5d03a)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfcdf225c)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11f80e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13583a)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12789e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x145e84286)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbdd742e6)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x126645274)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10d613424)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdbdb024a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x10616f) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x18620c21803)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb212423809) (leaf 0x102dfe260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x121892)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x134e6227c)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe75c7250)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14b68f28a)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb8d6a236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12363f272)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ae0e264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xd7da8248)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xffdf825e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x120810)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13e8cc)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x114e22442)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xe45c124e)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148689510)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12e82c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a64d276)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x110619268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12689c)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x142e7e284)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x105603262)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd0d9a244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x137e6827e)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea5cd252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14d693524)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e434839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x12b8a6)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb6d66234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12163b272)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x620bc1682b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x109e0c264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd5da4346)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13b66f4dc)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0x19623c45883) (leaf 0x160eba572))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfedf625e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc758723e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13065927a)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x113e2043e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe35bf24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x144858)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf7de825a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbfd782ee)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x128649276)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4d897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdcdb224a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x103e00260)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xced96242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x136e6627e)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c6b8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13783e)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x129822)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14c691520)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf61cc3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbbd702de)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x125643274)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10c611266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd9dac248)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13e675282)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1308b0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xcad8e240)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x133e6027c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d22a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe5dc4250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b514)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfb5ef3dc)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f2fc)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12c651278)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11161b268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x144e82286)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x106e06262)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd259d338)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x140850)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14f69728c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd411986fa88eb211440a85bc88e70a842bf84c5097d11c63fc87ea88df211408981c488db158c2b3844288d713542a044698542131427984be88cf194c37a44618dfa238c37d445189d21102227c7f70f7e20ba226c7f90ffa0bb2225c7610ec609c2224c7470e96217a1fec3fd10462112221c7050885111e39d873510bd111621a86e108871c2413a427d84fa09ba037c06f0b4d110626a8763097d10fe2a588cf0a8910f6422885307b201840dd443b81ca039c139443990061fe41f0443780f220544224435909a1b7411c86e0886720fc188806d018510c616782cd04dd10be18f86ab0e5910ae15982b904e510a666b8ce687330e6458b442787322c52208c3991625103e1cc8b1081af035c513440d81ae2892205c0d71445102606b8a20880f035c50f430f861e2862202c30f142d100e1878a1488030c3c50943ff861e2842190c32113f50fce19089f887ab0c844fb43cd864227d21e5c32113e50f161b9899c87830dcc4cd43b786e626621dac373132d0ece0f1897a86d30da44b543b186d225a21b7c36f12b90e3e1b7895a868f25341c78347127d0ebe1c7893a875b20e432343a9907a123a1d3c83d08c1097e41d825e821720dc085425784ae213a1d2c4cf0a910e7e2a784c70a510e7614e847b0d6e11e21cdcb2b0caa2cb21cccb0b00022c321c8c9fd099227fa1b8c5cb0b9a173c2e882750d461a9442f436780da01a21afc7650ece09c21a4c8410a5614a4347828b007e20fa0afc15f0a550c8e424828d00b20a52190c9ef054227c2187ca0d141e0bf626d885083cb27f444689fe81af286c1658a1c81a303444e3400b8016275c4e381e500160d3c1b989d701ae26344ce89af001627644db89c083cb268444389a281af271c4c1887f1309002e1c880d706e6267c1a7899106e226041b4897103ca0c3c190832306920bf40058ce519c62402005c00b121d0bf617e891c86930d7c4934323869224d2190c32312890c3e187895483cb0d9c4b140d786e60d3c0f1836906de26cc4da89a1134626744c6898f130625f44b5895d01ae0d1c190893d127e24e449681e51255035e4a680d7128d0e464db89c4871f0e3c494829912550e3e190892c86e7264c1648994869f078c1b8897e83c70dcc1c7834f068e0c844a78951129224f449f8939125a078c495438f86de257a1b9c36912d90dc61b8836f06ce25821b8c36912dd0dbe4ab800312b10da64b2829d12cd0d9e187834f12a50c3e191830f12850c8e1a4832312650d261af834912490d7e1af836719c6338447f4367801624321afc2fd12350d3e187834712810c3e191830f12610c8e1a4832312450d261a4834f19c2337c47e434f8016242a1a4c2fd12310d1e1878321125d0c3e191830f12410c8e191834719be337447d434780162422191c2fd122d0c86187891f06420c8c66d8cd911ed0c8e005890486430bf4489430f861e0c8466e8cdb11f10c860058906861f245417ec83b1221002e41b89028013002445d800a85f7002445c800a85ef002445b800a85cb002445a800a85bf0024456800a800f0024450800a800b00144378006859700144368006859300144358006800700144348006800300044338002854300044328002853b0004431800285330004430800284eb20f441c885a84e720ec41b885884e320e441e885684df20dc41d885484db002c41a800884d720c40054269905a002a133c825001509963ec800a84c71f5c005425d8fa6002a123c7570015090e3aa800a848319a4003423f8cce001a11ec665000d08ee33180068473198400342358cba001a119c65b000d08c632c8006845f195c003422d8c6e000a113c6350005088e318800a843318bc005421789ca001a10ac4e3000d081e27080068407137c00341fd89ba001a0fcc497000d07de24a800683eb124c00341f388e2000a0f8c46d000d07be235800683d311a400341e788a2000a0f2c44b0005078e224800283c3001c223800483bf001c222800483bb001c220800483b7001c21e800483ab000c21d80008373000c21c8000836b000c21b8000835f000c21a8000835b000c21980008353000c2188000832f10440044195881e00220bbc40d001105d6205800882e70edc0044171876a00220b7c3b3001105761d8800882b70c84004415984e600120abc271000905361378004828309b4002412d84d60012095c269000904a61338004824f0994002412584c60012091c23f0001048611d8000823f08e4000411d846a002208dc233001104661188008822f08bc00440fb825a001207cc12b000903de094800481eb049c00240bd824a001205cc123000902c60908004814b047c00240a3823a0012049c0fb0001024607c8000811f03dc000408d81ea0002045c093000902260488004810f023c0024085811a0012041c08b00090206044800480ff021c002407d810a0012033c08300090196033800080c70194000406180c6000202ec0610001016e02e800480b3016c002405780b2001202ac0570009014e02a80048053014c002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1de442847818f022142212c2fb0849031e063883e89330b2424c46e38dc6213236fc6df10990ea603d83a8848b000412246e18dc2213234dc69b10911a6634c8848867b0cf442747cd854203f2175c2eb10990bbe177884c85e30bc442642f585ea2132273c2cb09cd1eee14e80688197032c41f40c3818620fa062c0c5107d0326064883e851b0a3442447a9853200aa145c28b10910d161a2884e86770cec427479b8682213a19fc33f109d0d0e1a1884e82d705ac420416582ca210202fc00300bd05860b0884082cf059c420416982d2210225fc2a1097d06fe0df88448383070442241bd837a211211bc007046d070e0e18844854f0a9c4254295852a2122149c29310910a3e14788488a5314a442045238a462102349c69310911e6617d882e8d2f1a5c42442af855e212a152c2a510951e263f788528f0b002441945a78fd2214a293c5a7108511e63f8885288b31fb4429442d8fd6214a1edc3db10a50f5614e8478876f0024216403f908213b43dc8526807b00fc01e884908b221021b7c3d506de27944ee89db01da20fa1b7c3b7107e26dc4dd836f134202744d1477f844207ea3b4cbcf0bca2f423b3c5f711ae17ea0b1c16310811d96140828304dd1d5e39388e50e59138652e855714bd10fe1c183970f961382194c32904dd0e962a783a483fb10fc0fe855304e91d563e5874f8f56239c3d1467f8cfe252a1f8c3f119551c6e1f88ca8876f0edc4e8465f8cbe25da32dc65b130d1c2e3e287aa8d2b1a54424470590a2321c3e68c8885772dfc15d8b808ddf2ac42e98ab28dd32f3c3858bd08dcb18943a786dd8976036a36dc849051a04b414746d98cf61ca2369c55f032609d4365c00504e51b26578862515dd1b1655f8ac115622acc552889f153916f62de884485230a4442440c1907e030c44080c08d6f1cf439c884904f20a32359c6210be91aa625085f48d4b18142fb46a390920a54348c87305211a3e12a884c8d0f1fdc3fa885e89ff213c3fc87fd109a095419e44fb888e1cb2279c7070e06217a23fc47f107e032c43980c688a7213c12a83ef06790f061d1813506f50ece33a84550d250dce27984fb04e10d3e0d381a504dd0c8626c8540861f0bfc385884c85570aac42542c78a16143413841e5909e0c941c1833c83c70a6422940d78a0e13fc13840d18d6e1acc13840cf96fe0b1c5c040a98e5623ac393400b83ca1a1c06b830f06d2282c19083c10766002c0f1834f06e627ac4ed89ed134226dc06789a113b625cc054883e819f25ec4c780d11342276c067898281a326744c5899b1362270406889d287670ecc4d589b7137d0f064db83c11382275400589ec8d0f143c51a41e59492291c3438a3703ca28e2343c369140e101420683f38a1e28ca1b4c3f30d0e0edc4ea83690782270a343c9e9076e273c4e389e713ba22244ed43b786d226dc4df436f868e269a1b4c347076626b21a3c3b70d0e1a3c1b4836f0cfe0d1a347c65f12f11a1e32d89888cff251c02889488cd32bf40038afe8ccf2ce40028b3a8ccb2d1c33d8b488cc7302c3a78c0889bb213c63e839718fd0fc642784dd194e0fc465244dd89ba214a330ccc705f633221e2cccf001233421e0c3b313620f1432d834f13190ece1e086610cbe0eca330c65b1315197e4b9884312ea123c41f450f9452143c515439b873621420ddc1bb1089197642284d90c36171232dc98300f6261224ac84509b2186c24a4659859209ca1a6cc5d069a317a0fec54103fa151232bcab1156617844214655832605820e2c1c510890fc61f8884e87bf0f7c429464790a620443ac87e88a4b1494420463990920a54191884f068a0cf40ab80f704e50e1e1bf838710b918de3028609107e210401d80c48c6b213c1c283270679027e04f80a104dd0cbe198832f04dd18c635086a904e918be215828e8c5b1b74426425987ee096419f4397872e1eec42444359092213421a86dd04ae0eb22b4c51b02ce22440b0405180a2212a2b3c5690ace217a246c6cb0919186633682708c1b1b24336872889bb329465384dd0ff621322f2c7190e2609d22e3c65310a116ee3c2878910bd00b6016883e8b731d743ad827085530aa442545b794c629e22dac6e5109916ae37f88c50df916a61a9885c8b4b0894071459399220b94649458f8ca61de22c4cc5d18be1e3c3c882748ac708a4071456184ea190c372455d8e9a11822adc87d01b915365d18bb685bf305c16f8c188a2f32c428b454b844a03722a3c8ab07c114de2e388448a5f0c941ed452190960e8c15444c1898232ea28bc4c119710bce179884c89d30bdc42f447389d2135423944ef901a201442f44e58efe2142271c259109d138627b87aa896b12d442244b3903a12ca179c2f1114e0bca26fc8410a5e14dc29244dd994a0fdc65344db8e2a217a260ccb505ee32da25ec66d0d9218f431d44b98b1e163413844b5902612ce26c85bc895f1b1425741f983f209d2258c4ed0f5d12be361827084bf097c256c65510a112ae403880f10bd12a61a088a70685072e55881cb15651116222884c893b161c2fe44978c4217e224ac8450b0e204c2de448d8d9209c2156c2ad1095104e17b841280f701ec246884489270f74429427784f609dc137448f80e611fc426427d84fe09f2037c06d00de1fe442644859082115c2a9852a88ef)) (q (ReplayFast.packedGroup 6 0x31246284347936e0d1a1c7c429007a0e3a480cb8911ff2d7c5b9456594ba159452f4055818e0154061418394ba060c52f48fd908209cc423803502d508562678781042a1522240c70909021bea47dcc3d18a1230e19084d9118523e652e855f14bd23de5438a8e91db1ee43d248eb84ae07c2473c0770129239658c84e31635234e21d80c8862f2fe418b8bfa91a32c6412b8b1a83ef1bfc0fb86f4919710ec06248c989b21f2c19088c383d2152245cc5cb11711a6645e869889a321142e684d0917f12fc13848bb844a036245cc5d110bd22de5e38bdc916b01ac3dd41ef8a4607bc29448ad8f661edc42f48a7891216f201fc03f11961492450c7cb064122766208c5518cd226618782729127173c13a48918f7213b43e587a6911f2a3c55246958d2a238434b456188fa1b9a10bc845099a17342e24203842e080c2e241f18d2607c434d4445909a1114221847d0ac1200e1c283c087ef200c1fb884c911b21241c5803b05192226138850103c5134626885c4910f1ec43d648838c0a21fe27585fe86530fbc194416b90820594445816a90f3141409f85f490e717d446985fa8a03140427e827090df04ec137486d89ea13c4138486b88aa078a3afc75f10a121a614788a50525219e30284f70bfd219629b88d10b85218e0cc80fc80e701cc41f432987ee10b2193c327065121862fb85ff033a1874422485b834606841374859849a091210fc625043e17d242bc24b04de040c19681a110ab04543e6416182c2223c0b1484782f605fc139483d909209541ca828c9077087c100813103f50fde1fb884e8e8b00c40a787a88937126c1ea4317862e1d1442647418cf21c9a189c7410e7a0c4c42647418e822122322c73d0e72212441f838b00760a3a12bc2570c8a212241cc4eb0c0a17f2227c501094a17d217dc73f05f6183c2274837907e032c43d80c4906b30e4629483398723132207cc2b17fe103a417cbd517d120ae5d58bc490532eac5df47bf970a2e6a3a1cb5b16dd100e5ad8b74876b0ed420146d3956e2b3233fcab715a519a65458aa08ccf2a2c5534491892229e21e5c3cb14a9199651e8a548cc30f2c527465f947a293a324c5930cfe2b3a2c9c50f0cd22ae2287c4dd0cce2a8a26ec4dd0cca2a3226ec4910cc229ea248c4070a1e2992203c3cb080e29421b3c29d002610c41b343cb87fe0f2c51f4151829604d40a886a5108100ae007800d0532012c13b802a88cb15640c586d28847183c17d87430f7e20044174421905612421d7c82b08c90eae4148648821b0eac08641d9884607621adc42106b50c262108308868f0d1c4e583af0cbe278a1ffc34707fe164c4e643f189ba0fc23ecc4dd0fb11b2636487d89063316c636482d98b231b2413cc5b18d5209662c8c6a904730cc62348219866311240ccbf5084d203e5e68be2901b2f2c5f1480b979a2f82403cbcb17c120165d18bb88ffb2dec5c847fb96fa2e4a3f8c39b16cd0e6656c83988fdf2b6c1cc47ed955e2b0a3f5caad15851fa65578ac4881b2a0454b400b801629c2202c00b14dd0d1e2028347135110164d289bc878b32fc1e243f3997e330a1b4c36914b10ec61b48a5680170da40058a5a86df0ec452043698fd20fcc206840506de0da450447e9876229123eec3b114850f1666083c4898332cc26043f199460fc23eccca107e11c6e64e871a89bb31ec26e46c998f2137232dcc770cb5198e63a865a884f301c2134411980a104216fcc0305be198c60842df85be307a1cdcb290735102e593840a88132c8c2044403963e100a1cccaed073110065758400879b2b9c1e643b595c60ed233fcab50cd32a7c333ca890ccb29dc330ca610a1f2934203c3cb14750ffe4f083ae8797197c287840707fe28044ef83ca8a1f143c516465f9392164e4d289b8871f24e41c74429926e0e3a1e2c429078a198466643c5878a3352214c4290b2619846654593878a334a26ec593191e137464245938b26326232dc65b191a1374641465b8b26325a213c4270cc63052213c2df1845104620886631825104616f8c20881f103c3318c0e881f0b7c60e439b881e10441cd8b368823199c5a2440f8cca2d4a205c40b081e0e6c59a440f8cce2d0a205c66516a11026204840b07362cca205c667168110263328b4e8807100c204839b166110263338b3e880719945a643998732100c3648afa880719a45844401884e10043648af8880319a458343cd88220f343648af6879b19a458243b5881e0ed43648af4876b19a458143b18762102c1b78a0508050ec62878a30875f0ebc2048401079a280a1d7c50f145d0e3e1da865b0cbe0ec41c783af0cfd1f5e01e883e8cab2fec5fc865517f20c4c5fd46558e7a213218fc31f109503f61508147022a03f22d7c6210d5101a614e809700f201a22d6c8410072195225ec00109790e7e1cf884088830a842204451854211421cec4a30af20e721f1c72911921cc21a0c8430b5e23042d64157909e04b40ab834087bb214c1f1889d07b9156e2ad80e0895312a442744738ec611ca04ac2c901290f861f0885287b30f6442947d587c6214a2e2c5c5108917062e088448c6716bc42145c38b8621122dfc5bf1089001e00386328a5714ac42042ed85da213231dc0010c751dee3bd88508f071e0c428477d8efa21423e9c2f7104d19ae002866a8ef3) (q (ReplayFast.packedGroup 6 0x171e0a0815906890df6330883886cb210c2bd836506fa1f320b7c16f1086259c41f857b0f9a0d9419e895705ba0c1c181416f82de129c41f89670f9a016419e834310e20b740a080b911a505be4b388430af61f340b78766860f129c4b180c68127024c1838843108204ec338857b0d4a138c4b086bd05421294251827106be171c31d49618ece05bc1ad46a592da2102183c09310820c1c4248255109d0d6e4b387cc860f20fc0adc84906222232049c979012618144214093908613dc2fe8625060e1294251883f094e1af41ad80930276023c4ad86610376065c03d833d08a60d0c16e8141109203ec1398907000601542f2811d02b61184428435b89ee17f4150827106be19dc1ad808d067a114c4b0884886b71f341be84c9109e040c352835b0f7214a429887ae8d4b1a9413949798af6210a4bbc65310a125ce329885092bb20fc01b831101911a960a0815906890d6e424803706730c444a7430789ee210c2bd86a482b70c7c42580450552056c161885c860715ec302876685c31f2c12fc67109610166049808d00b105be049808d10861814304805980ae05a4052895680a701cc20f841508360ef41e783c907a60f441b1836106ba097c3e6835b10820a8435e837d12ee129c25084a5094620fc138805305421f341be884312de128c252827102de0534139805912ba0d620b7c2e1109d014e421857b109e0e0c19c82e1109221444b9814d02de19b4408844b0aea09cc21d8303089a014c37c8497060d25de420896f108618143b3430780f60382170c6bd07060ce442488510cda204422587f3089a125c42582a9060e0b824b7c57b10850df6080884e82df056c0b7885c84bf210c1ad88410af60d944ab808d109e0e0c1be884912c20cfc4b886bd002e0a8412f875712de1cc24bac4eb09210c1e022830692e7194c428497186261ce4176496f894a128c30c49618d7a18142bd82a109c621443b384a50946257e138844b0ca62566336863a92af0234139814102b20cfa1b2c11112b621121adc385109d0d66253896301950c26104894080e70d940394307825209ca130c6510df1097e4258177003a006c001831f008a0a94154825f057e2144130830906b60c1c1ac87910bc90b8642582ab10ee0aba039c2e1077a0f3c4b7841f077a0f3c1e483d300e61014420813b1086182402b8103109d01ce170807312b20cf2039c95705c201cc427833d020a149c3ef87db12c60b84420896100e60cf442781050c660234421800312bd25be427833d068a0404468496d92ce0cf24b5c61b089d25a6408885092cf040c427496590221fca4b1c0e7107d257e3b384a712bd2586022884a92bf13ac24888390c4a198407180dd0bb601ec18f847692bb047408b81c312b7186c41c49598206213a4abc57b10852556420810902cd01f606e807d01b10426084884e92a712942464575902212bc3f9423d8d3607c411e8274833f15d40cf88448187204c2d340838186020c062419394ba297c0c5819304e525462268255109d253e424825507060a324a6c163017a05924a5c849049e0a52472c0e901d62172468c15904e5206631088828a5f214c1f7852e87ff24641ff46618c4a186c0e1449786260c7c39844918942125a1c8c2cb04e90e3e1c88a4b107e0e3c4db86610b6e247c2484317862e2062207c8e5062e103a16fc31705bd1f761c887dc876b19541da44098caa10222c9c39111a2164c569440b8caa102a3f8c6550fe10ec61c883b086df0e441b743cb91a20e441e5436987220da2287c39111a2143a4a4c8d107221982324c39111a219224a3c8d10722164c56647058722234424844078722234420343ff872223441ff4347872223441a344dd8722234426e8aa6881b002c20646c98e0a1b221f8c70507e11f6638287d88cb71c1432d46638e0a198a411c8e510452086472882088230c5c2084427862e2fdc213494591ca30ba4a1c8e51861138e12b84e31099250641f80e7006a032a02bc16300ae05a20a4c145029209ba0a9c15302aa09ba49fc6c5150a2a3a2edc5df0bb609d249ec6210a0617fa063c0c910e2031a470c6df11c21b823cfc79f0bed24ee424803110d124e642482b9006e0a4a247c48f108524de24186f8926b211440984d90b8924ce4688391080e13842db472f86261cba498c28f125f0ad415b885c925b19cc495c7390e5124a615d8b7316aa2d7a492cb8917160aec5aa87429247130438d8517124923662df88d90b7915d62ba8842880b1814421400b872210144948a4b124e248c00549298762002a493c183146d2396612875f184d0e4642789fd13fe23941c8884291cb042442048d1871e20fa32ac8d111ca213218bc83f0caa0c5c4244925998a0f12491c36f06d1248641f80a1040200bc061491f89c228e21f1c31307c5247640987590fe5246e24f845f03c5193e31e864f0c7524664ee80ed13b508d611a8780914f211446484d9114e035a01fc8410aa613b401f491784e216e426b846891d7212439c88ea9227012c4894239847208bc37f4915908209c41b984c503dd244e01787a89223214c40a845889631ee4258490f872e213a486c15912170c141394235846a1de21f2c3e707c9242607c82728d331a6434d42bd857a09ca483c8410a9e131c1cf88bd0a5524161be885c9207153c13a442998d2) (ReplayFast.packedGroup 6 0x261e2628526930b2fc4208404d809a1ea2488c91110a5216642c826e92231abc3fc857312211e66400879893071944464827493030cfc1a28109072e148a4b2c87504e10cae195832d04dd245e23d86e690eb06d40d6856f122d027604e883e81bf037c43a80e0862f0c5c410482f905e259442e497f880e1c142db8183149525f61c5892f051d0c1618286e9109925ee06f887701c525e65ec8977928a2fb416f497380ee21124b7c5830be925b613c87e50db1152e027854a9207154c48145838b0a160c1384305979e0c145e849678bf2237c2fb496596fe0b145c0482f97022dfc160884a858b0b14425440f905e103a4b1c4eb0c3617f24b0c6c10e4d255e33b82c68c3319cc30c492b894a128c2dc49058a161d743d148cd8b8623342e043f787ee210a473c6fd04e219dc39348d3827204f413740c7818e20fa467c7cb01ae1e8a451c14d04e522765e7890d17a122064228a9b0dde21f65528aba87ff20fc4db83fe8fcf198c4a1889c8fcb1ce442447e38876239a3efc54f099a1522259c4b31089162e42284890b1611d237ec6bb0d7e09c2373c6bf09120f5204fc155001a09fc018809e8daf00c414646c584e212e425185f48c9b128432646a587022412348cac10d8a2a6c552460d8e721ad4496860d04e1193635e874d0ead182e18f86bd0ead182635a892a813f09bc04f87a88b53317462f834d0b51176e55885db15651796420820102c90a3e424829111460a3a264c44b12c912f6424838302310f3e1c18848832306340c8885c82130424264884086cb025c04c826e80a70d5442882730f1e014a0ebc30d10b904ee3fc84bc820b250c62040a58c0a1824420813b032d006e41f884f07a20f4c1e783bd083e006c08281d70fce1f942f2884102761f343058767108621041c2860900ae05a405282730c5a0d943ce87288c5f129425182708c5b213412985208c171294251844b10a117963f3841f1086179425183028bcb0d6422588508b8f036444080da8aeb01ec37a448f86261ce41784359894a0d620ebc1d7094a128c225885083af075c42742578dda1b9a0ebc10303ad04161e883bd00360a8412b8953094a128c1e78105054209c443e86770c75041625282a1094609c441f84e30a42190442781050202212c424884f070609e421586910c71095e41f848f0542095c24688430af625a43f94521909a0bd443d82ee891f006c20f83bd079e0f4c1e887e1091e1fe4421448f909a148443d82ef1086213c1298303091d148642682f51086213c1298303091f213c420813b070a040c25487cd017209cc02b848f0ecd095e00d841f077a0f3c1e983d104ae1f843ef852104ae1fe44214521909a148425e883e8a432124339872906260bd44218359109e2104081825302760e143e684a9017209cc02b848f0ecd12f642684bd04aa213a12bc8430af6095a25ec84d06220bd21acc1af03520d6212bc6bd04ad127630e85bc84af25a43f9416f809e1482049c3130e5101664288783119e1df200dc01b0af6210a00dc83f00b205bc049801b109a1ad4150841f077a0f3c24e892d04e2213439c86b510861fe4181847b0c5a210412b884e893b107c0498059109212741818842894f01142ad449d908204ec0cb848f0ecd01660b780930036213420f884f00b2040c421847b06b22102247c60910850d9639c883f032e21221adc48f107d095e1c282570679065e420838b032d0d66302886d0bed08462bd87f90fe507662c388130fe5075e42183031081065e01d816282df024c00d884d077a05bc0cb876110a1065e33b801b109a1ad443e863a82df213c35a8227020a1ca436b80588233212413c862e8127006c42684a509462144225809310850416320825703ca2122049c2a10af61fe42ba4073862618b202cc1050206210442186050af601563fc852680a7000c13a402980f6125200dc41f082a0ef41e783c907a601cc029809306da0dac02c883f02de129415084a304e2254c00d808d0cda0cf4271885108960c1a00dc7cd06b6129415084a304e219b425084a712a6258c01482a112a6129425182710cda046400d800300aa040c427405590820d9402a820f032e210c108857b12b6076441c81d70c4a176c0dd871300f6193437c87e30979015627583650cc100a61ac894100aa00a4420849709d60d942ad80dd108a189424e435b92ce21041ad884301ea15ec1be435b84e605040ac834482df2124188837680b3024c1b68053083e0ef41e783d302de210c3b383030c12210402c835a86ef212442782550c710c1e329863a823320fc253896f060e125c08c85c704120ddc42145c7908625041bb4307907e129c18380551082182c08e84eb0cc10dde1be88408233258c25084a7023a04641ac802901b905be2bd88428127014c039841f082a106c1de83cf07920f4c049837702dd0d96302884282df05bc42186bd10820d94150857b0c0a234c4208365011a2104302857b0d7a0a84275830312b620e424884a7094a128c312883f0b8e09c44bb81bb04e610ec03d800312ba212448385e50dfa0c7c352884a91a71f344ba896912ae000c229833d10920b7441f80e70606129c25284a3019209c401484eb12b6241c42289730bca234c2ad487d8ca62142330c6610bfa161c0dfc845038621f40df48d3863e1bfa352c04501b9)))) (q (q (ReplayFast.packedGroup 6 0x4317402b806200aa22ac45509be21aa527c4d513291cce39c86710e65200640087ff10bd126e243849a8d67188435988db0bf1293615d8b5494931d6440882108f7f1d0c3df4a478c820c1a522c851103a260c3bc498f90a61fe44c74a438876156a506cab1141a2aca234c4d508d128f6428865114792906311878492c7161c4b14a3f89ee15ec2fb445d89a612fa0fec3a504ea11740fe4a3d8f1e1dea49bc709126d2026404885e94772144267879109c928d630d85fe946713dc2fb4a318afa06742fb466b8f1e19aa3a9ca4b0ea524065b5884b10922d5c15d89008ea725243a94a2f8cb6248a492ca0d04e51d4e2db891f12fd157e5b5884b16c22dcc49241118ea61e1207fc11101fd15662ac855f04e928b65588aba94570b2413a4a118226070a1f2c3f907c9226e016889a941f1e1c3c6885e939b0fac21247838f0e1e0a38dcc4918a2273228bc71b0a2d282e42983e707f20f824d0c3e707d621724bfca0b134225fa1c7c9a114160e3a499ca0b134224ca3dfca0f0f7d164e4d08a0b0b25201650788048a9b283c2a643cb93420f2a287c9a11416143a4a4c9a1129119264d08a0b0c91251e4d08a0b128d1c164d08a0b0e09101e4d08406868f26841a345b7941616da26eca0b13421372206ca0b0819002e505800b15022a62260ca110981145e50885169453283c5cf4a27941629fa512ca0b14f9288e5078ba0913701043d447d590a61f5444d83da944315f40ce8766912717344494033806600aa50fc1030f99287608887cc82eb0cf40ba879a924728443ec89228cff19fc1e64a1b908200ec420810314330e540b14a1782b203ec1394a158c3a15b443340ff81fe1f32509c849072a0a2a508c851195a207c6574a0f972a1b045cb469195561a420b7c16f10950ca61f7885307ee0ca447a8458941b174c0e9884490ab040c42a4a0b94e615f453a493f908a2a74554893e9413016c13949fb820a315243ec78f109e0e0c4fd47d78fae0a3236bc3110dad1646421859110f9281e281875493fb0c444fe4a05909e09540f2486f828621ba501c6d3076912f64248273006e12f2500c84f04aa0fbc1a249ff84aa0a524fec037052d08fe414840e846308c411f805893f70fbc12a8325068927e655881cf156527de0e9887d950a2acc547887c93eb20fc0388311018d0906110813f0402026c20f81fa846708cc120805893e7211c083816693e326844e38919080d1bde37c88ef0ded18ee13886fd0c7527be42583a304f20a924d1c9930f450ffe1ff89a1934202744d1423b95222a944e8422f845e08ec02c49ed928a2dda4f5c3ef064a14bc44d87d492b31aec4ac47e7930a1f9a4f4c8e50ab519d6337867504e1279e2bb857904e1279642687390b69262e38f896c833f067c4c548e38a1612fa272c4e511c61e024f1c83f01ce275a4f0c57b0ecd277e1e68abb15a1208e081833c810f0bb404382f4879b208c1e643b590460ed2200c82308011fbe41187ee8733208c1cc48cb907e253446545458a0618842a249d9864e0e0c1bd43ed87da10924ebc83f006a20da238c8530d6a11c24eac04f1175274e42986bd0b4d23de55f86910dde23da2b5ca5d0ad6297a4e8cabd150a19a24e7c56d12b527366328c3510650af662e8c5f0f22014a067cb7f1702033c15e48bd8a5622f429441098212210a4e5c44110a122361898739111927262a88555089127162bd8818913f110c44f848308c1270e42781e50706270607b8344937f0bf40df49bd80ee25ea43bc851059a21344088759132e210a157c9050c5d0aae42582af10ee0aaa4ddc6010c2a17f22c0c7b10f8e1eba2bfc57f0b0209c2318cb7f0c622e020ebc31903ad26e626984be936b135c25f49b389460b1a2b9c573123926c61fb83ef0f1126be1cb884e90472b7c1068adc86d3208c1b4889714a50da61b48a6a912f297452f88971495014e62e805318bd26b630d85050be926ae424838304960a324d4c1431225030641f8311007603024d3c36506cd15f62be8842934b06040be885c91d31bd447486f691ab1eb446a87a2933f0d3c19587cc933b28e4332884114ce29a40c18a4b0cbd2606426873d0dc1250e32080d10c75123604e848d0e4d1b0e36184668e1b1ba45ec44db8e1a136a3bcc85109b21f2c3bc489f888609d432886fe8fdb1af43a687268fd31fb43f48ab115662aa454e889f153524c604e85f6904321241c389308cab26044274427884e1952204c42710410f361e6840887630ec4535482386d229b232ac9431045102e4a18c4285bf0b7c5ea8bee8737102c32a839b16d1266e2058b64928b102c5b142df85be2512208cbf30821057e3eb815e8c231f2c428420d8c22083441f46119082184442148618afa13dc3028860919f06bc0d48679119d1f8e01087e2933320fc0738365019112c63e587590961085610a8850932f1ad4108413b87ee04ea489c0991225126e2bc847b09351d1613f874487670ecc4244367801a0d9a43ac1d510e9014e1ab805291c3238442646958d2a21224cac577098a13c425f486990d221221d6c4e3075919963ee8664922f0a8413745718ae2245a46cc8d91089264e33c867704e111e64088478910b038444280da871b0e4c1c6885c93231fe422c498f8af610b24c6c853065e0f6a4c5c853083e0f6a4c4c32f0489) (q (ReplayFast.packedGroup 6 0xc744e688208ac3264c35588430c0a2114380862f10a211b6495830687671b8c2d185b48723110c1ad86de84c31aac421856d15a20d042fe81e10b66098442842d98e9a128446380a90aee264a143c6ab07460a1c50b82c4825b13dc096884e84cb1aac3028ad30faa21442bd83590bee128c264412d90921ee439c86ab1006210c2718671076623ac34d883f025a131439484a30cea2142096c6ab0e66210c211867107461ee430284e30a52099409682d911821c1c2368449058904b602787390d56210c27187290e62027418f8a170d422b444228ad3025a15841c849878aee261a570c1a101f927c60a789f08d331a644244a238c4a1342162c7390589259e472885d043a25ea162c6710e610b0602782c50582132a46fc29b144610aa380c4f706f6052c4b345678ace14922dfc5bf0b82237c422448b8916110c328881d0e012b7e30289e70bed2b061c583c0948719942708568846f061411b49d988960c1a3a2c7390c3229ca092c12515810ac6114804f0e8a09e41d1825113b210ec03c897a825b290c092c125025a0ac24dec0e513792b3e092812d054d29e6092812d0555276612589d913e3051c13749318af6181446348f5950a2a3c567884288b3116447a842c918f17dc46385fc83db07b44984935957610023a7c2c70e9d22063af87a2893b211440e849c90cb2194422481b907e26dc4f84785971a20122deca030dde210a25aca791081080e4288759040507d6422885109b2230c2de81f50b89080e42288511026136425a8935118607d60fa82028f03186c10685fc8c57033c164863087e72a3c44042358e96206c315878484071e0411a820304e90f161f983c495bb19c43d3473389421cca56dc07b0b8d2b6626484a30e592b5e40889970e521d8c3b0862e95ab15f42bd83d895a70fdc3fc87d4842f211430d856d042d1b4e33f86d307992a36200839a95172f6420848c581362a322e6c99b16ed1336545863080d3068c03443ed84160fb210bc845099a173410b45618e12158245fc501117d14de462853695a315b44498340959f199c4ee4a2d929a09ca103c2070885222e4458a2c906f082441b42178a6e231410b4acd9102298a546c20102622a32565c3470cbd2b265c68a26958b2eec4144ac380f6172253fc04500bd27965e48bdc91831ce44f288c10dc5288e03b85c693a31d34250872c8313062411b488b953a211453f888b13a1269e5588ab30cae175c224449984ea110c24c499f802e004c4cf4943802600544d347ef8cda07544a144c38eba15dc261409f8022003c04f439b8fde0e6a1ccc39907351fc63f787f089830e643f843f389820fca402ca23100929a65118bb4944f288c5d943b18762289a1b4c369144d100656b8400944b29a45124aa19542213a32ac0a70ca90ab615688528daf1b5c4244241833a09024f5c9eb10a5285e425831f009e0aa24e2c4a113891f8e00f87e2841f08341074855865a2152015c09900551396272885082bf04240af43a780a20e9a085c109021504f60458a16806704f40194aa3806a039c0bf804300bd0ed655183b48ceb16e433a433b8676213a469c19d11a5132e47284cb10b92abe2818aae8b0b21142c284890c3612ca253c0e7094d127626b849c842b186c428881d0429283e5078c5e893b2114245849c958310ec06e4ab9841a08042fb4ab7826604bc1374947928e0ed2538ca7118b921c6422881d0c3621c255ac61b038715b42ff407f837601fc0e14a41902e2902557c61b0ada17d2556cabb0cfd27764ee823a948b2eec5e1459380f611821e6c59307990ab61f784310fa9096e425842b04e6096c15647338e9a1cca10ac2151489098640e88930886098233ac675148e09c2550c85307de1f54550833c954f16dc3334aa3950a251a550c10308612a7e39c86710e610c3618685a88ef3214440e86530eb61de254bc845103a122c314887189b223620b3c16910e2059a4cec99d144928a65c58a288c6f20fc01d8637152d2a6631285fc952f031410085fc931f214c1af898e91a7234c3bf41399082080409c8a1a946b128c4c949f78a0628d24eec6d31575276e2158296911716dc00289f7032503ce4ee80f313b5029e427834511160cfa019c0a700652a3611281fa8e9f16e43a74a8b8596033a369c6ef1539196636983b48b13317462f858906ae0d5432c492595622acc0e7892490ab04bc42a4a898452036253fca9d1576274453f85da95070d541a241d395622acc2ed81d3039e1b2a52acab11566074c0e7842a9163167c2d086e08d531874354417d82fa2952205c40b18a91b4e53686d28f371564287433b8f3622c419d4a8196ae21244258b6b05761efa53fc8f90b6d29f639c86710e512866420803b1431299e56a84008ad3299c512418b831615a24a5c2b3129529ee5c48a2894f300ec2f24a7781260a3253ac65f0b6d29ce18f873094e3295c62f4a6f8b6e2a42536c5b70cd129ae5b08b7294cb2e245148bae8abf157c51444ef89de1fca2acca5d14be064c16485589247041464d892294c72b441e64a618b6e2a44552492398aa319c331892294b726bc3d5457f90a615fc2384a5982ee2172480c9011451192632483b494af0d541ab827294ab08240b24049809202643a244cb843a0372261c4c30996238a42ac1a110a929463fc857289bf) (ReplayFast.packedGroup 6 0x49431286a502960ad415c82b3064a0c7414d824513e205bc4e183e707d6259c03c89cf10891a9606e80e90876270c4d0841b076e0fec4e7884487fb0dec20d841f0bfa18941328185856a013c4d086a5085603e40c283fd06751a964de89cf1089099602783a30e0e09cc4de89cf108905be21d827300ea25ea004c8430c0a002404e809b0ecd002642186050d42013c427806307461c0c3f287031086108c39c86050d42013c4278063074604d427c81250346152c312807b01d203ac355826502de0a9409383f707de12b421d82cb088a00241f389a10d4a05c419d81090909099607580e900f613e409a84230c0a0a9409384ad08760b2c00484f9026a052c192826502121b8a3f2c4f70346152c3f280d307ee0fbc3a247e5809e0c941d181a30a96034c383812708751d163dc87390c0a1aac093843b059603e422284570aa614941c2810706751c1e07c833f017a0ff605181788013002420d83b70f720ff410c86f68e070c7c35582c4816f1aac05b846110a1099619287010c0a0c94487836304c20992380c9c10679099613288448dc70cf419f83510d49049e093816e81f303e405c81788d4f112c4da41a39176068a350c4a10d42107c421860514651a86250884f064a0e8c4218151079d152e027854b15320372154c2a9024f049c152469b895a0a92091c2a50d26048c1b2469381b20a94030812313e119d604c87a8879f1aac1bd8733079d16d6422822910920274317883f00020dfc35189bd13e20ad42158079022606ec1fc8966838718740e145b3894228522d1c54d100d0dfe1bf82b70d450e1e4978387058a1a8a2b8c31f0151159e09a884702f115864d4826e83e31aac032412190921ce4421874707ca210c2b68605109221b432081f10d26048434d455795b61bda288c67b04f21f9439842198e0e0862274c81d126d11c617e84e488db24bc1c382948583214c2bd84708563214c2bd82078ff21162031c06310a61abc4288811040e210a143c0790ac50866381844308ae159a103c8530af626420e6c07913e1068e54c80d8824314441a08ad10d3e22e2087c101021e267a031c4eb00c609e442487390cf61aac398874d009e0c7c1d1884f064a210c41f81210c0a068c11485c700f21d944f88855034204540e680fc8347210c03186ab04f2212439c867b0e620c7c3a6804f12da02740d188bb00f621c442841cd82f2071e08485571179068e42189cf108904b60e3892e824b052c2fe40b586f6052c519406380c60c94427406389ee018c20f884309c6213c09688a50496094441f81a3039a15f42b685770af2211405a88430af2181416c40b5872221141148049009e094412588a50d56138c1d180b504de0b0407e84a513260404054831f02490736355841f108618140f685fd06b2231c2fb8625094601240e68207058208641a084c50169073620f8843139e21120d1c84f025a094412588a500c61aac20f8843039a068c2be856d0aee15e4143810901fa0ac4024822906ca02d413742879086018c355884f025a07340d185790aee15b4128824b114a107c30283a3050e15e430282d8850f013c0248229050e08a4355814713e20d9405a4287850e025c05a4287849609bc42b8115050d0f962518570872308a402783a3013a0d9407e8101132602a418f8a1711be0a92160c26f0542264c3ca8271060e2142158c8430af2181416c42878a52155c0bc41a384a2092c452841f108618140f685fd118e17dc31284a30092081c0d18109098a02d4570826e83470124312825104960d0410c89f110ae0a1a05ac04f137a105420d8079034625ec2e380e901d610ec3a280b502260e4403442878a6614a210cc079034625ec21d81cf08dd081e4e78842839b018c20f8843139e2112096c8490f72018c355884900ca013c421883f0e72105420d84e3074604b40318843083e273a096c845045204b42be85770af218643a2869b0e5205bc04e82c1024a0fe40e68a10825b1aac42480651086108c41f8739082a107c20d860509c607b42fe85f7094604b426286190e8a1a6c398816f0e8e1d2c35382c10c2a13a2096c8430c0a107c2fe81ed1092108c41f84150836138c1d1834104321aac42480650e7219c4162869b14e6285c3a3874b0d4e13a416040b7868214a40f78206816b211405b80b3104204640e6846e80cb1d34250875680c720fc1d1884f025a22941bd814b049627c414e84f71086181427180b500ca018c03082d9050e1e541f282b10452044c4e78390850f210c30283a3109e13dc09688a506f6052c12589f1053a02d416c804f1006018403186ab09c6158415882290226171c18f8287098a264c054862f08da21422b0c37b0296210c4e78844872306ec23783b901f603d41a1428780c2019413081bb08de0ee407d80f5068509860f78260816b213c1d1812d114a0dec0a5824b050e27c414e814709ee210c30284e307221e5416c804f06ca02d41f24391909e0e8c09688a506f6052c125828713e20a740a384f71086181427182d9009e0d941c884c5016a15821c8c24b074622941bd814706ca052c4f882550d56200c42184e303de09844228ad3056201e40d182cb07221eea1f2c37b029613dc4218605108a15842b684c511c60d042d885fc816b01e40d182290ac61eec2e383e501d203ac05a80b70166))) (q (ReplayFast.packedGroup 6 0x15ec4a187bb109a0d6c3fc86e10f3a1bac3f9419180ea22d2022c84b039a0ef4459883f032226a4022826f045b213c1c28170808b22cc1de884f070a0cf4084883f094612942bd83d3008a0a1c39184a3094a01ec21b80790dea2114116862f09a611d42f4835f13710a1e4a1884d0ff213244284045909e0e1442583d1077a0f4c20a841b1166011441f8943109a2b5c4284191907e212c1de83d3116619ec1b081910cf6212c1418361039a0f441de8415083622cc022817104dd06460b887651286213456b885082e3208c4274045907e027403a805d008a2b5c4284045909a1484176830b014e0cf40ac817701ee09cc01a8941008a0644104885d02e210ec02f402f907e0264017885d11ca20da10cc0870c71073620f83bd0432210c1438017002a212c3b28851054a12940e642a58d7a213441f815b0eae1d1c3a5857b0ece180442888110d7a0a9c46b86710eb2160415242a78af6140c2fa42a58d0e1fca14dc48909b21b9c2cb85c8839b15ec000862f09461d8c0e6428784322134126884e84cb1f8c0e481d110b9098630086130bf5091630a862309e508f621d8636846f15ec3b38303041a253210cc8510d6a292442141cd838e042431a41c789aa22fa060c20d0c0a030442041c391e61e9205ac0b50d3a0dc20d5c56f08b901360a4804c83432a3c49f8aab11ed064e033808105dd0216045808505dd061e1ff87dd14a615a454884dd13ba210a0bec17d10810616420817989d6241a0b5c57907a9059e28786d282a323d4200414b953a251a0a3ca0f18b904ae03c8a88824f059c420412584a6211a091c9c712322522090c19309c2210206cc07b096e0362061c8530b0e030a08ec16b129a282207cc8530d7a191a076c8531022274a056c33910910026437838b06f5001e42180070ebe0b04192884e800f210c428800710a61ad41584007801209e44248843107e181414083a30d560194288831f009e213c08e800904f221243558065009e1ce433d8729013a14443a58747063e21444218423107e18142b6881d015a02d41a084c7098a03e431781a30a961904329807b01da13a437c823d0f7a145400384f2823b211411485c700f21d944f88855022a06842758179038e1f32003c613000d03e63a58513024102d645c869f06e102b62b6860510921ce434c86410c8618bc2628ad10682115c45c87bd0d29018e25081c280c304ac15340098012214c42188510d5e0ac2004c83f0012213c192806307460184056804f108618142b685770af2211411481230746213c0048061015a013c421856d108a08a42bc85770c0a0c9403187b9084603e435c86190e721ca4398809d0bda18bc18f874b137a190405a80d30596044c2b3821911820fbc38340f98ada211411485790aee013c19283a3016e186435587390e521cc404e831f0ab6034c07480eb022603e40bc8187017a0472091c6ab10920dfc1c184f70d460dec4c9841b083e048c114804f013a26f421581850e0d048e2b88a770bf20a9446f80f90a66057c19d411d93420cfa069c0dd024e10ea056c0610012213c19283a3108618142bc83cf083e13dc16c4061801215f4427832500c6018442483830d460ae415980ad01a6210c2b6857b0aee15e44228229023a02743178123137a00041dd83b904e627c4089843c8247034c00488430ada211411480611092018c42783830d460acc15c8325013a26f44e18272823b2114114804f074604744c98570823b051c09140d3815a0024250874d12c2210c2bb8579132502b6030884900c6213c1c186a3056a0dfc0a584f9001215f419283a3015a052c00484f9108615e430282d8815b210c302856d0aee034c1f383eb016e16d44d088e50bf20de42bc856d108a15dc3558229009e1a8c4248ad5132629dc05485710dca0a942ad81ab11be02b411b40d3908615b442285790aee15ec027884907061a8c1bf857d064a124c1ed83fb07f2105447280d3053609144f88391050d034e2b688450452013c1d182a51386237a05bc56d108a106c1fd8ad480c31ce400481f1009e210c2b685770af2211430c82290d561ca4398809d0c5e0c7c06c80010399002641f88430c0a002404e809b1465002627b80610012210c30286a1109e0c9403183a3016e018442186050d42013c427832500c60e8c06980090d720c7c16240d38346152c06980b508761c1c1fb83ef0e8902de42483830d460dec15982b9083e0eec2fe862504c902d602783a3024d018600488430c0a1a84027884f00c60e8c27c81250c4a02d4424837f07061a8c15a826107760ee41f383eb076e213c05a88490706002413083eb07ce0ee41df83f700c61a8c15a837f1086054427c81350d721814350831f063a0e1c4b388e500f601844f880010c5e131429380b708fe1e5408e89b9137e238a1dbc3b7099509863508135029602d44248063109e0e0c35182b9056613e44218605024a18940a8832513860794215816f021226f44f888450002098431783410b621e544ca40b59086002435c83a30d4213e430281250c4a013c349831f058900264218605109e0c941d1800910920e0c27b83fd013a07b405a43fd80122124031884f07061a8c15c82b307460c9427b837f1086181435083fd00122124031884f07061a8c15a82b307460c9427b837f10861814350804f0296) (q (ReplayFast.packedGroup 6 0xa6051806f109220fc35e802f10820f441de83d3083e2144014808b091e00b40ea81b9035e19b40898a4709c60212016c0af094a19cc3944029805a250c0348028805b107c1de83d1005e210435e805d00de21244278851005a000412680af094a24b433980b0805b028c459801b04de00b414c80fb015e0cfc0ea81b909c6044a016c01b10a2107c017884100de212402e826f053202bc408801b04de20fc1b286bd077a22cc336802d10a2213c00e8253067e295c3298058805b09cc21d802d01920f8c03e40cb909e21042758001049a22fc19e852d121e14a2058c09305d902be27584b908a218bc56f88428147107c017884109d601bc424883f00ba1af41e883bd07920f4c4598843029a03d42bd83590c0a27144e7830300f607b41be884509460bf403488bf000219b4051881110a1028e4cb87f3109e21444ec846709c6096418f852101720564058407d892e02c2039c35b080a149a037c3bd140a017641f8191014622cc1de83d1005e210435e80af1086107c2bd807d023609cc001843b00e6006c1b2810b021a084c06a8605082a0174188803712ba032c062835b00de083c293863304de09f408b87db06ee05e4020405d909201cc0c8801b06ca01f420f83bd07a200bc42086bd015e035405188430c0a15ec27589631072241c24288450c4a050420f802f1082210c18184a30c0a258c42284eb00e6064400d8365014601f41de83d10d7a02bc06a857b10f601a4425876500ba02c424b89cb0c3105060a0835b00de149c31987db0375046e08d852102b20d141b0805c808309cc21d804101ba06cc07141bb90961d9402e82730876129c4bd81b3863e01ec37d847703f1050603482f105da09bc0a08273005a26620c8c41f005e210406a88430c0a15ec41f84eb12c620e40f688450c4a26f4425418f845226f207ac60512c625cc0a6407d883e00bc42080d5108603d404e883f031e212c2bd807d108a26f43128838831f107c07a883f013a0d741b5836d0146210c0178841015e01cc1e883bd07a622cc00d812904e6226c137894300f2273c422414d8c0a15ec4b188390c4a0702094c11b0a4205641a2411b84a6213a07ac02f1082107c42186050af61d9a06ac8430c0a15ec2508a3281970e0c42740a38792028c20f802f1082210c1e980f50af60df205ac84f04aa270a03ec8150b0e184442884eb09b2163c03e40b1887600bc420841f003609cc137802d0082032c2ad820d12c6211202ac35b00aa210a057c843132e2044428407380e600040178841083e21443f084eb088218bc181884280fb11744b5861b0d8901ce039857b108501ce35e87f310222142017c02f1085017653c8521029a04a4155404580e2031a017c84b008a138c20f857b039a0f441de83c907a6105420d88b3107e00bc03e8073109a02c417e80af039a01b4038805c815f213c1c282551092035443780f70542006c0468969068602d403b8851015e1af42bd896b0c3606cc4de809d0ece0a6c4af40af8236189446b89bd038207b4045820d0c0a0bc40578162823715ec22781130372140c36240b581ca2124271857b108a273c4b5861b024e23642e2858b02e601ec2e98619012a0b740bb82f9018e217404e848d0412046c0c787670c161d1c3a5816301b6181c05a803d00a222e434b825d0a8502c6039884d116620fc0e683d107a602c443780f7143e213a089c6bd12bd03564a1806900f6211430d8474816301b44a1806900f612544284073883e011403e883f039a0f241e988510ff21af42718811132e213c3b187610c5e03541c284e30af600ec12a825100e621bc43c89ad012e1894422807912f606ec0e080b10875035642487390c1a1d5c1ce847b04ad01ce2bd8767041a0c0c3fc8a1b046e0d9421d847f00e6232a03ec57b0a0616ba02ec01b01ed00be02e883f008a107c0e683bd07a6105420d88b310a21af4271884f005e1af43268113109100be017857b109e0e1435e82a110aa040c422807d0d7a1d5c33884a509462764317407d909213fc48e402f86ca044c42486710e620c4c39c884d04a600bc06a80f6805f0d94027857b10221af41d18759005e1fcc03d807d0cee0c1a017c36501be03ac427838510221d6421d8997020e21341a1894306960d4401740d580da250c06a80c682272924347402f805e09ba02ec3a3107e0114271841f0af607341e9831f0d7a1d340278acf10a220444278113083e214442783850e9a1d2c3a3831f107e011427183d1077a105420d88b30542006c42a8103108a1d64408804f0d7a15ec0ec899709fe213442480710ce20c1c317826101261a1c17882e501020be4180805d0b8d044e1b28759132e1fcc4268255109219c4183807d00f6250c07bc7650ac101f62bd807d0c4a08a446c85c3108a135c2cc862f0bf501f606e807d092a10ec089856680bb087442e40459096011407b884d00ba20fa07bc0450626212c0e683d1077a20fc02e82ed010e01b400d8765135209ba02ec6b5111a262c28840458d7a22cc42580450e521b64427883f077a0e140b8872d039a0f441e9828707a60f440e688b3077a213c1c2817106ca212c4d4826f0322029c19e80f7083e15ec20a841b086e01e402e88450e961d1c130879d0fe6265c343884d0a420bb4172830b02b205dc139830910b90a1e4d4836504de) (ReplayFast.packedGroup 6 0x140c3e587ae8977194c31d438f938e20fc48c838e808301045e744b7892e031a25ac7fb16d62dda255c3ff0cbd126e3e5850314b50ef64458a6284d3294c2b4426794ce10041de8ac6848f09a4123826710bd123e4c985b908b1123630d887e84ff212413f86d688ff1d64503447b90221abc3f9411d818a020c08e41918322212223cc8510efa23cc3bd447795522afa23ac6130bfd0f362b583cc83db07b4429446d935e0e2c3d5446984ea224c24185c888cf1cac477872882cf2a140b3425b9326096c48b4111902e189c3e48110838b1f4c2f081c4808301045e8446593f21b2c2ed445d813620fa22cc5030f961e8a1f0c7b907c111461e8885084bb0fdc1f7825c889f2124188803b107911361c183a306f51106351883e887b16e44da44378aee1d74234418786ba2a1433483ff03f223d4421867f030e28342ed8005024110b64c388428203040450e41e38cf2078a212ca5f14ba2ac45598a0d0bbe1192211c84f07de295c21184a9020e09ca211c84f04a62a0a20ec273108e00d42f2440587c6280a076c0ed10a10df6427894f10920e0c018807106f90f8e50683e287fb20fc4208019003a00d408e89d687e7008402243ed813a1c9a1f3c109098a28621a0c61b12dd073e0e7834087c71bbc2ed8845000627e4139436d835218641b642a58eb60a921f0c67107a10286302892b13ed0046050803100210f6627b83d1094219dc33c8ade87a313dc065437387a60dcc1e8867901950f4e3ad86770f590f461b985b90f550f3e42983fb10a610740ce83e0879b1594515812087931af40f643bf8cee19e42bf43bd833a0eee4218a8507e508161028424877320fc07289f4842b1aac54f41f583ea2142101c737117107d60fa88530be617ac2f8817b107e128c25282410b72211425984830f9608520fac83f02f617c42f585f303ea09043e582028763112c07641f58be21d6407641a7908a20740fa417b82f621420d2c921086105ee427817b0762069c0d2841f070a0c9442583b78eca0f021d8c17b083e231441f43a584de0c9c50f4397908a135c4da859d0b8905ee2f884a310a6129422580ec82db05ec083816c8723213c1268634861f094c18782ea870f1f2c1d2437f935e032c1c1884e858b001c162884086fb0c9c1bb41ed902207b446e85a686f325dc1b8cac517b50db627a886a86d71c9c398809d062601121b1c3ef109d0d860038840808b20fc21d804504e50d7e420810702f6049a0aec3ff02b90d76499897f10810d4640f885086972604271828c8673212413c87d6866b0ec452e836906de28e451b889514bd0c8e42783970f810c2613c846c82cf059c42141c7835a071a14fc29f11bd061e1e6804d8e0a061a008c01100990bc60d686a685df06e44ec42d98c0a210a087c00f021d0b1613c8ac085570c541f642a78fa22902152c6ad148d0a6e3578a48851f003c4cf428790a6151c1ec425d90a61e24478842c84b323344224069859e01a203ec4fd00f9095e42285370b89036631280d8846f0c7c34d4213850626a2107c6b1093506be0d787ee822f045c5e741f9948626720f6c47910a5073600e80190241070e4d780ca837b1f1444341bb9182213202bc34300ae05a20d9c68709dd01ae41f80e500d6031a0b0c161108106461c1832282f310445ec8bdb0dd22e9c414417789ee2b7a0aec75300e5053622c88528283204437f413b90da2b7a094c01b064a200a08dc08b010206f208bcbd1060a2262089c1351081015e02b8908821b0cdc08383350a42021c468410b87160a3a07ac6ab0e6503562fc88db0be9032e0e187a6819321041c584b481732624137406980da01a2058c849070627fa057c845117215b443240a389ee23b2042c56909c22672039ca4b108228dc2708a7480831c3c38b885e8037006c2bd8842805f21244258a7905661a8a016c7cb0eb2097a014c6e9174d006e20f802f108220fc35e83d110860d6418184a3003601cc00d841f005e2104421830309460d6435e83d1077a00a4428844b099211cc01687f90082044a039c84902761324428404189c60bba014c84d0ff21324428401b90862144427841f005e210427585af109620fc30281ed00e618944e78845137a006c18184a306b21af41e883bd082a106c459844b099211cc3fc862f109a0004014802d00820424034884904de044c30c804b09c60964226833d02ee125c0ae89e880fb163422040738af620e2037c83f006e039c062405d93ba210a02cc84f0496079202ac57501c500b620f802f10821af40208849107e210c2bd802d00521314038801b00da101408483bd1166212c02a8041083e00bc42088490d7a210c2bd82fb0052131430584a30c3229cc39b84eb1072185402c841f0af600bc42088390c4618542758737098a18642c0868680b31fcc2c084aa80ab1d942bd8359107e13ac4b1830303da2114251862f000209bc025855b01661ea41b1833d09c6044c4284041805204241de8a048053017435e802f10820f441de83c907a6107c459883f00de2124014835b080a01c4036801b108615ec427807306b200b402a86330fb613ac24288390606241c25180cb04de15ec41c862512c6211427581ed00820c0c2518963108a13ac2bd8359039e21443308473022602e412c4041808206ec1ae8128805b12843ab84bb10e5))))) (q (q (q (ReplayFast.packedGroup 6 0x100447a881b0b6d0d8e0fb8b5706660d8420f83c910a10d8627687b90ce21e921a7ca95127d0cce0fb8b570c9a271c48c8a3906de0da41a3899d05b221044db897f11ea0c1c5464327868e1f72183ca9515221a420fbc1f7158e130417d836907fe1f720fbc1f706de0da40058a8515261fa43f881a107fe07e2178c84515361bbc23b42ef941a07342b58464854715b40da84f1098a0bc211cc6050ada123423989530b0e204c31780130ec2169a113c2510d4507de4258227147208e451c82a310a607dc51c8a3705de0ffc3ee42ef89a6060c2b4845d0cf6080401d89b703ce12841778855109d0bbe13b8433109a1d3405441f7908a07dc1a389c70b66210a0fbc7dd010a07dc421423984720bbc54a82d90fe22a140d04239860e0da41ff87dc844f28e41ff87dd06d2002c193884b146e089c1c5833307fe1f741b4800b069e02143ee8238869f2a543f484930fe10cce429841f07820c94427432789a62a543f487f1127e06843488a87152215b451c860513ee12841c742fb80161fa45428a9285df0da43ee8347138e16cc42142a38546210c1ff87dd010a27144db81e685470bec15189c705de271c1a387dd06d22a5424942ef868e1fc43ee82ee85f70bec183ca9505b224fc3f842fb86d20ffc3ee42ef86d20b660058a950fd10a8e2d98842847328e44db81e7138a210a0b6c39502d9030e3ac80c2844f28e41ff87dd06d2002c4218a850c0a2a4c3f487f1034202140fb8a9d15522afc5588ab30cae175c15184a1127a15dc2bc8993047202a4426822710a10a8e04287dd138e24644db83ca84731d443a488ad08a1089e51c8a3707c213ba0fbc6050ada27dc4db84a103cf271c48c83ca83cb264c3d74113800e044a0d7c20d0402231a0a5c50f029505063028a3e825722f442040b9915e07641934013907e213c2508012802f0e4407b40138026210425284a308961af400b80b903aa006a05cc27108e6210a00dc4a30035004e25284a308961af400b812b1096004c40880b901ee0a8400d40b98896000413884b9038e13240f38109072221343fc8842803718bc4c98306802f204435e80b90036128c252844b09c604ac192814109461294225812b1022005c0ea858d038e079c08483250a060a9c35e823909c60cf41c2890f1082079448185550aa2136c17d8842802f04ac009884b002e140c40886bd0472128c31786190002194c07b81f71082240c3dc81af0e6105060a086530c5e12e40e381e702120cf41c282e11081079642086bd035e1cc433e82d90a4906be420868505de149200bc8110d7a08e425184a50896138c09583251096004c15080170c5e194c0d781f7109a0fbc0478485108502e625184a50896138c0958325102202e4391801b0946129422584e30002194c0d7884d0256004c425832507de023c2588840817318bc25c81e7038e042419e8385108211cc421408f845a03da03ec27913e2113200dc4a3094a112c35e84e302560c94425801b0026204404e8849070609e435182b9056602e418f836103ce0d3c0f289c3021210ec03e80010ca61be403d80e100960a8c137808f06f501f603e862e8173089c425884909c604ac13c83830d460ae435e801306261c7c14680310172138c4248383064a1b3442683ef066502e60a084ad0ca618bc15080b8844f212c42484e3025609e41c186a305660ae428186bd094a128c009881106c60d3c25c82270e610d8e40886bd0472212425184a50896138c192814108c2194c31784b903ce0eb40f289c30c960424139842105e20b241d443618af6210a1a7c8490706112c27183250992079c36a884d06220cca05cc26f10ee02e2199c84d1092270c500837d121a0baa177c60510850846401836080ab037418f805483cf0fdc4d8847b1099028e33d8277014621220a5c5bd0295076642482550dad04ae3ac801308b2281c3e585030cf6079c42487ab135e128c35e89930e461c842c6807d15b20424427812b0656076419986d7109a0a6c42141d986760954426829b108504ae42484ff10850056027812a8027004c42686af10220a74252844b0422210a009c8430786204435e8069108a1d640ec84a50a2a02741cb8069108a0a6c1b1806d001a004c21882ef09c60bb4188884906ce1d6435e81d90fee1fd42c38015001a0d3c281852686cf12541b34397872e18ba293c4f90892180430985fc878701a4422800d002614543ac806d0862204429b807b12860f0c421829b094a1af40ec83970c5e0bbc271852705d914de034829d10221b0c16388450b0e1d6435e862f03b2135c17885c10b3a210a293c3130e610e5e42285870eb2142c30d83968a2b1d64036800d002610c414e88110d7a19c44c988490b1a0c443f989511085144e3d9870a815f184c05741259082213c081812f02e20494093450790561c321d2c86f074913f604d822113790efe3ce83be895f026c25342ef83aa12bc17744859082240c2758605120e09d422b84850a4a0424487833c849f2104127838b145911d601e803b0a450dc65d3882b06e10d062b6860108e906e65148b6b0e8506a60dc81a9036a140c317834089f31f143d887ae892b01ec03c849489eb2dac42584b50ffa29344a244ef889e213a274c5070cf2246a269ca4b09c209a2249ca8503410f7e1ef88b3092505760ae86688997) (q (ReplayFast.packedGroup 6 0x9ac40444c982b2029a260ca7b06c50dc604e845d0bed022604482f2861f2a745528371061d12e606c8258896b09541f7808680db2134188806d05d912c62e68366895b19ec22c42ef93be0bbc184441196be10420c8c84d1092095417a80b10322021c451445794de115a210ca6f154d107617f812088230d1c2104375953a2a944228935061e0bbc1b8ca8514d905c6196817080ff187403f42f5909a09541f782f485db213412a83ef05d90d1622e8ac6847f187c309880083cf13140d6415588ba02745194143909e0cac1a2410b82162122013c75f0a120dd43d1402582aa050c420814f146e0dbc2698505149612ac2408ac705b2121453384ad16ae2d7c1a3884910960aec480835d00161fa41cd8335083a009c01281e71086181423284b1174a2ebc5e4880f109a21441d88c9b186a2f9418b844d150220ac1b88bdf082225dc0828c3d18ae10a44188a2f0e362eec374823e8963213c056883e895b05540a1884110a20a64421860505c2125449585790f3d12562dc82e0890b24fc0d089cf150d0d9e564892906cd12062708a6f09c22b1c42189cf153a115e5528308807f115c01f44458d5611120f3c15505321414240848503ce2142248c31f094d123612a8296890b214c2bd88428903050c4208605108503b63af80ec88f72d845b5855f16e62ebc1b18bc9101e10243748bdc83cf079c25185f688cb1284359414d80260532228c841070a0d7a0bfc67b063e1c9a02fc67b06261ca2023c17f008e017a199cb5f06650ea602883a8889b20fc48c89b7138e2b1c42084e1146e210c1da89cf1539061613882c71369033601d83190416033207ec8410c0a0612007c00f10b603f2201cb6108050dc62838370889718c442482bb1095033e067884a883b10741b0443d8476134c51c437d94960df21e6c3cd14d910861b3841d96d62dca206c079009e10ec04b8562880312843f643ff802209ba1efc84907060f2a113c8490566089a148c849125e0a421e5c84905660944148437b883e0c941bd43c98cf210f44c943c38b8614ec2df43c18212213c1f78a04847708ec2b48a25112e12aa184ca851086277c18486ef153a29b21ddc56d12b507f624081fc8763004c4f043ad87f20fec49740c98ad2249c0fc40bd819202f40cb43a9809e150209ec13d037d0e6622186f683930b6449f41c18436072403b81c086871f4c38a871104e90cfe1a188a5067d0e5e500870111a10e3e552893483f307e42b48a25112e2b2a1bec32714a628942698a3915950db61338a6f09c228e20ccc2c105b21fa449f819884b719ec12d4369864e0f2a1b3cb8f144d0d8e5c78a6886c32e3c402435d971a29a21a7c99b09690d1e4cd8b78866b251425a4333928a2de2187cabd08010c2655e8a62860f0cd454a400b866a002a17dc36915250b661b48a9485830da400542a586ba199a13dc35d0cd1099e1ae8a9084770ffc33241fb87fe1f720fcc3470cc907de184884882cf04c420e404d809a059a050c56d0141069e0d3885083cf0ec442941c7861e21320d6c1d5038d066e27586150c0617fa0bdc6b514a105464a58848802309ec0084145835a0db2061c0c310a5043e1ef8852810b19bc1524073828a043a02ec3ff0fba0da402e819b0306021451c899d05b20544039845d00ba01cc0cd817b10a607dc5ab81e7033a20ec20f86710942140c42880cb0d16119a0f3c08507fe1f741b4899d152a0b6417883bb1519054640d85b7060e05441cd4085810a066c039817b10a607dc5ab81e704820f8442841e78b662112042c19b00e626dc1ff87dd06d205ec42981f716ae079c0428a9503f20bc412083e110a107e60bd885300ba01cc0cd89b707fe1f741b481e7010a0b64112809b026208040fb8b570736099c0fd841f07c221420cdc9b707fe1f741b48a3703f20b6417d884103ee2d5c302819b0ada2a741ff8a3703f21f741b482d9152a24fc546859100e617bc2bc85770be208ec16042fb938e24641ae830711ea2a32160c61908cd08ee346868b0a45066e42086210942220a039c9b700c60ffc039899d0c0a13ac248407387fe1f741b48ac7033615b428186a880c72b1c1ff87dd06d2271c0f38919010a0b640cd83990ada299c183835d12b628e202ec3ff0fba0da45258a53010a0b6454a805d158e0e645338a85034101761ff87dd06d2292c5298085152a0b64039817b10a6017403181f716ae0904338850308ce1a2c065885080e70bc41dd8a8c80c70ffc3ee83691496294c04282d909420e3c18388f5151901764db83ff0fba0da45258a53010a0b644208a3700e6181427084eb060e2a44546823b00ba2a7403189c71232137212fc6fd00c9066e16c819a849f294c177856882f705ec2bd824f09d60ffc3ee8369158e26dc498895b03ce0bec042819a849f05ec5638a3906de0da40058a8515261fa41cc8a6703420ffc4ce405b8106016c12789da83370e641a78a6682f705ec3ac88508333299c1cc417b86662a141b181f716ae0d842bd840d109e27144e383470fba0da454987e906ce06643ee84d302f6220c29f825e833306845468361027e080401d860507062a1404d8a8f077609043bf82c10332066c426827d062209540fa8297091a2a745528abb14aa212a1b3ca85081a27144e383470fba0da454987e909c228dc0fc81a10736) (ReplayFast.packedGroup 6 0x2d413f804910960e8c13c84f703220ddc16782cd086227c403e885b022a0dec2fc83c700fd01262d98844807b003c03688530c0a00f420f8974807b00f4036800f109e21344f586c100c900f600785b31089003e429884f00da0c9442683ef0c0a212c0278049109a214c036884b038e214401e8579011613ac30282e1025616e41e681450a6a003a045c03d0af2213c426885300da214419283ef033e04aa024c84906220e0c12a8a05016a012413c815103220ddc21d82cf059a10c4038807d011a024417583c701160204071856d037d04ae17082930eb613b429e813a807b214c42681c700da212c42882ed09d6213c30283250f720a4c5198867079a14cc0958525021200f4431814f08610bb6427884d0c0a214c03681c710a20c941f787d5083e0a4c3b3400f859a04ac084800f08621ee40a7803d0a490a4e49582e083df25e461e85510852198c20c83f10789071e42288510f7219c405084ca81f7249c13440b388320f12039c51717860c5c2a3856a80db213c426885307de13dc05984a10e9a21441f088490622095403686c1059e0b344b0884b0cf619e433b83d91272279c56f843100e60a844c9848701f61572036c84f109a02cc42883e110920c4425084f710a60bd40da806d10960d244d780cb0cf219dc4f3881881f709b417581c7121502ce427884d10a60fbc302885107c221241888255016601c40da80e505d61b04040884b009e038c2bb85790ada264c42282290ac6171c18f83ec8167213442883e110920c44429884f065a211403480fb0d820b3442580ab0cf6052419580a3127602cc21540fb865a2114429884d00d22a7442883e110920c444e3832709ee31bc5f28605109e0bd4542884b089e2eec51b81f903922a3c5528349135e032c33d86790cee03ec3af849a81f72e9c424805d05762dac3fe854d109e213412a8311127229c4227885305da0d6c17a884504520fbc624858d13ce21145ab884910a630d416589f9126a27b45648517062e209425d83c50832198c63389fb130a22dc3b481ef122a042435f84a307aa0a94518807b01f611ba071c4f702aa15a407141498cee19e433d83e1109e0b3442280691092095418884f707de18141bb89af016610ac149893b08ea10c442d8109098a04543e68a35029205da059c84f0c0a19e433b89e707c221240398a331256126a039c07307fd02ae0278229109a01a442783e11092095418884f707de032c48780a306920ddc17588a9051602ac059845901ba24ac0bf4349909e212412a831107de162a196c84f109a21441f0884904aa0c4427b885307de18142b688750b1e0b3c166884b069226bc065867b0cee28d42bf893906b20d6c1ff82eb065a01cc2c64349909a213c22786050ada212412a831109ee0fbc051837708a61c04454810905160d2401b839704e60bac002835b0c66173c481458f90ea15b4427884d07c2212412a831109ee0fbc17682f500da0d6c425857f0196243c2c5458d885609cc1498159007a19522c5c0a3072e161e01b82b90515028e42482550ebe0cb419580a30dad15fe51a86e7132515be2b782ea8aeb07e449383688adf02042b4897a8ad720944c2892287b3212436b800d135e0f622b4c5a50c4a17f22b2c4bb116e0f143f3841887e30fc42b0cc491059157e61e855085bf2f6416f455b94a628922aac83318c9041608288268aa3041462b454797922f7a28bcbc710190b0616087ea8017002c3f444bb99361b2225acc9b0fb1106664d851684871c9c1218728867f0c7c31286dc84db0d6c1ea40af84da02ba138c4bb04e106162dc818483cf15dc0f340a38eca028a0b3c167108105b6098816c836b12d442640ed864a03b20d6c1b503590c5620c83148557105415541c183822112152c33f109d004613382a4801b00340084145894a0512258c4b11095099e11d82668a130eec28440558c0e1ed43cc404381ce010c02a4543936e099a264c4c90c590da61b485688a1b0f944c9407f8c4a01fa285c54d101512361ca848c8a1328e411d45058c0a28ca1fac8450ada142209dc14502750f3620f8504802b0e8c2338731013a0c7c00a876501a50a0e250809d1379034e18f80d2829f013c0a782830ce9006e25286fd00350f2e3a684a1041e264c054438f89421d3428587a10a1a1bf43934381872e0bd2057c0af108909f64248841072a0f2c13e417182e2213a198c84515361bbc1c7427f9092095413f431587020fd418a820484fb27cc139400f8662003a08fc849012e0d9413e811f05190e261e68a0285570e2415545419472271c0fc8a85151e2b1c40d8308825b04b421540bb8a061192023c84110920e54113835f0076011c21588fd017621a229fc2b9154514ee22c892b155d14de27b87b70195011e215804704e5112e227884e82db080401d816c819f0a744c940238046008406741df83be07842254527950a09ea291c13300551456133895b1471113e424803b0622095422788a914250f0e422856d0906173c1e1435986b205da184caa70611143e0dc8bae8193294c06444d1908a207426845099172095a283c131026e0352282c19d08ba20ea27fc06901ed13c62bd885288af2a7422b4375864e07241878183108228dc133837489df17bc3d144ed89ee035226ec30f0dde24d226dc75b13cd0c3e537830e84d7))) (q (ReplayFast.packedGroup 6 0x11f42ea84af0932088c276407d9232271c1338aa510920aec1ae89010a4e2ab2036c07b00da24ac22c406d87a21ecc29b874b0e8e22e440e856d09ee1aac4338341047e112427987d30df21dac3b788d480932104428806d0092128c49581e714690126001884110a201b403a84f70c0a19e433b89e706e2212c1f08849057601745b587fd0cf62f9401a8bbb16ae0a6c02789c7146e07e448c8c6f0dd21aac61a884f0e5a2b7c43389b710361cf4006837513da1e14403831700fa01ec06c8563063a0c6c07380e9189229c441284bb078a10643318c6713f6261445b8ac9174a0fbc034804906560e340a483f907b901f630286ab073a11844c986cf0da210b203ac6790cee0f944b2406d97ca212c01a8bbb108221441f08849057601745ab80030536013c4e38a3703f2246463786e90d5630d442783ed07a202a4398890f136e206c495873d11aa2dac3fe800f06ea27b43c28807062e01b403d856301ce29c4624882509760f1420c866318ce27ec4c288b715922e9403480a3095a010a036c92b0d561184366801b132a1dd43bb88e8801f02a42518875001d012642780a30087213c1f78376806b2144425804f108213dc3028003108a15b41f2881d10ea0dc4286853707a21ecc007831f0e8e1d2c0d188b900f616fc2e180af047e112427987d30ee21db446a400f8d5602a439884a5125618bc13886530d9a16aa001c84f0006003c076832509e1003e0078003109e21443af8841109a212c503844e800721440408043001e2104425884d109e113c01a8003079a019435f86bb0a021192021c0350e9a12840078841109a213c425844f0ce225840218467062601b422e80ba8087003c420884f109a214404083ef006a12843a6884b089e19c44b0807d00ca1afc35d82c7019626bc0218035001e210409880ba80870d7c0b380ba806b000c0078841109a213c425844f10a201241c282130ce200d4114804f089e01dc14185c70c16214c42a8042806b01d401a808080eb212c0078841009204d442784510006103410983a3070a08a40278851109a159c47e8273022a08241058aa301ee0edc15f82c3049a02041f784310836050c52c85208093003c001884b0452013c420884d109e113c428867101020fbc42a806900860124129807d014e0b342188159156e0a6448980751256281a03ac6c10ce2119c049817f05d6171c1ad807b0c2205ac482874f0b7209c434183d280932134428884f001e2104425844f009224ac5034049909a003c428884b1082213c2278671010201240078841109a213c425844f0ce2119c428813701961a244d78507025e04cc00183ef00d210c455b8001049a1c044b8843b00ea15dc2bc807e80eb19c423380cb0d12013c503853d0eba078c44486fd04da01d43ab404988ce012447e820d0402281c28187670eba1d6c06580d50af21a2403f404387de08a4038818f0506010a024c04906bd0206429857b01f101fe29e888880eb01ec19f40498a06070a021c09906ca119c218824d12e1000e4288a970086003c420884b109a213c22783850ce2084c4288003108a15b435e832901861d6448e801302520aac01a87f70fea182c04480930502007400c80490f8a025c1b2808102060f5c25483a50f0e11c2021c851109a000c42788450ada1af400788411096113c33880c30eb2247400981bd0fee1fd4305801d908a15b43938243089202bc130807b08ba2752001c00f109621044278853003a0e141098003006b213c42683ef1082008403e81250861000e429884f001e2104425801d109a113c09a83850ce22144422881d009e0f0c155845107de15b421d8035094a128c04e892b0006006402480431082213c2278135070a19c400c8049061601c418e84b70d761bf40c282a10212005c2548127067a01d44d282dd032a0252021c0e100fe01d416682d5011d00d6007884f003a2114044884f001e21044258845109a113c338801908ce0c4c024845d155d000e4288845103a15b4007884104e6211c001803512aa061435d86530c9e010c5118274810321340388841070a04d4027808705e60934040830105f203dc0818127134a0c7411585c68113210409a8451070a059c557407f92560274422881d01ba0384312807b0326236427184d7003500760078a3906de271c0fc82d905e22a6c42286ef05822464420884f109626dc133833107362a9440d8be518de060c5d38c35003a003c420884d109e212c227867100fe21441af89af0a06032a00ec08b003a0084538811718922eec5b584f50a9a2a144038a6d062e2ab441280888117003c420884d109e113c338804f108a214421d88710a7601ec22e85a4811312c42b2407f801e2114420884d109e212c227867110a204c429d407d909a213c12984c880db21340388089018d012600f83f2807b007c010836a801f003c4e2800f0af61af4302884d109e00f4424831110a20ca44258049109e03b4427884904f20e0c113804f109a0954188870106ee13dc21d807106e215ba024c049001e2144151857b0d7a13dc3ac80f9123a144c00987f70fea219c1a0861f08921d04473872d0912091c23040498eb203e40aa884500d2004c11489bd028202ac006867b065610fc1bb403d801e00b4428400f8c0a2134427885307de01b4192800f094200f442483110706) (q (ReplayFast.packedGroup 6 0xc006800f002a213c00680031096001c4208385001e1d3435585110746044c250832506f6084407a872d07960e3c393841508362124023873d111a19142bb85f5035e1aa43ce803b056e0ad4312819707ce211425f817d1042268419b82fd075a074408d8412802b214c1df8400801f0034001884f10a2020400782291096044c003804f08a221041c288550426007402782290d561ce43388014803b212413c803b008e089c07280770506103406d88570d6e10ba007c00d109e2144040832500061aac422856d001e210409a838506be212c1d1804f0042212c027800d0746213c0018851108a003c4208385026a20741f2856d01020c94355803b058a09e40be8415083e106c00f809d14fa00742b686770cf21e844c9818515720f9a00ec3ed0ae229dc2338237142e27bc142873b056e0ad4497811f13420bdc081801d014a0a943e2879f0f05007e00688510006212c427800f10820e1409a803b04f214fc1d1835f003e00bc13e843b0092213c006800310a221140078841070a04d41af884b04f20e8c00f802f0876020419282c5083600ec0be853f07ca15b433b86790f42264c0c282a102120f9c4aa820d0302152c01a831b02de268402c80f68093012418f80df00f621c2024c3850d561c9c398892b0e7a1adc4d5806b09c603dc150801a804321243388085042a29f431789b3063e1d1c3a5809d1256135c4da84f90212008421d854b0c0e178c1fa4021959e055c030833a803f212c00682790006213c428804f074621140078841070a04d41af856d0d561ce43388085042a29f453989b301a6285c1548625051208f2007c00710950036001884f001a128407a874d041e212405486770cf2264c4ab89e710a216e40078003001a1d3425080a90cee19e44f3820f12ae264c428849d043e16e408886ab131e274439d87350b66218443389950a26185c27d84f304d6200417e855d0dfe01ec3b981c4801f21041ca803b035e058408481ac801b000c355884f001a007c010884b009e003c0c784fd00ee08a4206809d0132171c53e8571085e05fc42486770cf21cf44f3817710820e5401d828d049609bc55b8a1b041a1d9a007cbe51096013c0068a0d138e0c9c48c8c6f00061ba461a884f108a2a6c2b680730306214414d806d10922d5c227805d05762e94007809d08ba0d14282850916d628e42a082d90ffa206c2a18a8512022d7c178854d14da0cc45d78347140612c44f28a8108f6261441581ee801f01cc001884b009e214403688490076213c1ca8523108a0f94488856d001a0394010801f0032003c024867b0cee19e44c98957030a0a840848161041a082410580350a9605bc18e832b04de092c03a4049909e000c039884b009e21440368849001a0394542844f174a0aec0c1806700061aac42780731096013c428806d10920034542844f174a00ec15d8183063a0c6c24b8bbb01060124104820b0b51019e06f80dd1776019c115821d0092033418680c680eb05d4148400f8ada181427b80750a960c7c0074073908a15b4425800d01ca000c420860509ee05542a5831f10a201d4007400d80061aac00682b110a100364e38327123231bc00186e9186a213c00688510536212c5dd8be500fa21245ab844f00ba0e5415d853f174a29c4039867b044e2dac13987fd020e05b42a68ac7100e0c5c03f884f109219dc33c89e700760e5400183e500ea255c3c0816080ff312441284bb078a10643318c6713f6261445b8ac913da299c0e489b70ae901ce427800d00062144039884b00fa2124291803b072a013c42a82290d5601fc18f85c700f209dc1378001049629dc3e582ae80ff000c054892b08b101f600188510d56021453e892b13661d52039c00310a2003442788450ada0f94425804f00da21241ca803b0a7e01cc33d895700ea0f2413e810902621e040b0407380060034428884b009e01b4424805d16d60aec3fe884f089e2e942a6853f14e22f9462488450ada0a6c0c189c7064e24646378c35136e0da416c82f100fe0c7c03e85c7044a2b1c28a8acd14ce24042588baf177601ca03fc003015224ac22c407d90a201ec438406d908a20741f2856d0d5619c4042821514fa0b1c18f87470e960274495862f019613e426b87b5117212e41fa4049938e0c9c17d82f117ca30d4424805d16d61ff42a680030dd2201c18b8b57108a1bbc54d829b123231bc4db8369151e0cc455289ed159222dc4c2810509760f1420c866318ce154461e897917862ebc4808aad04f628e40508458806b189411285fc801b000c42788410c0a13dc425804f10a20f8442480350452012418f85c700f601e41ce806d0cf61c8c33b867900ea264c51889e715be16e415084c5132a0dc42a5800d095e0ffc17e80e901d60cac12d824b039e06fc1fd83f9071a1c0422082b7134101b6425884110a20f8442482bb00ba01245b587fd006a08a4027831f0b8e01ec3a5874717ca2eec5ab80030536271c51b81f9123231bc3748c35109e14dc1e887b3136e206c4d3806d153a0dd44f68785100e0c5c624807f013a129c538882509760f1420c866318ce27ec4c2807d116d01fe5f28c350dd20f8442482bb00ba2dac3fe8785100e0c5c4db8537053631bc427807d116e26144fd882d09760f1420c866318ce317462f82bd14e2051c3c8878f03b6) (ReplayFast.packedGroup 6 0x186c2b6886710ea028428d84a303c9047642783ef06ee076419540159272051400a4027909e0e5412a843304ee1234159842b023a009c380408780e2069404340e994ca03a2098c671112103ae5258841146e1384255845681d32f0c4bc80ea807f1ee401f80e881d72f0c61a80eb0a8e0c5c0984135953a21145258841146e05fc56582ee825f2f943fe84b101d622dc09740e9826a2132073c0e701d1044e5e18ba5109a2f940758547062e26140a789fb12f220b45e78bd1060a03cc38e8113078904be18b813a81d300dc15c8a7e814f072c4fc8a0d03ae0222010c81d0d5618a43a6802103f9002e053857b001621343fc88490ce21ad4304814d10a1029e42880a7109219c4005884d0e7211644958466814f21243388853014e2124005884d0e721aac39484a5094609044288841092a2122053c00b109a1aac424867110a22124005884d0e721cc400188450c3615b410b84b3103a1bb40dd86430c82229c01e400b8016011c428400b9092002c35e8851102211fc28180a7048200b442040a7802615ec422865d156a16642b9400b909221440748a070ce2140c3ae892b08ce032c344800b09d2097a005c003109221440748b6b0a0619c406589af08ba0f844208201109e061c503875f10a60fbc07e81eb07fa24ac2338681109631245c08bbb149626dc005801f186a28e403a8b5517ca271c27e8919084629c406f80a70ce2119c39f873702c215b430d84d9103a22e423c85c90de21bcc3ab40a78fe22a7405587fd014e27b40a040a79496029a07ec853033a11741ed82cd059e234a074cb550006292c4248853083e061c0ce884f0a5e1b0403289c706fa05ac16782cd02a6032424987f1048221042708a3715962a1421084dd066a214461a832514160c541f783cf08ba1dfc0ff882f01fa24645dd8c4917ca19c40c287b905c226dc54e803f1256029c3b4896114fa0ccc074831f10962dac5d38367062e12bc47f811f0b12074c5328985104a19245e189fb0f7e25e4414840f025d061e42488510ce2211440e856d0cba0584281818f0006211442882170c36140c464803d10e2120c4c187cb1092061c338881d0ada19742e584d902c207d44fb84670ef6181c39b85ba831f01d450380cb12561ed41018466830f212442888451082061605082e0814b01b452589490149028e52581810145060e4e3837d1496048c052c0a5123e29820c0c91902b904d639c8444825f30d4097403f807e2102092ca65024a04d20bfc37d1496210451b84e1159629820bec6e913c905d618d85a882df214c35a8206809f317462f83550f1e013a0b6c443015d04be07a8111078a041e20c812f020d002e00f800a82d70c1c005401f803e0c1a064c0c9060d047e45b808b0dd2047a0b3c09701162f0c0bc414f930a053a0b0c74b054d0566527848e819f2204067832a816713045ab8a81019a02ca0abc7d30f1a0cea0aac4db09dd05461d58462829f109c0994149865609dc2188858822b04142af8114828b19ec1bf414191fe03ba03ec2bd00fa1c242c9897a827720944c2813a80ff28ec03f8274827727ec08ac0f301ee03c620c83c481df130407880ef062e2e9c41286e9022902ce045898501e22f0c18b8029016504de07585a308222f3c5e88305083a115a09ac4030a1d04ce61a801c8263261400e412f9892155200ec55f0ac203cc00e83c482270af4089412b8bb21e2c27341298f561e9c33c85b8824f06ac4d1401d8832007462488fa816704142af80b2824b008c0ef8404822f18844f38866815707ec05582d9127e2a7420380a5061e109449a40ef89822994077808b022d047e5d38a648237318c08340ef977603ba08bc317130a045a08ac8b701e6261408a83c4822f27ec08280b381f603dc059411593f6044e07b8418804307740f08020803f07ec00f806c81930df419380c8822331a425a401d98d20072083cc690cb503ee63384b481ef319c00e40f5987a20d2079cc6f097503c63c2851681df0d8428b40eb8a9a145a074c785100d03961b0880681c71e1440540e186c2202a06fc2670d21036e537869081af06e41b140cd83722ec204bca7b176100460668010807b15b404b4019803200f2057c8e1015d006e495801a81a7160c0c24089811212f2007c00f1089001e3db8006819b02ac1b640c78f9e08d2061c84f04aa0fbc1ca8171006610c2057c34b0dbd02ae2ba806c814f061c47c804c80e7271c0e68072814b099c552408f8f7e023a014c9790052023a04ac84d09e60252051ca03084a0ed2008c30909c2109451c80108133211424185cf04b1025e40e84d90c3611a2040c08501ae020204ac8010dc1024e1f483f9021d02462738342811f20ac1bc408b948a151a03ecc5d18be0d34538835301de01f2044c849070609e412882b3052900e615c8038810316e43aa407f846608bc4288651046219aa03ec0f110b901de02f828a807300e424640758a061ec43e38adc80e703cc0a5405784a6015a036c1fb087901ae424803b12f9019e183893e80c30ae44fe404f87c60e2201acbcf17a20c1417f8713024200d2024c255109d011e42986bd0eb207b201ac3e30cb100be1f5820480431d34355848a802300444ef401f81f608ea00ecc6f0cc500562c38848801f2a740e4824f08ed003624f8740800f1cec30787988007)))) (q (q (ReplayFast.packedGroup 6 0x15ec35e884f04aa0e0c07683290431003605283bc8017024c42940058016001442885030eb21f2c425845d004208e40bd8841109a11b40138311108200ec100813f017a0032013c47f08950086002885100420a6c426402190960014428802108fe009c00288510eb2008422c867b0936233c23f800b0622211442589c508e613f4247829d023a011a013c841089e213a010c00b0622212c22e8021108a213c4288005005a002c42583110092271427e87590af60e0c04480ed04ba1c02010c841040200ec1c5813f017a00360b2827900b60312002c021000a214c005800310a21f2c017884b001a210401d820108ba0c44427825507de04e4227867103e2021c013400d8f96128440c800d0af213a422f805306e500be4288021000a214c20f8a970e9a00c42508437103215e44c9802e80632104427820110a6107c1f7832501f900be427896113d500860028853109600bc034822100160c44427825507de00c4010885107c22d5c005805d000603c427089c706fa292c033884b000a213c2278a3715960c3c19a802f09fa140c1888255002a29c45dd8c350576312448c8be516d627b407788ff136e0132018c841027200ec019839504ee052414b832b0e020a7a010c84b005e13f4002885300d2140c005802104820cbc4208605078209e4188884f04aa0fbc1c180b506ee10ac3dc8475052d00be428809b001600141888853108a00bc0788841040200ec01983b913c610cc42780a1018609541f7832b072a0e02017c003108a186c4288503119213644298217103a00f443e865108f10086025809e803f1294251892b02b1003625087cb1032045c33b8154800b00c4001800b109a2144010845d108200ec10087cb0a061aac00284a10c4204bc4e8874d041e019446d831301520034094848f0b72020c037867b135e135447186db0a92042403b4005909e30d4010884100160e540018a4b14720dbc42684ab0ab60c1c017861b127e2a743558851000a212c27e807914fa2d5c5b5805d05761ff45d28bbb138e246422e82011892007c1138121061e27b4564811314ca23fc4db804c805f213c001884d10a200840058853000a088442584fd00f200bc3558a7d02c2212c3e585030ada0f9426c881d156a0c84461812907521524303826306461f0c1d783a70cf215c412185c711722b0a017cbbb08ba2dac4208201005e30d41ca884d153a1aac53e8b570dd2312400f8227024200da00fc84d0d560aec02e88a900be016403789b7124a29c4542801e80f3002c420803b0402000c3e58503094a128c2f585f112560204094848f08da116426a88e30cf6213c2a48109044e16b403bc18b04e5016601d8395044e094403b40318042210442982410009008642887cb0a06214c426800b000e212c22e80210ebe293c02c88810936233c289884f0cf619dc51a899301a2033c4f3839d03e600c402588830336058406c8245063e02bc3ff84fa8043002c429885100060084427802f07c22d5c61a80f110961174426860509c2001437486ab025e13f45b5803680b30c9442740538a32151201bca4b138e03241be893f12320aec4288c49174a01745f289b702460c3c19a8bbb0b460c5c4f68ac9022622dc532898511fe27ec026882d146e03cc1e2841901ee29c425380e7031a0c740ba4021800a212c001884d0c0a214c0ce841f0d56214409784fd138e13841208a3706de134c52583070956036c0b086e90442246401f8b57001609e415d845d000e31242818ba500ba2f944278c35005e00845058bbb153a0c3c19a85a3062e014c30a85eb16d600dc16584c70a9e0e7c267812b01121e5c3d984490e5d00de01b83f70ffe10e41e7807d109e00bc1208221063e1d1c22489c9115a0b9429488e5021225ec06e805900f206dc0258153051e09ba03ec4fb00fa26dc172804d014e0412029c84d0006140c00288530d5626dc4288387186a2f94425884f17761ba45d2803f16ae002c02e8a4b048228dc25584e106de134c18380db00420c3c19a85a3062e00bc110891904f20aec22e8c49138e13f45b589ed006e2b241fb88b7079e26144fd882d009a23fc5328bc312f223ec08883c50832014c08d412f894224f43a6820f0aee0034473405394e2124403e403f85c224ac53e4037870621343748a3709c22e945f28a4b007e2d5c4f68ac9116e26144fd882d136e013447f8a65178625e447d8111078a106408d805314e211f43848037015d008600184eb0c36001442686ab0f961f7c19088c300a20084221881d007a227c3288221063e155a017c3190726105c01740f18c3615b443384a3094a21d42474005800a2104422856d0c36219c25184a501e1041642686e91082138451b8ba5149612c445b8985020a27ec07d83c50832046c47d8979178629945358a850c9103c6428877912c9031e07d811b01e101b62cc80ae800b0014050884c803f2e9442686e917ca1ff42d18317104a03cc1e2841901ee27ec4c288b71592292c00f847700da223c49a812f13da2ab45ab818103e2271a050c0030a06211430d856d10a213643e5854907ca031c0d38257025224ac3c985cb0ba2098c2238466800b213400185030d56085c09f8201108a186c0058851109621c426c881d152e1f2c464803d00f60ea42a4889f000a028418f80bd08762212050c7cb0a06) (q (ReplayFast.packedGroup 6 0x30d418b884b04f200ec1ef829b003618bc31f8559150a052c54084030a1e00aa003c0071096113c4274007800e2132007c84d0f96140c2bb84d5098606b423585fd0a92167c2d081e902d9002610982cf059a0aac197885b001e0e840044015800a000c425800d01762144427844f109a292c4e3837d174a2eec4db812309023124542802e801b2104002800310a2003461a8b57109201745638a4b146e0dbc27082690776019c53383350c0a0ec421b87cb10960aec281800b0d8202ec00f8161138e03543b381350c2a15e400a833306e6264c3db8be50486051c5dd844d016500364278b57000a212402e8ac70006292c51b836f1082138413483bb00ce299c19a860510a20ec43e5884b0576140c0058279064a0e0c00e86b90dd22f94097802301d611341998c3501ae038418b800d06a22eec54088b7012e26140158ba5062209541e080ad1402010c19c84750a560b243ca855300fd003600288511092212c302800b004a009c61a86e907620eec15d800d10920e0c19282790622095405882db05a628040218287056a1f8c0e08415083606540fb400d974a29940be800d17ca1ba4428800507622a045dd802a8043138c00d401d9092213c1c18325109609e442080050776181442887cb0a06002c4268311115609541e080ad00c209fc19c8475004e10c429586550f2a28140218553011a0b24038807f05d60d4409e4011947200140018ac700210026109884904f20b3c16682ab0012216c20d800e802b11342014011950a028a007c21310920e2c01d8279059e0c44166815b0862042c43782d705a20ad415b826501fe0462006ca8b17762f0a005c0050006002c42281a90ada25ac30d850301aa17f405d88510f962324450892b001e00440028003001621144e788410ada140c42887cb001e2134424861b01aa24ac23688c909b217f4425803b04f20032008c48f024e11640ea83a70b3e1684392872102a210d2007c005001621144e788411096113c427400d89a21aac12b84430b2e01b2003c8490576001400180bb138e0df448c8ba500ba2d5c5258ac717760a6c3748b6b0ffa168c0088aaf153a019c53389ed159222dc0078c3508120034002850301aa185431281610d5602ec3e58605086e001c51985790252264c24787b30a36147c28e84590ae209140f180510a72116c2e3807b08c21d1c224826b100204ac1cc86510ed609d42ee8090801b28e45658be5130a00744bc8bc314ca23fc4db800c801f2eec3748ba516d62d5c56380bb138e0df45258aaf00ce299c4f68ac9116e0a6c09a88ff186a29942048bc3001e11345404011800a212402e82bb0ffa000c52580bb138e032448c8b57158e007c4208a39136e037c5338be513da00b456488ff01d1003e5dd86e902f220a416f801c8017212400780050006292c05d802110a2212c4db812317ca0aec42786e90536271c064837d1232002c5d2805d16ae2b1c54281a10022299c2088333066a038c6248bbb116e2614213802f14722dac00a8c35178625e4205882d138e00ac47d8a810222052c03983c511f210642c4811a805f212415d8b57000a01745638003149602ec4e380c906fa068453383350dd2104419980e3116e2f944c28427136e048c14d89cf153a30d45b589fb0ac223fc5328bc3005625e454088fb009e031a013c605086e00ba007c0050006292c05d80211092214442589b702462f9415d86e90536271c064837d064e24640058ba500ba2d5c5638841089a273c0078481004e100c2878c3514ce0ccc4f2833501c626142048bbb150200ae5e189790abe1584414840f01ea044408383c4804b0094015402f9442137c42d4023938e292c563813500450056565801111fe0052016c0050006292c0918919138e2b1c5428010804f2b1c064848514ce104424089b71291008e2268402802b2994092802303be1e6a005c84b0016113c427400b8016001400188510f9602ec013885300d2292c4e380c906fa140c424884b05760c4402e8b57158e210451b84e10c0a273c00f8485086e2b2c22b8a33109e30d453383330af209541f78335091e04a44c98015053226bc4408143089a1c0444e840301ae2eec072811f08122a040668167178604cc5f28028804f008414d88508017212c4248279005e00ec08582b7056a00840ad82e905c60b9c12488510622001410980c1005a214c03482ab10b62634005841b00d62394132821b0412009a017c005004221444208605005a214c0348849109609e401780b9109d00be002802110a22104302802d10a601a42758849109609e4018857d00660354427802f070602b41f782c91402114c087815f06a214c42968a3d120500ce002802110a22104302802d006215f40058853016e212c034884904f20c44427802f04aa02c44f58283056a105410d81f680630014420884b00422144302802d10a601a4424827910721d9c3128283005f2124188884f07060472016c57b076205ba010c84b109a0084227884e804300b44298021000a140c4258849109a0c44420860510a21f2c00f8437109e28cc12a83ef05ea06d42bc80150252264c4d78881072d00b6425884d005a113c427402d800a00844208303003e2142010c849109a0c44425827910a200844298069109e0e0c0da811c804f21241c58119025a0622010c84d1092) (ReplayFast.packedGroup 5 0x129c006857d13ce000427f886f074a08b40808253008a09cc16a89bd0362043a006c0050012035404e8465094e213c1f785fd107208340068001072218bc084875d03590036427838507de01a4109832f055613fc437885b045a040c0808253095205a40b1804504e605cc05f800c80230014005884b042601a4197800901aa2144252884f07de00442bb89e7000213fc11684e300350046002884b0012035442880070bfa08343388005001220e40058069109e0fbc00882a1002e04243ae81ac8023213c1c283ef094a01a4109832f0dfa18bc00c800109fe21bc116810300ad003e42782ad15420a84010400d86160b74132400b90a2001442084eb001218142fe8579000e035425284948013213c005884d0d56001c39c88510c46185446b8009070a19c40428055042a119c3a385e7125618bc2c084d511c6091442f809504d6200408483b30b36138c0ab400990a2001c002800880172eec4278325109621443108625000e002c355800d070a1f2c10a808514fa0c7c317809d050624ac26a84a708461392006c00700161aac428803f1081002e624884b17ca30d400280030c42271c1be8ac70c362e9c525806714ce001c46b89b702460c9c0cc800b12322a740c183bd069e084c0068b55026e0c5c208884f10a2188c30a800f002222dc4c289fb0ac22dac47f8015000e2f940028ac718ba317c3c783550f220d5c1f185590c56299401587bf14062a14536401581f60f1420c811b11f625e45e18125150a0572008c0050006001c46b86150c462144425800f17ca30d431089c706fa2b1c30d8ba71496019c53389b702460c9c0cc800b12322a740c183bd069e084c0068b55026e0c5c208884f179e2f441828719099a0af44128b6b11fe047c5328985178627ec07d83c50832046c47d80290f7e2a1401a400f8ce215ec00983b10d7a1d6430382430b0206ca006c84f070a0fbc192831104f209542298a01007205c4218810c8017214400280070013210430288d70ce21ee4170892b0eb611540bb40078016214400480050006140c42887cb000e21140d4856d12d616e430d81a68013214c2bd86c70c8d001e00688511096001c00a8a39000a000c05d800b0d822124006803b10a2212c2818279071600244268ba5109e26dc016800f0016212c0068005000602ec004884d0dd22d5c424805d158e005451c89191496271c0648851053626dc06f8a67066a2e9401684110a162f9430d8a9d0022100c287817d130a109c5408c35177600aa007c0d51256003c5dd8be50dd2001456380030176246452589c7019226dc06f8a6716ae104445b89851092017419a850b10a2))) (q (ReplayFast.packedGroup 3 0x1c3558a7d09461294040885080132e9c0028003000202ec4e3837d1232001c338850300ea292c563800b17ca26dc0918063001a2144503813102c2032c4958a39186a1ed45b58aaf01aa119c54e80ab0c2a1cdc3458681014a13d4020814716aa2e041de89ed082223fc0718a65062e022c4c281150012023a006c84107c22142005c001000e11fc4284009953a24640028003158e2a1405140018a06000442686ab000e1ce4004800510a205843388055010a0354317892b0aee16040d685fd137613cc45840018a0601a4005884b04260cbc004800501aa119404e84a510a2004c42783ef070a003c20d8011063e) (q (ReplayFast.packedGroup 1 0x13c4000c00500060004422861b0ada001c10b885109b220742c282570132186c2b685031192260c2fe896b007a16542dc80d30c7a2562000c0010012) (ReplayFast.packedGroup 0 0x180011085000e00180f910a1000e4218003107d0006000883e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008804000080080001000000000000040044000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008804000080080001000000000000040044000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008804000080080001000000000000040044000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 86, 90, 102, 156, 175, 187, 206, 215, 219, 228, 235, 250] 0x400081008804000080080001000000000000040044000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
