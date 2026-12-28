import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0xe21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d875) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xce595242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d639c728e3)) (.fork (leaf 0x19623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d22c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625449883) (leaf 0x13583a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ea3945a8a5)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1181cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc71873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be35c69857)) (.fork (leaf 0x106a0b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb6565234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2ac4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10216d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10d197) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x17e2844f81f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xda1341680d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e2444788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x5)) (.fork (leaf 0x1da2c45682d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xba56d236)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x72064)) (.fork (leaf 0x17e2c4578a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10f1a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11518f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d232462889)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1962ac45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1422741081d)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1f63cc758e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d61bc35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1da3ac568ab)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10f18d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xde19c27847)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xb8569236)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f871) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234466851)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1141f5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d239c638a7)) (.fork (leaf 0x16228448889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c63897)) (.fork (leaf 0xee19c2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x115197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1101c7)) (.fork (leaf 0xe21b43582d) (leaf 0x121812))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x112a23)) (.fork (leaf 0x1622a452889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1da3ac668cb)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10615d) (leaf 0xd219c32863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xbd5732e4)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43d85d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11218f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x114a27)) (.fork (leaf 0x1822844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1de3ac738e3)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2bc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1ee39c5b8a7)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39471865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xda19426845)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43a869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11b806)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224446889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111b9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762b45582b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1101e9)) (.fork (leaf 0x111197) (leaf 0x138840))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10f1d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374688cd)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12581a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39462865)) (.fork (leaf 0x15e27c4788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbc5712e0)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2744d88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646a859)) (.fork (leaf 0x1021f43683d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x79072)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1131a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x14224447889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33857) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb155b2b4)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1181c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3946686d)) (.fork (leaf 0x17e2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10e1dd)) (.fork (leaf 0x18624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1101a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1de3ac578ab)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3346584d)) (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x11718d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2e45b837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023c460881)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xb956b236)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21e434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043e841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e234466851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62f45d89b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x10f1cb)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10e1a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xb5563234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c457891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16e2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11d80a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xf21a433865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d88d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x6604c)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10218428821) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1da1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b454831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1da3ac728e3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x17e2dc578a7)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x105147) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xba15426845)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xb6d66234)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de3a473867)) (.fork (leaf 0x14224446889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1101b9) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21bc35867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1722d452895) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10e1e9)) (.fork (leaf 0x110197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x15224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394668c5)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a23346288d)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2dc4b837) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x85)) (.fork (leaf 0x17a2b45288d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbbd702de)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a433849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43685d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x73066)) (.fork (leaf 0x1de2fc588af) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61dc39833) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1111a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x1121b1) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x10e1c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x120810))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d81f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x14624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x101163) (leaf 0x17e2ec578ab)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c52865)) (.fork (leaf 0x11218d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xb8d6a236)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043f841) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc5788f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a228448889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10d1cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110a1f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xb4d62234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1111c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x121892))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1141f7)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a815) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437869) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ca31452865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbdd742e6)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e1a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11318f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc738e3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d61b43584b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x15222414809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17a2ec568ab)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x10e18d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xea1942a845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb7d68236)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 2 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10e1f5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619431823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0xe21bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1d62b45588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f63bc768eb)) (.fork (leaf 0x114197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x11a804)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1141df)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1111d3)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1d22a453889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3446688d)) (.fork (leaf 0x10616f) (leaf 0x12589a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1da39452865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba15422815) (leaf 0x87)) (.fork (leaf 0x1da2b44682d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbcd722e2)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a26c4681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1171a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1131a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea19431825) (leaf 0x1f63ac5d8ab)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239452865)) (.fork (leaf 0x13e2444788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20238460881)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb9d6c236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c871) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de39c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1131cb)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x132834))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xb5d64234)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c457891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2644b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c434851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf61cc35863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x5b036)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d88a)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe60a68cee87eb053467643eb829a33aa0a7c14f19a90f8e0a78cd287c3053c66843df829e333a1eec14f19990f560058cc487a30cf463843c7867a31ba1e1c33d18d90f0619e8c6a877f0c3c6274325864a30fa1dec32518790ca61948c30867f0ca4617430598420cfc1828c1287770cfc60743af95e6209a1d6caf30d050eae579868087532bdc2bf439d95ee15f21c6caf70af50e1e579856484c32bd41304243848620945844385813603d21c1c6990e510e0612e82c686ff1cb433a870086fb2c2440d89b713050dee036827686f3380c702825f84be2c121bbcde3000237921b8ccd70cfa33621a4c7830f0a1e1c3c48295112e226c58c434786de0d4a1a2c1a315f50d0e51d8afb00ba2c12198c95f12c20a42017cb03055600bc159431b95f21c045c486fe8623311c624830d8b762bf20a7ccc90546332a0a6cce719d2052e0a586a50d4e2bfc0a78b0a82972bec0a5814d15fe1aa4585430199ae2d3c66c42eb99ea0a9c67b42e58bf62c02170ccb519662d2464540eb81d2327a005c00b195e327c095800b06660cf465780eb18c231c4641800b067a0c3c65780eb1962325c64c8c8b18fe31bc1a18c5e825731d45a38c7681d7327c62b8b3d18b1002e1a280eb067a31cc1998c65066231541928c4502560b941758301061a0b840058f9d1f362f52005c00b17c50b861708bf0861b0c445fd4301861a3022175c30118310b961728c2882570c6c61b40eb867a0ccc18783250652321c6448c7518ee31c46308c6318ae314461f8c3101d60c141758c1118263034600812b17fd03ae61080eb18350d1619e8333061e326c64e8c8b0682320c6388c630687313c6238b3918910d066458c75168a31da19fc33f17fa0a645ff433f85d6300219ecc67054a31a2199c30f0662314a187c333067a0c3c18282eb1846309460e8c1118263034600812917fd0cf61948c3286670c94620433186620ca418d8c3486630c9462143299856000c616432598720a7c61d431b85ca0c3c61342e586020b9460b4301861a0c04603430d86220c345fc431186220c6c7cd8f9917a50c6e0058be086230b845f7430f85ca0c1460a42e586020b946024301861a0c045fb430d861a0c3c7cc8f9717a10c3e0058bde861b0b845f6430585ca0bac60142e586020b945fa430186020c147cb8f95179d0c160058bdc86030b845f542eb85ca2fcc17583011f263e445e5430180162f62175c2e117cd0b9617282eb1f2a3e4c5e642eb80162f6a172cbe905c32bd45f2400b95e22f5a004c009170e002a16ec009170a002a16ac0091706002a15dc0091702002a154c00916ee002a003c00916c2002a002c0051652001a153c005164e001a152c005164a001a001c0051646001a000c0011642000a151c001163e000a14fc001163a000a14cc0011636000a14acaf715e62c52149caf515e22c4a148caf315ee2c4213bcaf115ea2c3a13ac00b15de0022139c00b15da0022138c00b15d60022137c00b15d20022136cae1001509ae561800a84d32b040054267957e002a132ca510015094e527800a8493292c00542479492002a11cc93d001508ae42780068453213400342279096001a112c849000d088e4238006843f2114003421d9086001a10dc841000d086641f8006842f20f400342119016000a107c809000508264038002840f201400142059006000a0ffc7fd000507e63fd800a83ef1fe400541f58fee002a0f5c7f5001507a63f9800a83cf1fc400541e58d86001a0efc6c1000d076e35f800683af1af400341c58d76001a0e0c6b9000d06f635b800683771ad400341af8d66001a0cbc6b1000d065632f8002832717b400341838bd6001a0c0c5e9000d05fe2f3800682fb178c003417b8bc2001a0bbc5df000d05b62ee800682c7169400141618b46000a0afc59d000d05762cd800682b7166400341598b2e001a0abc595000d05562c9800682a7164400341518b1e001a0a0c58d000d04ee2c580068273151c001412f8a82000a095c53f000504a629e8002824f001c29d8004824b001c29c80048247001c29b80048243001c29a8004823f001c2998004823b001c29880048237000c297800081df000c296800081bb000c295800081b7000c294800081af000c293800081a7000c2928000819f145400440cd8a260022065c50b0011031627480088187139400440c189c60022057c47f001102b623d8008815711e400440a986f60022053c275000902961398004814709c400240a184da001204fc269000902361338004811708ac000408984520002043c2270001020e11280008103088c000407d843a002203dc21b001101e60b1800480ef0574002407382ae0012038c153000901be095800080db04a4000406b824e0002034c1250001019e091800080cb02b4002406381560012030c0a70009014e0528004809f028c002404d81420012025c09f0009011e03e8000808b01ec000403f80f2000201bc077000100d60398004806301c4002402f80da0012016c031000100ae0178000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17841dd8c0b165e3032095cc8b191e04ac19440b798ea02dc63b451d9d4a1474753468596161364585814906651a0e05f80bd04ed1a063dd85b90c4119c657d813d036206b2334c20d00ae03d2332cd390e6a34ea1c9c39304ed198e4858911163117862f08c1e87870f0c65344a5894a3d8a330c4a51ec1197e1e18ca886230c4462545bb8b76316a32ecaff013608340f6465b960e207c49088c88c772224581463995fa1e1c3af46359e7a3cfc31a846f161518de2358457162d0dbe583836906de2c0c40f88d08c6b3cf451e8f3e8c67396416d8e5a8c57362c3c58d8c8c532bf43c286750ec5185e75288f91d4d18463a081cf052a182e00282928c13372410a8dc68c0b36646cd8d8b1b1a35fc5af8d768c07243458c45f38eee2bfa2f8c34d16860d5a157c2af160517b612e83fc8bd72c0c1598b2d055d06ae0d58afa8bd308543ea8afb08da01741a24147828e051457f85e78faa2bea2f2c35316de0d322f1c8f511e22c622b3c8a308c31184586454b961208fc25983ca87ef0d6c1ab43d588ce05ac21b43c795b2159a10acb01042a1f7c57d43bf95f61a8c2944341960605540ae8884867b0fdc585433388da158a187c2990a950c0618b8e9285d72bf43b18ba10ebd053e339875a829b01bc045827681d72bfc34d87850ef1039672c82e91cb5002e18085e305d605341928ce5029e0f1c1df800b061e0ccc19e8cc51966331c63a834101ca31dc65a8601189103966278c6301d631d465980e518ad03ae6388c5f18de321464b80eb19550efe1df8c7f07aa0b8464943c787aa0b841e38c97195a002c66345e39a0a343a180cd231a42178c68883011a25178e1928ce1081610941f1cd051a190c961f185e3078632b419283c71931178e66183c3194e327c6608cb5169632ca1e1c325192a324c1a08329860a31ea192c305077e3202182c3c30bc6179419283290bc20c122f2c3111899178e2dd8c5c8bc3306c02f8c1c8bbf37540038dd68bbb38440028e128bb72c1470f828f1c4117662ed85d916123cd45168f328bb72c0c2ed85d916123ccc5178f348bb72be4799844d1e691766799844b1e6912962528f5f0a8a3d72252cb09094a3d7c25a8f5c894b129458645d19efe0b747c043d19f0e00247c443c7877e32141e885bb066631821dfc3c70ba20c441df45d18b76317a0f6c1ed15fd173633d875a8b8b2bfc35187d50ef916f657d81b500a211e22ddcc57013a31622d5ccb3196a069e32a864f0529068e2a8861c80e32bec0d18071034d169615282928b470954144822c8b43247448b8b188b3f12d452a84a68b3b000414082350459166e2d987648b331d8457e45978cf61d8228ac36b06c2145431044179e2e105c78c4595943a282a2c9ca1b14151646585838908120fda23fc47f0521163e57d87250afa057c14a458d9612260c5da89848b17231c583457f8eb22bf20e8c1d1162d15f657d8529035e1c922bdcafb0fc61a74294457981260a4a2b5cea51d4e0cb44898b06896b12d42a28b088acb128c586409f8632027c18e456384ba0fca2a4c94b129a0a422a3c6fd15f115165478afc814b190c14a407796060acc0178b0907a60f2c05280770525101620284070525150e1d383a504ed150644a889f052914fe58388cd176a233a29ec8c9160d14ee4bf8b088a73194429bc653163114d64dc89b5136626dc14a864b0a67193458c45319e2e26ec78c452f921e245414a452d88b2233a295c73d1631112e2258a25160514a63918afa8a4f2c242038133079d14961fe8b5307ed017e02f8b048a47195c32c8b188a4316bc30e408d95f62c14271846709720b1c0d1808d00e20a4a28fcf6509be3d9a252cf5d1ebe129453f8b068a3b241c48082948a372d440d4451992ae255414845158b6a2c1a289c853110d0b2e1658b048a2334fc6a9450d96021ec2285c8d1160d14261c484d48a0f20cc148441d883a2c5a282c6710ccd140e7a382bb1e910cb6752832d1d4d140678b8f19138a271c14a44ff8f822c0227ec2951032234227bc389161113c659d80f889db39ec74744eb9db60aa476e44dd9ed21372274c3990939139e3bf8afe89cb0e3c24f44e3960a119c165449b89363dca26ec49b1ee10c1e1838b0689af26d44d98b1889ab12cc25344c5935a2c2a0e0caf90f820702122c2450989134e3c2877e898b208c58441c195f21bf40e086fa8933126457f44a189661282260c6770529125e5518b1886132acc24b4307860e2d9c18444b995f6119c23c44b79e2e102478c44a59eba12ec7af449b9eda0b547b744999556125e351877689271a84585449182c60a420d6c1ad15f512360c081c5052908ae0c1822b0529122e5808ad088bb117458342cd859a2c12241caf90f82120a242c813110d120e57c855d14461bea13fc27f04f209da240cb0907960f4c03b8405052511fe57d869f0e4511f6151866f0ccd11ee1958327052511e60d38afa88d30e64230c4cf09391166479845888bb088c466845991ee0a5222ac10102060a4a229ca9114fa1292228c4d10939113e45088a50521088e58388c90446233221fc2d305b20a4a21ccf8f1f3d0dde1bb8dee886b0ddc6f6443386ee37aa217c3771bd1109e1bb8de685d70bac680442585d633fa208c2eb19f9103e1758cfa881b0bac67c414d829a33ca205c14d19e1) (ReplayFast.packedGroup 6 0x2ec0b486ae8f2b096c35d45098a122c323c9c13303111e4658684d1093a1dfe0ea81d304ed1516581803b0a891df611b86ba8ef706c40da847a825b050c096477987420e7c13b4777836206d41494545960608fc22482aa8a4b149458544bb8a8a12ec58443758bfa0ca2107c37512422c1a102c205041e1b02121c24310422c0a3b9ceaf1d620cb474c8e7d1d0d1dbe44a82db1605130e585840309860ff23b1ce831d351d867418e948e93397c73946f19c6639222efce331c9d176e2ef85da8dd736446d246e99b2236aa373c5d91af518266b28d7a8bbb35946c0440d881a354a213cd171a6100ce0198d2a87eb345c69543bd86f21824730437986f21774725437986f20ef41fa84271bf10de61bc8e34877b1b941de86f11b791b9635686eb1b4d1ab62f086e91b2517862ec86e71af917662ec86e51acd176620685e11aa910361ee85d91a810f76019840d1a5900ce1f583dd1a310036007800d0532016413f80328c231cec0e586108ccf251c151869f0ce6199a347c7ef0d1d15b63f7856c8b1324e42c4468d948a1a322c3ca450b0d1a1e55c88b68bab2ae42ea45d395b61fa22e8cadb0d5916ee56d85d28b072b6c2c1450395b22a5a270cad90e91102e56c868684c713841314305860a102a19fc30519460cfc2e88cba87d70c141f585bb1949129628184a48df7140c37d46f98df21bea3afcf151e491d767898f248eb73c5479147599e263c8a3a5cef11e051ca67788f008e4f3b0421947259d463ad2391cea11d691c7e7518eb28e373a8475947159cf63a42389ce551cd51c4672b8e6a8e1f395c736470d882238fa1bbcdb106ed1c2e6d983768e1336246ce47079b0e3672381cd891b3d1c066ad8d708dff35746b9400b80163532212c00b1a95102e65183ea860b102c1828c7c881731e464843d19eea0f421f1cf751ef502de05b8d34877702dc699400b816e002c69b43258776346a05bc6ff07c6109420580b7064a338a37fc3bb1a3d1bf61dd8d1c87a33de41e8449b9ed6126a252cf5b09491bee7ac84a48cc33d5433045039e62140a37ccf2f0a0510d679684348de73cac21a44339d9e10ca217cecd085d13ae76584eb1da23b52275c4eb1dc1182672385dd86f238c2208ce010821103e6ff840e87f337ec1fc45db9bee0fd21bcc4270bb617746fa83791c0d17762ee8e148bb7176c71143779b8a0dda1efcdc307bd0f066df83c08bbf36ec1de44278de2109c2ef8db90c12372a2efc5df1bb11bc66d186eb9b1e1ba66bc86e79ac61b966a885e19a7a1766694840d87ba34521f5ccb9067d0f762e885d9081a0fac66d8cb707b917666828d068ba332842ddcc7919190c4660683108873302c18843d188720f442e88f8487a30f447c64439887216ec2e88f828b770f447c545038a063d142ec8f3a8a07140c7a74435886a3d0c2ec8f38886b140c7a6443388663b4476c443389d63b92217c42f1da23b5a217c4eb1dc51046208842f06f2383a217c5dd1c3910462ed8e2a881f103c20883791c1910462ee8e1a881f176c71443f987f2103c1bc8e0a881f177470c43f98bb6389a1fac3f507f20de470443f98bba385a1fac5db1c490dde1bb83f50c12374a1fac5df1bc10f7e21a83df0c1237421efc5df1bbd0f0621983c10c12373a1e0c5df1bb90ef621783bd0c1237321dec5df1bb50eee1dd8411016e337c1fc43bb9a0a342a19fc33f081e0fd41ef8cdc867f34146844311878216ec18883bd067e0eec2f0467f8cfe2bf2295c8f511e214ac22c460390ae0d322f6cea51d4e15ac301436f86ca0dba2d1cb0b099a17b229cc0010b4514561b485148943128458645058546141203fc29f013201fa29ac9b3136a14e429a422d800208d41c5822c810b0a7c042807e8a4317dc290437f86fe2be2371c2150fcd11a62348b0c8dc3187c5c886248dbf2bf43b18b930ec105961538407027e06c4099816489e313c407e46dd8e4a2bea24ec49d1619129e2538b0c87e70fcc58546db8efa2bfa36cc77915fd1b5e3af8afc8dab1d7457e46d38ef62bfa368c72915f51b3e3818af886070c0c58346cd8002203215dc2bb14a51b2e4c08b088d9326a458546c793622c2a362c9ab16150b5616a8ac48d87001442846c1934e2c2a287c9af16150b7616e850e8bdf0a942f746bf919e2c1a35ec8cb160d1aae0a58af70d551aee000822c8b9f027457b85ce8d73233458342a9855224fa35bc88f16051ad64468b0287970f2c584412d854604b2185c30b160d1ace15386c48d630a7c03f42ab85562c0a357c299006506a60d48afa87a70f4c58443c987922c221e7c3cf16110f361e68b0887fb0ff458543fb87f62c2a0d2c1a515f5062e0c58af8830b061457c4075800601d20c3c18715f106260c48af884430a8c33341f183e22bfa0f9c1f315fd07be0f78afe800f001c11042c985922c12159c2b316050ac61588b02855b0ab458146a993062c22353c98516111a9637f8af88d231c0457c468b910a2c0a344c6fb15f1197e4c38b088b4f221c581451791162c0a167c2cf16090b1e1638b04893f1d6c57e43e192fa2c221e1c49f16190ca614f85a682571ec458040098012145a05bc3e1016e32f41708cb3196a32fc3248c9f1946323c1948c7505ca31da05bc65f0786327c095865f016e0ca46488c79078216ec18883bd067e))) (q (q (ReplayFast.packedGroup 6 0xa9c14a488f85ca04aa2fdc5fb0255222e48d89271631201e58388b90d7910e640384391115201e58484391e221d7c47e88068c6b17d409543718872238431a8e691cf2398c447432586e2349c57d8af91a2621d41928d2f1a85203621c88e10c6a2032424c43910911c9e21c88068dfb238439344eb91c213aa356c3710df9176e40285da87f320141fc431186e20c443568daa881f2014207470d900a1c321ddc371077524c61b88324816f0dc405b437986e2201418883788dcf0dc418886e68bc30dc418885e0877b0c441b88805077a39ca019c31106e200ca372c37106221b92496c31106e21ab46d2440d86e20c4420643dd86e20c441ee43eb86e20c441f542e186e20c4417045d986e20c442ec8d808e03002c38046ff80161bfa37cc4390df1129621c84a48df710e437d4435887210d2379c4390de51d2e31a874a8e5318d4394442f91c210ba219c8e11d8610ca495c6351dd924a631a8eee848b17dc2fc82908487090c1228b06866317dc2fc8330924b18146af8d68923b284c50c8b188f1b1e3c3c68294922f097418c491395fa1e1c17549118d7a2ec435c4307960e11ec183490b94762c2a140c281050a09da482c36506a5240e57f8aab0d461b6a480ccb50c9232ca47fcb071cfe0cb418248fd9e3e3c842988f071e1523ee57c855111f31f2434448f186220dc41ee8511081a199469348ef9c8a2c147338e6911db18cc7268e2d1c6d094e7318e650c6638b43784247848e094c28748db86ae0d4c14380ba908f13ec5868ad1160110564dd841516150d3e1b4834e884b205c29d400b86e210944238d25106a236c00548478776002a41ac8751a2118d677383a31dd10dc666b863519ae336441a837115f920d609a8af88c6b2c2433f8cd8887318d45824311906a0c442af8438906b2be441a83110ac210e241acb03087201241884805900a2c1c41a88471605238676383731d89236e19280b68fa71f4c58348d78cca344a46acb070b6e24542c5433386662c2a468cb0d099a1422467ce451c9923364e789cd05291e4e0d88792919708f414948c9901e20bc366421d843a143a463c25d064120864108afa918b0a4428c86a108f91fde3fb8afe91872be4148866f104d22f65848b03052a1e9440d82290d6d1f7e32185590fbe191e5c7861e8c8b19143238b1891772c1c12185b90a7922e65c8850a8dab22cc5c786d4916f2c2457e811f024619e43d281e50b31032e58483cd0796032c20146d595fa1e1436a48b395fa1e1433c8598915728b445548ad9606289431d48ab88962c22454c2371135087e31d821f0b4d229e24f81c50dad226e12b86ba86e7226c49483731605226e4928b06912f00ec357415982ba056430d421d843a1b02254c4bf095612a244ac28b0be1223e73b880d9d1a3a74406488d85be0a4a396c72d0529222e788875f100e222678f8f21096e3c14785488790221b32442cd39038e34ea19fc14b0db50c167438e991d550b8618282e1067d2206731887f9c6e393243ccd390e8634ea43acd39037234ea19dcea506763a9a439c4d904ba0c645ba832290e314ac1548b1883bf2bec34c850f03be1b421fdcb0b067a2da41fd486d9df23c2a422c09b01e9208e4228afa8d4b208c352484395f60efc351884290d734e43a08d3a90c735846b441db95f62bfc34b86d103b6139a42fcafb15fe1a5c36d81db0da1215e0bb82948a5f3a942978ea690a30a341438276909f25a424f484d9cfe3a1a425cd390e7634ea424cb0b1e0e12dc3ac8f0f1e3e201a423cdf1048a37ca402cdf1048637ca201c403100921163518a3b077e210e0a886d0901b1c943b987271d7a1ca4217880c90731e0c41c45258a4a2c2a420ca3b14151eae57f87850f5520fe2668ab5161520f611082908a4b096c292483b83ae166241cc789163120de74e8eae8b1f048408e81530b1d20d66f882411be520ae02d803884b3096435d4829815a2c5a413c68902ae1a42412ca1714422c62411cb9d0a8d208651d83be901b1d64777880710173bf4404cf0f1e3d201e37c86f3093619841f184dd07a120162008b1690071e1c14a48018f06178a3ffcd691afd1ff6511863a8ff718ec5d885168ff316c419447f78f0e170c36947f59606156431d87b302ba2e3c31147f38b5a0ca23f8c53b03ae197a3f7c55b0c76057c2a3454f8a9e0c3a3f5caff0d2e1e1436d47e983ca06f436d47e788c22c2a3f2cb031436207c3f0c5a702b21ada27ecb0708ba11642db84fc8fbf156432186228fa7116414a88190d7d1ec65848a1b12821ec23e5c43d07a91f1e583881f151a14f23e1cb030aba28ac2d347bf923e15743dec5b90f9218723dacb07052a11642db86be89772a4425d8b068f6705740ac861e8f632c2428d87a48b83170457f465b960e2a3432d43c58f72143205dc0b9017609da120c24304822c1a1d8c3b1078a129a0f9c1f116a207ca3d7c0b901761de23d6c291061d1eae34d86da864f2be40c28b4d031508f6583823d064e0c2a3d4c553061d05be0b782768f4f14d428d85570dc10e8e4b18b0d0746256458542ad855a2d9415844d395fe1a6c26947a59612197c353881b0f4319e414a46d58cf21b523cfc945128e0a423cdc8150d9917062e087870f2f139c5d286d28a3726dc4dc829487272bec28d847887230e441c940398072) (ReplayFast.packedGroup 6 0x13e43e143eb87d60b844808c9e9523154c35a4a8f94762504505494f96161de412e894e90cf219c434861c94e713145db850e866f0cdc4878a729513097426c8934950f0f046ca8da8867b013c19e41ed80d207b2540c4eb1df10cf6202833c94ff23fc2754a098c7228223e6c13107950f7e02c8b0480c30c0c030830a87831f341e043778f9a1c0c6c283771b321c346d6871307be13b439e871b1ca20b9c73387591cf2289439345db8f9a176a53cc7cd07bd1c2e3e6870a94ef1f341bb43798f9a0de21dec7cd077929d658484b307120f4a539c8b90525112e455844b160529c63ed86dc849b093435d4a6f9e0a2c2c2088f0f08721d7c77c87271dea14c478f46af817e015c35744ad895a12c45164a6d961609742d1807307e529ae0a483fe809f0c84027831894d3247c2ae861c94cf394c4774a65929a2722460c6171d25218e6cc86050c56218a45fc4fb15a2129a249c4d1099a124c57f422780ba03e20bfc17f118222fc1134415882610541494a6195fe076c5ca885e94bf2bfc3ea82910d3a139a52ecd390e8a34ea52dcd971abe1822221c44311562c0a52ccb0b0d822f043644a559e0a0f6c7834a538fc61a8c3c044099e2e3c644e384088d9f396472d80e511191a463678b8d0d2129461e58135826a2bf2527c121024a1f4a4aecb0712ba1172494cb0711e624a2526ce590a82396a525cb0508da01741634a498d420882226c46d1609112e225844d1612287457c4a4796022b42522c09b0631290632985590c3528fe32586510a01201657f8aa10f121b623e6cdb70f9a36d205bc805016e28f469740b7816e351a51ecd391a76349c5ad8d2488133c5c2048f1888e711cc58247a98bf21ea251bcafd14fa16e409a87bb093d0f86584867b103e0f845e0853a94671f545804a3185be2c12365caf90f7223822ffcb090d962ecc35345fd8bfa17fc1484a2f960a01741634a2d836e06cc58b4a298b5e0ca2513cb190f122a1436b4a259d163c7c74e8f0f14433abc4ed8964942f344c2138af91a86351443a8d2507e9284635c8911141f0dac5814a0d90a20d323e1c27b0f8528264538294940f2ad426686c08ec33aac75686171d261d82502cb0b0d4628ec3604a0386860d12494c81d100d1f0e1b083568e132c0c40a87c28e071c243818d8b1b1a360c6bb8b5f1ae905f630f817d0c391d2e12a83188e53396472d8633113a2c0a219c4330e950fe6219872887830f041fc43bb8776351a402c0b71a911d2e494874a882324a477f440f881e20142088e409403103c71e473d881e38ea217cebf085d17b61968b070a5e1cfc39e85ec88e711bc5858a3b08e62bea237c46f16091f363e68afc93a715244e949d1802a27424c3c0dd130d077e0ef8b0a91530a1c45449e5923e2792366c0ef0d9923f622088fc8c6b2c043ed86348f271e4c57c49fd84f60d5236ac6d515f90f161e28b0092b316c41ba44d592a62c344a0895909aa2c224fdc4bb15250e6e25d8a9485130a241cd48c5823623124bec39f12f9102621084089223244458347fb8ff62c0a12dc38b04b616724fcc66f04410ab61568b02896b13ec25a8a570ac90ebe12083ae884f1ab421349f39446087a4f7c81f1436169a4f5cb0d0a860f0a4f2c5b913c927a62ac86b493cb207c54688d293c719bc24f439b8736226a4edcebd085d27661d189530785275657d8a3b0af9274e148869d139127463bc889a939f2be42a888e0939319cc11049c1843a0a52366c0db114220cc36649bb9062208c14a49b5918a0a424d8c395072e09da187c54d061d231606e80d7118926be40f87c28dfb03ec59980fc85cf1bf439442e385c60b9c58b43dd87ba103428888751a4924ae75584eb92563aec27549ad93923c620f9c1f315fd26ae3108b890c451cb6398872c935332d40878cb2934f12dc2808b0a85cf39641738e5a8d9b152440b86cc85c7396c72c82e316090b9e1738b049347017407e4999962e116c0db8478932f396c3198865160521be717886f1c5926563698ba30db112ee25d8afc931717243f94987889e1fe2147c28f16092616051829293072bfc6ba862b130335fc6ca48f995f2157447c480b9252202a4bfcf1f0de518a657e87c90c510c261848afe828f051c2f4497d846609e444d46059b3618146ba8d7e92f7146c287496f8aa20c3a3c6c55d0c3d107678b8f19082e107233ecd8b0f1a363209ac1350cfa2be24b6c0970d61250e05880b304ed1026204841f16160a4c4e2894292d73abc4b4cf1f1d7a3c3c217896592523bf24b1c25d0641258604d831c92bf119c1a2495d8b6a0a52209c41313762c2a121c0f5168203da120c24104862c0a271c7d70be50b2e02e84e2811b026c18e403595f602345828afb00aa119c16580350971256e3dd85b90c39254600183370525253e0a283f2929324cc07e494380060a5249fc8330d9924f657d81a9166606aa046c05d011924ee50d88bc927308341a2467f813603da248c0f9009603d209ac1350cfe2c2209cc13904121242113c6b70fc2089a49bcb03103e286c35b87e5044f089c14a41cf86e60d5a0e5cd391a76072c0e78292926b026c18c40a58c82029219ec14b0d460cf2499c105020e2c5a493c0a7052523f657c843b161219ec517868891c32be433d8a1d0d11021604c808489cb2c3425984e49173)) (q (ReplayFast.packedGroup 6 0x2c0c02082d9055d2eb674e84eb0e4a1dcc4ed84330a3d2eae08c8b1685630ac45814b3184aa1aea159c88116850ac61598b3105611b9637285da83bf077c4e04ba9817a025c07a4ba78eb22594404c8090e4d2e8e1cb89b105021aba5cfc41f08420a4a5cec5590c75105678b84151e3119867448e990ec2198475549c98d4227225c7c20b01f127e64fc8b088cd719ac34a8220825b074c09649f9951a1ec24acc5830ad1090e04d82428cb71a7c4fc45b195160dbe5428b1882ff0da450d8a8d0cb60dbc2d88a9b02fd171e2e3895896c32c2440f8a1b151a14ea55bc6331c592a9637887489467204c49f4217844a085c262442d96060da4155442b903a2622211c42d0856108c172834c910f2a9458645cd95fa2a342e643419b160d046c6447d8d3e11f2417cb610c35114e585883108a51bb60ad861a8847108c29ccb0115a113fe417888688532c045684423956e2be427f8ab715f21bb45198b0d0852108c216842b03a60d343418539160928ce57f8afd14660f12579c3d3079e12ec57946ed95f6119c5824453938a1b22211c42d0856108c1b98356884710ac21483c3161a2adc57c8afd0b7212742688aff08462c2c25d849f171e1a8c2398453160a22543de86ed14661b425c7cafb08ce2c12229c4671609108e57e85b9161a2adc57c8429084610ac5c78453093e04d41e783d709392e4640f858a971f2bf4546867b093d1cc657c87310aae151a17ec2fd16452e364e286c297131c6c1734b879b422b325b5cd2516d62bea5c2c1550c412e0e2dc814f951a053a5c0c5b9151a199c5bfc53d102e0912440ce45160a2c0c717863311012de634e8a6496ef17245144b6b80662daa5bac37306a11f1e2dc87c686eb16bc2e3837496e30d041494b6f96022b4242bc85f0b8a087442b85f296d7144446b83dc84a739145828e391c9a094a4a8cea51d4e0cec4a8852e82e32c2440e817096cf2c4c494895c96cb205c29e473b8e761d0414a4b4f969e2b9c581430f861e0a425b1cd8b1b292d860a0815b0db92d7e152829496b711644694b5586ba030a5a7c6e10abe00ee573803b0c412d2e0a0861a969326fc4e18b18965f2c2c5978290968f1a8459c4ab7956e2c025a2c7870f0a1f4a229c4bb08a60f5c1e944bd961a12ac25e84a68cc30cb473e44dd8cc21372596c4ab095e2c5a562c4bb151a0f2a55bcb2d15a129be6a78ac48a3f147c53743dd9a9e2adc1ee43779cde147c1bb44398a3e10e21b8ce6f0a3e0dc2478cd4f156e23c2406c51f1019212628f88488e4f147c39347499cde1d22188cab71a9e0c4238ace6f0e2913b673784ec86f32adc6a783788dcf2adc6a786e68bc32adc6a785e080672adc01946e5956e353c372492d956e353c496440d956e353c20642e1956e0b82288cd4f0a2117666a78ab70bb11c066a787008017353c0058d5b1ae5126e28f849a89bb147c26e4b439cde39da5a0cd4f1ab12cfe6a78d56967b39bc73c4ac9967a2c0c56482b2967b247c2b0861c8f8f247c3e34b3b8b721eec57a81550c392bd658187bb0d022bd43704b2f8a321a843604b2d965a2bfc5978b0496732c2c2ac8553052a146410e4b3785d62942599cb0d095612fc2534b2f885610a4216842307aa2bec57e8b2f05ca0d32597c7bb0faa04aa596cb05085610a421685390f2202fc1a64b2989662c92593c9c514112c961e983d7094d2c8e58684a716ba0f0a590c61d05ca0d3258fc5f5014a189a58ec8a708b92c6e1118ade95930dcc5644b1584462b82589cb0b0d3226e45394b118caa186a401c7851005023e04780f6961f16e43dd8b030bea0294312868115eb157c01dc3730555003601d80bf0019294636b86df09762942357c03b0d5d0cf619e852895e704d424f4af19552074c577c683069920a60dd81e50989030e1e788290796030c1e74a7196122c3425584a701820f4a1decd4f1cde2adc72283bc882b105415288cc930b2bec2b9874114e115be2b7854e8dd31ba41e040a7829614a203cc0a700f20a4a018c0630062261228fc51f15de2c2c7b28ab51ecd147e28f8afe95df3d9426d8f668dff353c6ac86fe8c0b36143024aed8b662bae56f8ae6934b052c26d89a507f50b2e1658b0495d32c345684ae78c422e2c3124ae585ca0d3241dc1e510750d063c581fd15fd0576581834102ba2ee435a4ae3851e0b941a6483f899a20fc5024ae18ea61a0430e815509192b7e24f848d0dad04b6098812c95bb2c1c40c8aac924b2bfc6bb8d8312492b6e58684b307852aa658684d11525139658684f909c92a9e5538aa916051dbe72c876f1cb52a9e583835706d62a9a549cb0d1526127256cc11501ed2a46581891f15212b5e1b48abe804b08fc4d8802505552b564b28f0e95a7288c5054171961226dc32f416f82e205ba566c6eb0bb5157e2af804915f12b26024861c958f0c7c59f8320958b2adc3328af9039626a41ee4ac39b1607ec6c64ac183fa357c6c68d6913012afe05a8354957b134432e4abb960a119c14582c695730dcc1ab43eb87d62ade63a82e518ed2ac66b58d7f14b5128e26884a2955f1cf47284aad960e247c5534aa9960e0d5c4908aa78b72162a552c4b3071e13945ae84a695470d9454ec0b506a52a6e429885505212a5e13b809981320c6254acb091436197a549cb7b0ac90bbe17783209203) (ReplayFast.packedGroup 6 0x115409980c3015624cc59680c5079903362fa8c06810f2c2c3d589c0804f00345858afd123e16e458087bb004e0e8c4a9894112aa255c5868b091dea0914340861d0ab2154c28c83291816021c59184fa810f2bf448f86810f7604ac3168c9f0b7218742ac8b0b02da14047a98d13126202dc37f8b411abe35b43818c8b07d6285c59f8d690c0a1c2c6d08dad14f2103c7828e9315f23c9c57f8d75130618ac3b487d51b522cdc57d8d2717ce0f0422480ab088e21d43048a011c5a1bac71b85db14ce394c59e870f0e2a094c5a18e8d1d3a1c943b983f90eb2211c59984a70e4e033478f8f0f12ca10bc3308bab0779009e6d08b01001a300c0c185f507be0b94585847309a2026c5228ad1108e2b8c1a68bcb010e0afc584814d04c219a40138263019e03d21efc5f5193e3adc57e8d13126202dc37f8b411abe35b43818c8b07d6285c59f8d690c0a1c2c6d68a79081e1eec2dc891f16163a4c57c84731e4e2bfc6ba89830c562b446d48f53078228045658acf108e1e8c5fc8ae31c5a2f2c5058e371dea299c7298b3d0e1e1c541ef847315c6282c50a8aff15fa1eec2dc891f10ca290432887c490cb11cc5718a0b142a2bf43dd8aff0cae2c2c5e58b0915a2300c2dc891f1816219455a84a7179e2c12432caff0bea0b9458588570dfa02742f986d30d42200c464824487bf32d430d83dd10ee182472d86eb0bb6177c7318b431d1a3a74392877305ce276c28f84eb0cc21d2472286f083072c04006884715fa2c2c48f86810f7616e430e85590306300c64583eb08e62194095821507be2bf448f86310d010f7e6058ad101362aa40ea81d316460e544d8868307bd21962ac8d13126202dc37f8b411abe35b43818a17167e35a4302870b1b4236b453c840f15fa1eec2dc8f0516163a4c7938aff1aea260c3158ad11b523d4c1e08a01180e1f540f587d917ce182437585db1c72299c7298b3d0e1e1c544328bcb14163bd450f8a1510ee220c3e28e5b1c5a177c32685011d6e0dc25d5ccb3022e2eaa1efc3df01e9302e25d84b316353026401876b0ece0872432ce931e4e21bc4328eb71c8a094c3788e5b16861d2474686611759301e3dd812a980b28a4148485795fe2c2c57d87d50d46215a601cb0d15a130062e087ab05292ffe50d881f0ce626225fec28f0699198e5848a1b0cc5289e55a8aab1525195e57e85b90cae19643e2ca2715f9198e2dc891f1612207c54689e50cbe26cc29a8ae70c461f142ac866313f12dc615386ce923b200c52088388baf200c36d45878b0e175a3d0c62b1aed060e58489f9030627922d2cf171e321404210841f0b4915fe50d8a8e801b00345808ad083f707ec5b8437782ce04b215ec7a10b190036581837706d22be4586800d15fe1344582827b05620af4522437796062c0458684fb17f23adc5678acb1c5e344c49880b70dfe2d046af8d6d001a322c1f58a17167e35a457e85b90f762bfc2688f531d262be45828e450c6609ec3e1835706d6188430e804902aa0ddc22482af057a29121bbce7d15fa16e47828b0b1e4e2c247798941151a14c429f8535044608e40c1867d052a368433c83770b1a15fc2b581f912392fee10680f4829b2c34554879103aa0532182c51f16860c142754bed9aee365452d8bed0cf92fde2ed86eb03fb362c6c6867d03fa07ec3054ba39b1636340fe81fb087d0036580800d15a109262088f0e80533c5c78c89c304922c62006cafd16022fdc5d184bb151a2c145868afd0f762c0c57c827b001a2c3427d400d97f2179409582150faa1f5c57d800d017a059c0148b3117bd2e8e5d18b0497f30b942f24ba395fa16e458087bb0dae127c5868b0317ea13ea006c44904f6003459a8ba917462cc41e5813104ed0ea602f83a897ef2bf42dc8b010f762c0c5848a8d05d6127c5fb8b0d09f52fde5828bf58b721eec13d87c30be217941ab82e506d62c525f9c9b115b52fc62ed873b03e21baa5ecc3cf16f60f22537cc8b1a262f64288800514dd16764d8859c97df38bc5818b051c8a18cc5524bed90d614425f5cf0f085e25925c2cb850c392fa609980c297cf344c57c8afb1a4e21d45e84be59c9a2f525f1c28f0be1032e1ad80ca97c30a9c149492787b20f5c203892697bf1a0c1a64bdd9b5a29e2216cb03008610b2226c44d15f52f6e6a18b3e97b3322c6898af90a220f7442585aa97af184469d4bd59cc62d0a5e9c0d901fd0e161068384869f09ec1a74bd187ea14420c7c28f0be106160c78184979f0e541cb8683069a0afc4288bcd812e0c625e5ca1b1282282a32ec1430cb92e7e5cf8f1897931a0c2f2447593b63aac23a46b38d3626e433c87850d652f1e4ed8ba692d7399c38d8b3d05ce3a2c3ac8e9d12d515e62888d6a84c3027c18c825f04c111de219847589d6147a067c477019e11d20f8c5110c1101ce23d857880db01cc0f8402980da26c4428802906991ca672c8e5b0e52226458c43379d4a3a9c19d8915066d2f0e3048acc9783398c5a18e8685bf396416f8e5a977f094c5a14bbd903e2a520efc84303bd1cee69c8d3b03960a9439d4bb79d26360c4318dad14f21cf46bf8d950e2239446d48e6707822cf471b87151c9a0dc24b5c96b0e4d2ed600285aa90af2bec42b8b0a8af30c8418e824f0af12ec66d483c0975f14446b58d7e924f0c8402789268083)))) (q (q (ReplayFast.packedGroup 6 0x301a024cafd00922c2c00686cd16062c04582827b0cce091450f404980922c12096cda1176101264ba8471051e067c0d08b0316022c2c0068af900922b0457e404996121124020804905ca17d424880f901ea02742b681a1033a2be444b8b09089202544d8812d04ee220c3c9813300fa2b241aa456d95fe1f54184404996122bf41478b2b0f7616e457c8b0308920a3c585847306d60d844ad8b3b009204bc1c3856d10c2216441981ff0d7e20a422c4b2b89f60d5a564c36716a9027e57f8ab30faa027a560c28f16062c045858a1f05ca0f345c08a3786d60d5250fc00d16022c0c2398a1f09f60d5a50fc36b06c228da4bacb0112ea2c345684975960a2c0c4ba84fb04f617c24bacb0115822c1457c8b03161625d458089411612255c4aa824512a6287c27d827b13660dac1ab4ac1961a2b42540cac9055d25d6582897505ca2c0c13d84fb069925d64ba8b0494a33c5c78c89c30a673c642808a3f137e14ca1efc3df156125d657c8b0312ea2c2450f8b0104f62b4427d89b306d60d5a4d9cb03089209ec57e8af50f7616e459d8aa9069a074c6058b23072a1a0a4bac9b31609201e4ba8971100d26ce239800d160213ec57e89b3160609ec57d8a3706d60d5a51bc95b0d02055451b489f960609ec44f425388b2146c1298294944b1d647338727167a28922bec1290af928de5468b6693671f0c5814829961620a434c89b30dbd204640886be87832a34494431186220f0250fcafb16022c2c006847315fe1f5416e885712ae09146038afc90af2c2c57d8aff0faa208c5598856942f2c2450d881f0a7528162598b228d171ad45dc868a93832c2c57f8ab30d3629cc0f286d89367075c539496195fe1a8436c49279d5e2f1a44fc36106ad0cbe74f832f1d0d220e582843f0526092c166487789660f0a432c9b309ae178c48c853e901b0b0c07a48098e363a741738eaf13b61f8e7828b0b16123bcc2988ba68f431d6440446eb953628cc148466993622c8a316c45913c9152e58684b3164511de3a48e591cb603941dbc89f0b490d1e28885dc867b357c4964331821203e2190c9db08ed0b7e4a08b0885bb2c2c559883312aa2812129c831103a1b0a101caff1566172c3f1809f8d4617ca006cb01001a2c34568400d96022b44006809f08da2c1204fcf5306420b74584800d0c5a0cc426684fb094e142425d8b0515f20c8416e8b0909f6033c316833d193e0b846898d2507ea2c0457d8931016e1bfc5a08d5f1ada1c0c50b8b3f1ad2181438580b5001a12dc77a8331099a2bf474984731e4e097423588c7013e013c18c8aff1aea260c6d082df060a027431587d51b5e36a4716851103b629e41e0870d0e7a38dc3048a671ca61bac59e870f0bb61c541298b4304063c1c75b880c84072bfc1018823052a206448783470a150cf6006833d08da2c121d9caf907660edc0c4c1891656061a243c325167d0cf657e800d160218b419082dd09f616e4198847315a20cf4266849d03aa074c0c18b04867b13345688afb0fb62c2457e84a70a1212ec488833d1609120650b8b3e867b2bfc57d825d118e0c64101890f013a076c14a80030ae60cf21ecce6516850b76316800d15fa133416e88c716090cc623983a307122c2450d8a0b17c613ea190cb01180600341908a8916090c8600684cd15fa2c0431686691612120448f87bb0b722be42398aff07b229f451b849f0dae0c8406683cf090e12cc2258b1515c60cc450543d9960218b4006866916122bf424084cd15fe152c48f87bb0b722b2c5678847117e142425d849f0dae088c5048b15069224742ac8ae3142a18ea190c3d9124e0c840018a091032243c469454b801a2c04316866915fa2c242408af9089213343dd85b915e62cdc1ec87a116120f64224825b099a120448f85b9179a0c8449380031006206448786bf0a9604c4341828107991e865228afe8cd32bf456882dd161a13344638b048c5b2c045688b0d001a133457e862d1612120445f84bb108e2be458184490b721eec528849f17ea2c1231bc27b0be118b657e8a8d1602211c58185b90f760bac24f8bf51609149e48c868089030e24601442f820e2c241c48b2d09010fe671b8be487bf1e846ca42b586d20ad21e9cafb1a4e21d41de43cd86c20d52197c7c31cf90c1669c8d3b0396073419783350c6d0b7e584844906d2010c13d8527087e0ad216ec7c716e62792162c511000a2b040e54263996a0454659426191de2cf45828e9304c20dc45a1876f05be2fc412942619d2613ec40640cd96120f4c5a683cc804f2a0421c400d9602300c0668027108e11cc585800d16022f8c5e58b0915a22aa40e981d503062c12101c5b7122a24420c1c8510be103362398b0b001a2c04423802717c62f2c6898931016e1bfc5a08d5f1ada1c0c57e8f2715fe35d43158d831b321c2c5688f531d6e033464f80b515460d3417085e51cfa285c7168b3f0e1a2c1415c8e591c8a36840c140cd95fa2c0457f87d70199060e38984ed1aea360c57f862b1b323bd45848f0516163a4c6b489831b5e29e439e8e511cce2cf47458e9d0e4a0b9c5db8da91e2e3c641e089c7084238dc4a88e4d1d5e398c4ed8304819f111c257836d04060b7201cc3971362214401c40c3961204140838be908a9027e2688b09016a026c5228961013e0b142788105020e) (q (ReplayFast.packedGroup 6 0x247c2dc895b0d02156443d84590d7e234c2598a851646191429183950d0613c4161834c876f2bfc2e584e283f3170c4b0411996021eec57e411788e60034580802908a62b444238acf1596045c08c8afc83af2c2c34a8a7303ae08820cec5350552135a08cc85510a60a441518ad1161a211c5678acb16161eec2dc86630cd6124425d811916460e541db411990aa214c14882a3051e2b44586884715fe067412f81f8822f2c1422d8471166a2c2c14f8b7714520dd457f809d041a03dc57e8b0d123e1eec3408663064a045c08c8b2d1645114e42b8ad1108e2b3c5658b0508a62bf229bc5350a36141e2da8ae68923247c30e88670ab22d6a133c26713f5114e42a8853161a247c58587bb0b72256c340866310ce156422985590b721eec586891f053e1fcc2e3809d064a302c591445385220a8c33584590d7e12cc5918395076f1a0c3014325872a0e5c4d8868300b203d4187c2150255092e12586ba8343396472d80e5076e3c7a014caf900522c0c5858953161a25d45808b0509f627d413d81a1161600a45808b0515f22c0c4a08b09089209ec2168afd12aa255c1228af50b721eec4fa83a3001a11cc559898b166e2bcc142880308a61d9c09541a195fe2c0c4a98b0d15fa25045848449085a25544ab824515ea16e43dd83a303420a141ab8b2306d6302a142c24502820c3a014c0291602300a0ddc2850375053e0a78afc85ab074c0ea8280840b17243fc41a196062c242248af50f7616e414f81bb13620d5c2a58b2306d612ec59d8b1a833b2c2c559819c832f05a40b38276809324b42ed4029960600a4582804184f62b5a014c02916062c14172827b09f60d32014c1a108e62c040cb8a0b00920c9459f8c8b07d62f9c4ba800d15a22b2c56784fb1ea62bf47228b03160a18cc7178d13126202dc37f8b411ade1c0c6b586050e161c34389844b113e39f42768ef516122be413d8041166a3c1430b8f2715ea0b542258b03160a09ec57a87bb0b72227c73e8ef516122be40208f051616185c793862b040a2cdc6af87830bba36542e885a50ca600a216acaff1aee2ac42e9820d0ba2023c32041a19606068417284fb0bc906860d08afc837705a435741a188e62c040cb8a0b1432284c585800d0a62112c5818b0504f639143198e2f1a2624c405b86ff168201241928b3f1ade1c0c64583eb17ce35ac302870b0e1a1c4c4ba8b351e0a185c57c8f2715a216e43dd8af51ea606ec0068b0116162b447a98a8d08e6065c505844b16062c1413d8af50f7616e450c8a130a6239143198e2f1a2624c405b86ff168201241928b3f1ade1c0c64583eb17ce35ac302870b0e1a1c4c6938af912ea21d478286171e4e18ac27d8acf113e14d473e83c114e613b434d81a10b56327c2ec8d950ba23bcc4bb880710021d920ddcaff1aee2ac46d78a790e7a39447338b3d0e2a2a0456784fb0a6a227c5398e7d0782124429a8a8d034219140dd88f505a9124610685d1011e3bcc21f8807054e23dc2f1865105290b5654f82d4832f065c57e420584f6081220dc41b08320a4a102c397072a1a0c1a64197832e2c14581827b05ca13ec1a64197960a00345808ad11ea62c0c13d8e450c6638bc6898931016e1bfc5a08049064a2cfc6b7870319160fac5f38d6b0c0a1c2c386871312ea2cd4782861715f23c9c0cb8b091dea112457a80410c862be45828b0304f6065c584844900822c0457a8ef5001a2c2c5688f531c8a18cc7178d13126202dc37f8b4100920c9459f8d6f0e06322c1f58be71ad61814385870d0e263c1430b84731e4e2acc4c584fb113e39f42768acb159e081458284fb160609ec097895b06d60d5a102c53702360814248850713061dc460345078a0e1742321caff1aee2ac46d78a790e7a39447338b3d0e2a174c106808f0c8213ec44f8e7d0ba119065cf8f168ba72c0c5828af904f62c2422480411dea3c1458586430b4a13ec44f8e7d0ba33adc5818b050c6639147178daf14f21cf47288e67167a3a2c38f82e70eb21c9c78f8f0f12ca276c757832f168604b4440456d937e3c6229bcb0b15662cbc148825f054607e2283cf170b4a28fc4e189bf0a6d07e65ef83950d75065e582800d160216e4581827b00922be42398a8d0a0e065c5658acf09f6277c32081f9160609ec097895b06d60d5a0fcc1f903fe227c29e836b06ad07e65828b0304f6216442e85d10ba62a343dd85b916062c2c29a8a730ada16344c48765089220740dd818103f20a543718b3b111e28da320cb030d020dac1ab456d832a19e4355419795f22c14585800d16022c0c13d847315962b3c27d89df032e2c0c13d812f12b60dac1ab41978ada07fc3208a8d16062c2c29a8a730cbe2624224819703411906340836b06ad15b62e38b03160a09ec57c82910ce619ac3208b030a6a15b40d046418d020dac1ab456d88921632283cb05001a2c0458587bb160609ec23989c909f62b2c5678507160a13ec13d812f12b60dac1ab4507892214d4340891916ea135c3e7888e89232c2c559898b0a0e1b1a047c10f011d0686581827b161e190c32083c104a60d8416d82b0833f3a7c7448b8717dd06765bb8b2e80932c0c582804904f613ec2f8404989f62c0c582819f15fa2c040248b0916062c1413d84fb15a22be40ce89b306d60d5a0cfc27b05ca0d320cecaff0faa) (ReplayFast.packedGroup 6 0x215e48f855312b517be2db85c30bdd113642a885313a61132414cb7d0785203613d835887830f0427d8b03160a09ec2f8480795fa1eec5c1480185c2327c3f9c7bb0c691f1e17083f48f6f399c32143c18f8e1edc57f8afd0b722a3458087bb093e1b5c0a78b0305aa074c014800d09f62c141e0839f15dd0f062dc8a8d0fe6226c1e0868316ea2dfc2ed47b780521edc2368b048f6f2c0427d8afb0faa2c0c582827b0fe62bf43dd888f16ea1eda3fcc36106ad1f1e3e38b048fe71f0c58147c780522c0c27d8b010f8e0e7c1d08bc88f8f2b443e3846d15f61f543f982e50aee2bf23f9cb0304f60d323e3c46115fd1ede3ea8a8d0b722de45bf85768d272fac78f466d929a19b434982208f27133424e471595fa357c3158bc28e1b38b4369470b812e03f2061c0c316111bfe74f8eae807b00f403a46eb919e2f520e6cd39039a34ea369c5df07b210be72286f0820b3c3c74f8a20820704040828103085d1b365c986be858b35dc57f8bed058a296a361c123023a2572357c5f716ed1aae5eb8d388d2b2c1c3a68b148d1b004c007894e8cd7255c335440f8e16103a331ca77081d1986385870c893729dc38643e389360f8a328cb3d0e29191659e8e8c8c872cf474543bb87762d0205bc0b7168118666d78a7889bf351459f44db89b62c2c55a84df15fd00960128b028bb71d3457045d397e62c32299c5331e2d1746172834c8aef301c5804571957a2bfa251c4a31619153e0938a4e81a7034c4c3454b80222742296c28f10b10dde1cb8376819f13bc06744f1928e2722271c7c7160d0eb65398b0a82bb05540ae438b871622a21d5c13507590e7602f839c871b017c1c6435180be2bdc2bb433d826a0eaa060c66111fd01e60328078804f259475580268053030458085f90051075e38f82e706a1021e19e85da8053138c2398b010052021c5688847160a075c0fcc5f1051a07e2271cafd15fe00345858b01005203040438ab308e60b9442387a3034e17dc28c847502361a845248b2f0be61b6c3aa88d90ea6244223ac5190dd50dd63ea8820815b02ac056810686a33a1c74f8eaf0ec611d2084c9b11409041e5ec8b0881832bf45808029161604244a98941010e211c4fa8acf15962c141a88b3507460034083851905320dd457c845b08e22cd41d180c115fe2acc2b785cb0fae0edc26986d3180226344cd84590831030605a8b0d1612033c1a9835f092212ac06680c1094d12464998b8f162d106640c86c3022f224c4488838820f02d408b40c3820a041c49980c3165a1064066411781a6045a1a8c35115f911fe001864088a72bfc2e487d506110d465808afb161604244a983a3160a00a4043800d08e6211c4ee89f506a22c2c0848953161a25045848087108e2c14006829f01a6261c2e48aff1552074c0c143518a320a641a8837515f62c2c57f809f15661f5435183bf0b86217c094804113760a543fd82290d910dd62f882870f210dbe35083b686a315c42a7430f857217c217fc66715350a1615c8e5884cf2f2c4e48a9a83af2c2c584818f1795045e4c385c7013a17245fd8afe821311cc0068b010052021c582810916162b445658acf108e045c17f81d704ce2c043dd8afc84cf099c15180b90305099e0d38603141628541338afd123e293c1b786270ab20a1217fca9b0dd62f2c584829903f217c2142c87b0f69099e2dc8afc83f30a1c0a64117908e2c145148375013a02d408b87bb15f9045e08b80d906a20c3c4064117861e03ea084cb0b15fe2ddc5688847159e2b2c559810901ae046c52486a103ae2cbc539821d016a069c08b813515fe2acc3dd87b70c321e6443285f30756236417f4117822e02d430141179796282c50a81170b722bf208bc91f022e04d448f836f07561a3454c82671222114c4ae411788fe189a084cb0b15fe2ddc423891f15361bac51985530f52017c08b80b5034e04242dc8afc82132bfc05a8a9b16162acc313828503f2270434d85cb14e604243f441f9949e1f4c58f864f02da06040fc86d288ff156443d852c88a719442f1436f86de194c3288b190bc62a1448842ff8d1a244454c8266821304240fcc21501f1069e1b28352822f1eec57e408780522c04006811708e62c2c2fb85f90a321bac0eb8ad1161a1e8c42382a3023617d45cc82e5123e2c1457e85b9010e114c27882ff149e069c2ac81f8810f16e423981d7123e2c2c57f885715661a8459a85f30fee027459c8325010d07e60fc87b485ff28340ea8a0d06a6025417f86b088a711cc02f8b3508fd0dbe2dc891f0fa61174325864d06dd0c9658880fc83f321ec4348a0a834f186c52781a6822f2c2c08b894116120e8c5808ad1161a00a4423891f03f20c9457f8afd0b72256c340855918162c8a192cb0b022e2c04014891f001a2ddc28c855312b62bf20fccb010f762bf208ccb491e31045e01484731602045c5058a1516162f2c5848ad1108e2b3c5658b05001a046419282a303ae07e42298afc83f3075c50a8b0b15fe2acc350821d15fa2c2c57f86a1156603745678acb123e16e44ad891d03f22ce2192c119005211cc580811716162f2c0068a3315a2211c582849115fa2c24586891f0b72256c34085590aa60a4414f8a2906ea02741928c0b164512465808117161600a40068a33123e2bfc5bb82910aa6256c57e4453961a))) (q (q (ReplayFast.packedGroup 6 0x2bec056802716162bfc58087d5083e290c0b18ef51612108c79382c3161a3d4c6928b0504ce084428c83bf115e22d42dd8aff0faa2c2c3518afd04c217142f987870b9d0c161828afc84cf2bec5858aff14863c9c3ea82c31ea62c34692846f04c32bfc5858da1156638b475b8d13126234bc6ba80b700162be457e8d5f0c5620046b6870707ea360c24d84df10c635a45ee89830e7a2ec471b8a671ca61c3c328826082c702b40138b0108462bec5858a4315fe1f540b18b0115f62bfc3ea84770bc9058e13381630aee2bf2133cb0b15fe2504581826715f911de172857715f90b0e5858953058511be57d8aff16161a8c42182b58be60ad436d441f91d20c221e5c287166109867168e371d262bfc57e862b1abe2c0c7828b0b1aea391472682611e2e3c644e389c50842107c4a8873b0e36144417382030de221843228e9d0ee6276c28f84eb08ee0302161caff16162aac57d86a30932240c42182b582ee0b0a013c3cb09f62c0401382b515f9117e13d830f06d20ac215acafb15fe1f5422b404384f6010c18782b488af115c2f243d786d20d5a182c4f70bc90bce54d860305461a0a013cafd004e2bec57f8b010faa02b447488e70be602b457d8aff0d3a228458087d503b709142bb4027960a2da41e584cd179a009c1d0839f0a9d009e75b846f15f62bfc58087d5160a117c1e58b69099a0c6404e81db009e258c7498e451c5a35d46898931016e002c57e862b0e0e357c6b68d831b32198479383d71ea634946978af9094e0bcc73e8027099a129c57f8afd0faa2c0c40f82f3097615dc48f8aad15c6235449b402796123bd425b84af060a36844008bdb17ba0fd46b4873d0a22260c728820317621c3c4308e390bbe23bc27686451d0e098474e8e991e0e1c943b9882305ce276c29780268a9f21445ef44f785ca15da22bc7bb111d0f6e1af835287af02b453183cb961a291a107c6cf054a29320bfc36913f9040e4878adc81cb2ec4066cd69130502b61eb8afb15fe2c043ea820f08de298457e8b0115fe083c3578af9015a0f2c586817f16121124581891f15f61f5427d80cd08de1eec07285b90aee153c1ed85f9168a1ed43e9881302050f5e211802887972c0456840ad815a0f5c1e58b0c87af05fc27b43cb95a22c02056caff15f60f5c58684fb15fa15ec1eb8b0d15fe13ec0bf83cb015a11bc1078457160115ee5818b010faa2fe42bb4457923e2bf42dc8afb0faa1eec59b8b4507b7156441743d796022b421e7ca9b0b2503365848389096614241eb80cc87972c241c48b2887670a1c44d42c38a1e08743f48294841f108c00642039aea1c5457f40e595a205fc5848423001a00a457c80ad08922c0c5828e7d1d6e38b422380ab0c2e3c9c27d8e45161211cc1c48afb15fe1f5422680e508d6349477a8d1315f2080c10780b50765039657f8e5b01ca1dbc526858f10060a942e182c287672bec57f87d516120e241ed809f1042033404e805f09562522101cd2515f62bfc10185cb041e396c072876f149a163c40182a505871fdc27384051349083e6ba8931016e002c57f862b0e0e3d4c6978da11002126c1fa871309be13b46b78d831b322f7439e8e511cce190c38f82e7109225944ed8eaf1d3e3a1c5ea8d5f1c9a35a442e41038b86297a056cb01020613ec056828f0be1040e57c842d160609ec58240ad89f617c458280ad10a202e414f827b0586108c014845708d62bec0068af902fe2c241c48afd089a2bfc067847309f6236c0d389210206083c06180b0841f2bec3ea858f0ae615ec36e81570d6a204c2fe87ac82072bf445384fc815b108c0068af902fe2c24014847309f604c40568b0508d60b0c584838915f204c41e584b315f62bf42268ac50206083c54e410389fa2c241c48af902620f3c00184050796040c1c48985076601ac3c98ad08207040c05a88cf812203f2400c801160115d62ba8afc916716e43dd8b36915312ec53e8b22889b2bfc3ea844c914f12ec53e8b24913f219428d4599852219cc2cc4897975632d2441ca011ca11a5e5b88a4c8aeb16e43dd88a6889b2bfc34b878508990efe57d87d50aea0efa440cb9509cd0d66341835882f7064c0bd84e690d332d42918cb290cb16d447b88d28fd72bfc26d87eb140d21867228b051c721b4c7268e2d0c662f52404c64310111fae12f85f3013a0c7a046c4d1011914ee148879f0ce614ea0bfc42302fd1ce632280c11759197657f84d103a61972385c8030dbd17762ee83de88d3074c23440b181621c2a2c8c817127d15f6401876487c70bc418e43d18d4608721e0c3e307a10bf658087d502550266268809882ff2c1427d802907822c04568817f0afa11cc50d8a0b07462bfc2c882fd06a6118402381d310a20d5a2c8c4e315f90b161628b628afb00a40bf8aff099e0f045808ad109f60a3c4fa8b0516d211b457d8afd0afa2a345ff867314ca199c50b814b0b2115f654d829f09c60d341ab80bf0ef20bf20bfc17f160911362738b950fd505fe27d800d00520f0450d8b01089a11cc505894b129a1ce457e846d15f61f544a6894b103e286c2398041154615f45518a8d0f3a22cc0bf8a9c8afb08141488a9d041e15f242ece3710b3260c5d8457d82fe15f42d347398d5e0914148885715f9113658083c10052003457e86af08991cde39b87391631) (ReplayFast.packedGroup 6 0xa612f80278d8e2e94262400d88e62c0457c802715fe0de424c803d001a00a414780ab11422294582846d166a2c2c559819915fe2c2c55988a511420a3c239885515360bcc59786a1002a004447182590be626c43d18b090be206120cccb0308be06641ab837305360b3412f8b2f025e256c57e419d95fe2acc1b740ab82c211b45824029801a126401e844b08e62c040138af914162c142368b0b005225044ab8b09089e1124581819d15f200f4239849908962c045058027160a11b4585894116121124581800d005225545658acf12ae113c2238bbb12a611c459a80ab07462bf40d08aff15661f5c2e585c10bfa0edc2b785bb0f560a544c6899b0831068605a83db166612420cec0c515f9058e4ac83a8801b126401e80ab06f22c0457c802710ea3a4c0068b0508da11c40b1828f1616112c6ba8aff15fa357c0ce862b1a2624c405b8d6d1b06366400587071e4e2be42248447160638b45318be317fa19847a98c8b1c8a0b9475b891f07d602f405f8da10aee256c21389b117ba1f543eb899717b62ccc39e8d2717ce327c38888971ca21b9c5588e670dd2194443f81a0833b2c244a08a8d02e22b8c2f8835706e61eec2dc841e82c7009c582846d16160de424c800d007a112c0558f2708e62c0457c8a63141625045848449088e3adc7168b03074611b4585894116122ccc77a895704223d4c2388b351d262be443a8d7515fe344c57e8d5f0c56225c0b18aff153a02d4499835f09221c5458b8a2d0fae02740798201033a001a0b1cc8b07d6109c5ed8d691306076c49880b71ada360c6cc86190e7a002c38386611c8a394438787d50fae349c64f83110dca23bc71b865102c506763c585ba830b2bfc5858ab3128222844528bbb123e0f3c42a8acf159615ec3508b2f11c6237c2f987cf0f3206743d9853681a3047c33c857c807b11cc5808aff15fa00f43dd85b901a22a3436b849f0b2612640138b0508da2c2c4a081851616250457e85b90f762a3436b8807123e2f2c1478139164215646048576830b2c0c13d8bf90bca06140908c0908ed06162ed80d586e60d5a068c59301aa0824147803d08e62c040138af915fa1eec2dc8b0508da1744068828515fe2c2c55988a5041221540c28a9b165e238c4b0428596060d5c540836b053a256c59d812f0509034606a828f15fa2c043dd8379160a17440138b3515fe2c240688397072a080c09540d1893203547228b0106f2164c5318f53007a2bf43dd828f160a17442dc8af9004e21d46898c8b07d6109c5ed8aff1aea24c405b8d6f1b06218c6af8d69130618641ab837312b621bc5a78155132e11b4585800b0e06103c068862b1d6e3bd479384f70f0e14042c742858a5a0e1c1e3885a83332bfc5858ab30bf209143d18b2f0d42238c2f940d5807a0354581891f004e2c142368b0b0b2612642398b0115fe2bf43dd85b9018a066445088a51566113c59785191062238c5058acf1596258450a891c83332c0424c8593007a009c582846d01aa2c0c57e8eb715f221d46898c8b07d6109c5ed8e2d166a0de45318f5316122bfc1878397072a0cd42e8828503310cd61018576861f2c0424c8593007a009c582846d01aa2c0c57e8eb71c5a2be443a8d1319160fac2138bdb15fe35d449880b71ade360c4318d5f1ad218ac00587030cc2247c782837914c63d4c77a8b091e4e13dc3c28787149a0664340895b02aa269c6d08e45176d080e10a87d71752153a0cccaff1aea344c49880b71ade360c4318afd1abe35a44c186190e7a3bd45848f270bea327c7228e511cce368410140d5960a2c041bc8593007a009c23880d515f906163c3878516162acc452891f10ae256c5a3844e81ab09ec2e88a6316120d5c1b5895b0abe03541cb83951791035613d835706ce0d745848af914e20f2c51680d5030e04c45e440d582ce2f22068cb091e0a29541c48af2818b17e442b4043822a0a4a01ec49908e6009c57c803d160a11b458580431606063c5e540c38bea15da01ec027007a11b4582403d96160de42c980b507b62c2457c80cf1602298c57f802715fa0d3406887d7160a2cd422d8471061e0a3415f80c316f626c404b8715097e0c8c19c8335018a1ddc1e481330526115401e40c395fe29c40618b17145a080410580070c8203fa068c3790b262a7405a834d07b62c2457c80cf14c6009c5828b3508b611c41468491166626c40588ba901aa03440cc81848e2b24cc58b820b01fd19063c5809d0b771e5c57f4593804e05842368b048b1f36845db457b9616251c350850e89ef22cc57e4499804e119c582441f8dae176c24f43bf8ab2187a1bccb0115d10c164ed86171d5d080e57e8d5f1ad2260c5d88e3715fe35d46898931016e35bc6c1886317ba28040058703081e394438786511d2618ac7828af902c6080c1ee8cb5196626a408a864f0c821a5c5db42c397762ab2133ce670ca10986566862b15f9058e7828163161506861de837907b21ce20b1c6d30de2191474e87250ee60b9c4ed851f12ca13ac78780c10ebe1d240d0872682c3108c01440ad95fa1b9c3158acc804f2bec0138b0b14862bfc58087d505862c3427d81631dea2c2405680271602108c57d8b0b15fe1f54351826702c217cc1828b0b15fe2bec5218f270faa0b0c5868f531a4a0984582426796022bec57f87d5060a)) (q (ReplayFast.packedGroup 6 0x8c412642ad8a2a1894156478f97962c0a1a0cd3b1a72362c6c683410f1e1842485c93b16110f461e88b0a82f306940bc83448ae32bfc0a1857083df04f40f7490395f61dec0d5447b88f60c8a47cc9b104ee23d611a8b3089d3133427441778db605dc2f945918f7e1f242dc8b970b2117be40184590bde0a5201ac035160921964aa886483572bec0d58b35035923c643c8b5f0395009e0138b0a819b2bf46af80cc8e5b2bfc34e87d510062182352caf90e5a1a92471c5b90dad213e4b3884e8c5b113c31646b597661ad2470c2e50699236657e85b31225234e145834c919f2bfc3508a490eaa1b6a042c08504ed22d6582825d14951e5e014829d15f11c9e7438e9f0e4a0b9c3ac87970e4d22ce27588a7865a3aaa414cb0d1052159244ec25d0645226e0a581490be5226651f8118912f136454b488d80522be2442c5ad15cd22062d682908a2f2c0c28b86b68c4b1894573855f8abe2c0a19ac4bf06691d5e1f5875690df23c41ee8af88557284412082aa8e8f15743e0862687770eec69c80b71262344c6888b591a751a5657d8af903721d1a1c3cb030abe0e1a206c7550d29042e0858b0280871924021417582ea2c1a1efc40d07bd177608f85dc88d311a457c41db83b62c02068c12701a11ce61c783a30712242c569439387262bea0f2c9450e7106f60de81e488ab11b422a44c5898a2c123f9c7f316010a7613e829c815711040554205914a08123c9c79316191b0e09286c290cb22845194863932a2bfa116c2790459218657f88810db5170610a85c090570a3441543b3873e0eca357c8a50d5d171e45285c68a8b2c0c1b0854490b713e414187f8857f007400c81ca803f008c00f81ca83532bec16082bf049e1ddc0d4437b88f62b1a016c08b005a0dea2cfc4db0b3d07b603781ec8eaf2dac3ab42cf960a0b3459a82ce88ef287423b4857871e1f2a1c8c3910f95070657c8a230aba0702337caf9144619ba3a2c7450a8d21561b1835b145918e631c8afc90732c1414588389093015423c484395f21f2447042e9854e0ba241cc467145d19be33788f8905f1f7c14a45179716145a0e1c1b303860c6a31cc5b30c71071e0da81c68f5321543d442198432089435b410b852a15045ce40c381862c02003c20b0216001a3f7c4190fd32d5c0d247d182521fea3e6c7bb0c3e18842ac85b30a35164e582846d00ba164c525422d84ae08b23d6c11516011e9e57f88390b751e5e78f8f0f12ca276c1968eae8ebf134418c47579a4a2bec57c8d110cca2f4239cc815127d0946585825105250f7e1ef8bb08e6b097c3be45eb8bd62a0221ecb09087a1c563e68b0882030404467407780c201da388c7d10fba178a385c4d112691c16582847306860b1c2c9cb6d059108ce11987048433086411486c48693164c4488348822f2bf436b811714111c1613f8b308097018c025831c8dd335a44928d8510c51b9e00f8019012211ec18e46e58e6a06fc57d46cd851e0d32353c2e506991a364908a0e809f097402745d9977a2c221efc3eb0d5a34bc5ed8d6b0bb20f7c57e46778de6111a320c55d14561c1231ec91f10c9186619b89268bd3025c37e45dd8242156458f40499aee012208cc1191e2d173604a8bfa8313062457c44478df6137408a83c0839734e469d81cb15f2199457d8885088d170604e863d01e916d63dd8afc830f28b40c3433f867e06a20e3c1c70a8d0e4e0da805507250446202840300a2082c08880f8886f0a2c572416f82de110421b43e187c22c222c9c83911260d22128c40504a20ff22c8c91f0aba186a1bcc89906f1163e2ae85468b1b0dcc1ab42e985d2223223ac44f08e9106610a84188afb016c13b457b86d202ec4fe456d812203da262c2d30989142e5848a1d1282142a2aac4ed0e3514ee10980088a5b094416982d083cb079444087e88a172c2433b89b90b19131612782ce88d31fbc581436f8aaa1fea150c4cb00110a6e396872a82e725142c8402980522b44586402995a2017414581150542119c44a834d06ae0b9405e80bf0f82150c1e5846902e61e444ff8acb13ee27b4567843715fe131458583730a160dbc14d802905a11316584843b0989142e581891f135e2c0a27bc25f145d11a608a828b069a02f417282a107662bbc0b98469028a2bfc2f4857715f9131658187bf15f90f8654683e0898319d438544998b72173223bcb090a361a9c0b884c087c32c2451583e088bf017404d820d0d0603fa021c08f0085115626c825d14d50a861508ad11619111e0df8292885f1a0c1aa42a185160a8220fc293087e015416842a195fa13e42f8834d05ca1efc58182a101060e9c5e4441b8d7e1d5c285417589fa1164366417382ea05ca20cc14b0e2e0d121fdc83517b50f1e58584cd14d90ede02e820d04850de644e8b1886df1e9c29a85b513550a8602e846706ae0a8414b834d05a210dc05f80bd010205ca1b5c9ad1e2d0ce62178748866b132458b431189920022187ca8d0a750b7e6b4898117610a7622083d4850b2c2c266868c84b32c2c09f840707f508462b68f1684130174268838501361d2c341417382e609da0d0cb030aba288c54d85a68333357c6b485dd15f9045627d8ad116190036006811509f506164d88b08822b2c04574403d996a32cc08a803c8157112c22482df141500f64d4841b112d) (ReplayFast.packedGroup 6 0x104e78b8f19139a104c69c8d3b057e23c420a8af90e8221d457d47fd96062a6c3fe486b92f62c2a31ec44f0c791bf6048804b0df90f661ec8e450de111ae2358008891f2bec02e846d091d0556340895b04461eec0aa8ade904325042ca480994f620a23abcef31df2045421c464780ba12e2311c6470c451c3e752890d1d4d165e57e87c90b2d19f645183c288f71fa41a2424f9c8a2c140668713156e1cf200ec01d049e11ea154c92f05510e061c08b048ccb27bc581461195f6349433289748a271ba45ee45119436205428941e590a60792240c37306a511860b5895e87eb1dfc23041dd958619f400181dc87bb12ec53d83c286231d5c30441999cfe391450080cd1ca213b44778ef3033109ae6af85e083bb134403941d988e20c420cccb071cfe0cb440441018ebe1dfa066c70f1c8a3942059cd5f0dd1015e0ec8c9f05c212040cc8be70166015c6898af90202033458241019a4a24e41fa851114de34e469d886b15fa2c043ea8b0b1042017c27d80b5020207744bb41018faa2c2c410805f147613ec3dd810112aa255c0ed4101816a2c2c35182b50202167c31c861083c71abc23a40cd95fa076464f82e109022c040cc8be700ba344c57c87bb019a02d4415812d050e0d3427d40cd99160f7465a8cb31352098c32a826b0faa223c0f180cc900302d438b40cd9b4203345d841e383ba078c07a426b95fe21e413541d983b22c043eb85f515fa1eec09541d995fa20040ec8b010bea2bf43dd87db0255076657f848717ce2c1457d83eb191636845d88d5f1ad20764106898100ba02d45e98abe90030664240848710011d7e04d82550ebd24e657e8d1315f212041fa826b06821442059c0b3160917ee1f583f481f724e435f40b395fa02cc2408487100102ce0598da1176203340ea80fb00d6214427d85f081f7357c57e8da117622c046898af919161eec1f58481033203346b48be703b21fcc64f83dd14de32d465989a904c60fd432a88791a4a09ac02e820d0faa17ec07a40b395fa02cc1708c9f01f62bfc58085f50f762c1409582150fb62bec02e8149124126060e981d510a103ee05982e1193e03ec58085f512c125ae1a482ea81f71eec58040d18f7616e454680d08167344c240819917ce03ec69283f512d6327c537898101660a3458240b389f602cc1a6498189022c040cc8be71a2603ec69283f50a222bf457c834104d604b4582828709f61f542e8857692ef2a744b9c0d901f1242650487c512122b724b5c48103322f9c3f98afc9273090456247f9801e005c09640fb890203ec6d080cd17611f362cf86388e2f21441a640fb890206645f38b011a262bf46af8da11ad22ec40ec87bb0fe6327c38b848103322f9c6d08bb11abe35a40ec820d016a2bf43f980fb01b213ec1a94717991621bc65a8cb31352098c32a887904d61f54447820d01ea017458245238faa2de40ed448f95f6052449c442d8e7a1c4c72884ed12d5015e02b8011092a01bc2168683069910b602b82df851a2c12162cb09103626dc32f426b9aee357c6d082de81170b145d84083902a197a02bc057092a344c57c848f15fa09ac24a808301161c5a135c481033204b45808be700020e94045839f072a2c2c5848667151e15fc5658acf0896284c581842d19161eec3f9824506ae1fe464f8373160e0f7454686810b7232cc36b849f0a4625cc135858a8e2f0fac2f88c8a891f1f3464583eb090206640968be7000202241cf83951612123c64f8afd0fe5123e64583eb090206645f38b0b1602123c1d18d1315f229bc1ee83f5196a32cc69286550c9e146c57e8667048a1eec5858a3b05fa04ac57f8717075a29124a1c28f0be11f3624a8be281ff14d43e64083825a2bf42408801090d015e0418977090e04b457e8977090e06645f383eb19162bec02b808300de250c24a8b0105c2327c6d08bb1130a08346af8d6903b203fc06c8352825b260409649858bea2bfc3eb857692ef25dc041849500de36845d889810d060d341468b04930726a41318be10b5526063bf80cc92ef12044008afc92eb34bc5ed49459b422f720ecc1e303b235dc6c589808cbf197c5844199833236845d846c9849e2c12212cb09128a1092228c77f08a11b1658586c5178a1b224b3cb030aba27ca4b0cb010fae04aa142cb0b08da0a122c7cd831b310196511858e809b0134032831c92bb2c2c4a78aff093a1a8c26d8b0b128228ec287415f82be1caa3c7c28b0f1d23c652e88f0826f04dc0d646278b72189a4acc0a510ed0f961d1814b07ca1b12274c4e91619254e58684cd0939253e2288b0c90ef1eec43b42298452145a4a4cb0504ae292a490c92115f5251e40d851691b32b4458646158f762362309c2951006170c3c0453f8c2a184c29f493b961626e44a086c492672bec02e892d95f60514490c46d0689092e58684cf093908be117824a921f243c585474383721d0c57c491d8d5e2cba3c7c28f04f61e3a0e4c4710011070e0e18a2d162e072418d491380be11cc39083448cbf197c5d086a8807f11cc5014025960e2c0c11f8b7b004a00fc181490f94762c4a43ccac30c1619f2242c91f090921de2d98ae680a3014456c484990ee2c32312c9a910f22ed40e5403b8c4a00ea292cafb036a212211bc23707950ed65858795076a149223ec95708f909364f18afc8463))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec0b140c9819225ca1dfc141077d0e161cb8714836f14d432f410d896206cc0db810d095a0cd42798384821b024408680f686172c1c11f84b30615058e0b183868b871f641a445b5960a09742c945a180ce09da25cc14115bd0fc60b584b886072c1c11f84b306050fa61f483f108f515ce7a98ad0830b2a340c288a88347035c06d81a28a57169430c4453947e269c3298118875f1edc4768642867b35fc4d743098c2e3a4c74c42dd9c5a177c36986430e4d0aa65e681bb0ef101d63dd888480ab06d402a807485370d6c1b18855162e116c23c42258b1e35843744035960a0a2c01a41f7961a1b642cf88e315f9077e57786830bd221420cdcad1161a133445f41919c6e25da0afc7bb0c4d056e4e6815b02bd06265858ab316060d2440188310d8a089428b416189662c8a0afc2dd16161f540af8957048a15dc57e415f961628ec35181df156608744018afc82b704545688acf160627340ef8b0b15661a8c51d87d5161a2b2c08f811d0242208c0af8161016a069c583815b0faa2c2c51d86a3139a04545688b0302c22c3405a81a7160e057c4118ab305ba15cc09d833d0d82097c41c89430311056e395829b03ee055c0ad873f0a562be419e850f04d22c642d082a9034e2c1c5858a3b1606168434585c310e2207c36088eb16120c241bb85cd0e2d062651d85290afe2b4c5058b0915f2112c1d7830908a6027441e80f5026a066c0c88188875f17341bb8800867b27d44ee87fa82c304542e48481139a172458185590faa2c2c51d86a302be077c16e85c302c2050419e85f70f3a20f430d875315f90cf658185590c462bf20b0c11516062c2c35187d514762acc0af85590b86143c0b0878f069905865848b0b0d4604740908a3b0faa0a6c57c872b02b604545688acf160627340ef81f70ab2057c3458241023e0b745868acb04d2058458383af09660d34366882d0c7622b434789dd0ec20a7c41e833d0b6a1d4c30d45c98faa0b942bb8afc8b8727d44ee863a82c31cfc58c815b0faa2c2c51d86a302be208c08f8ab305ba1abc4388b2f052224bc47588df05460c240b085cd10a213da0afc15302bd077e5858ab30d4628ec3ea85c50f02223404e85c90b86146429481df041a03d444787bb15f9062e0b3818a8a53017c29449cd81ae0b743ea82450aee2bf230ac61515f91436172850c92f30a4452448d389f2234a4b8c97112f21ada431c61b02da218a4e4c64f0b66186a03bcb0316122c1c259836100ed27061b983610a7921e671c85de826704cc43c46ab8c1207c44d486aa901312ec404452d88da017429649bf82ee173c2f9404f899a013a4ddca4d160618cc58246cf8d9e2c124dbcb05051622d24d9c5610ca118461f586111a25261e69289869293190c2b0ce451c990c1617383710f423a4c182896484772c0c169823b055d075e5528e2d12ee1edc36981d68abf2c1400b801510a2252226fc5610abd0fae1f58bdb09be28f42fd434b86960fd223dc47b15f526be6af8afd150e257c3158d7703e11656549849d16120e8c2ca4745897629ec2b244cf89b6133c363442b852a146c215455b8ab61d12262c4c514621ada4d6cbdb106a0b821e6c27b079926ae0f888350c1119fe106867e898b2c1413d84c480e706d40d880728a530174294499b899a09745e64917899a245a4cbc37308b9068e12287c1034526565ee824e931b23e4492498b80ba03d2248c35f0921014e183823d00a60a4a4c4ce9306e10b861708bdb09be28f43e34987921a34bc26f86111a261f1a161cb07103e2a3416184e2930b2434380c749193d144e38085128cc721bc47c87030b1e198a4c0c86f11f21c0c492866282f305e457d490b92162c0a4aec79312b9190e73486428c8b39a432246519cd21942066ca01019925ee5008e528e7b1cf406649778e7a394a4afcd9717610eee1dd8d6c92730eec6b7400b8776002a05bc0b71ad923e605b8d6e90df02dc005460990de1822213c86f1ad50fae1f584268d5b0fac35642e185c2109a0efc1df161510363a9840c87032d4c5828381028a2142378c0150de10fd61fa8b0c8467005411945238a462c0213fc27f11f1126624c8afc91eb134457441a594760692453c8a7160d158e2b18b0a88c3118457d46478c8e2bea242c485160500fe51d803e84f309e447a45118a222c0a432c85310c906f60de8afe82e722840b945138e06144a331cbdd0cc5144e2898662921b0b84356458f95fe35d4315858e911b172c5598a528f2b2c043a4c7d7018504fe09f841e8de31de43ca45e18e9202b437840498bc201223a0caf916061d040e0896705291a463488af88fdf04ec5a541a5868611cc57d81a516ae00fa130cafb042a052c3f742218f96223203bcb0916062c1c11f80768393084c0e44179826a29241108aff029608340bc404984c201222e6c05d0b9923c651c83488d171a2c58148ef8f9e1e9a004c213099213d400447e989de0d8c1a9460b9352098c30585aa8ec32c24146885113621c52232c37306a50e16232800882671d8c3b0410786ca2a7200ec023003901e602e838480db2c2400d8133020e01e4036448f95f611b40a4848f041a01743f448a7951a2e42451ce9311fd10965848a8d0849158e266856290f339fc5838763114d0576581855902ba186a3a0c55d02f910561ae855d1605) (q (ReplayFast.packedGroup 6 0x1a3a0c2c5ab015906061ab834d10aa06b40a580670d821cd4341405390aa014a0a4c137072e2c1c23981a50b7a11e40338149060d057e1ca8236829312a442a40c79752189c2af819681232c143958b0a81032bfc32e8683108901ce0028b070f862c12028c005160e2c0c3e18b04800b1eec2dc8149000a2e6c31787d715fe01440af8ae7025202040c087bb0b722a3424f813505d6201c47a881f123e1d1c57c815f09be2b9c2ee807317c62a342ba85b90f760bac48f8a63012227940c9893680e701cc0fc8b0480e727e40c9863d114e0d9458281a700e6236c063818a83032c34568408196122bfc56881f9160901463dd8005173618bc581805101021c7424c8181160618dc58241818dc204a41c385690b060e320b1c8510be102861d083f4812318dc582408181222c2400287d716062bfc3178b9b0b721eec040862106e62b4455482d506ad02465868ad081032c0c31b8b0480a304ec3708637160900160a4871d042a1eec02f8005123e1e8c30c818512822a3440f81630fb2032406283a90b0213840e28215036203443e786950b721eec5468ae901922b9c56884f10fb2250457c891f17520bac575876b0ece1da43b681e7159607bc32b87c500a202fc11c8c091362229c0d2808100ce2122040cc9f121a21bc57d8d271a5e26b447c8703160a01746598e451ea63adc0ef80150002157c14383cb0102060c122834d06ae0b3412080a1107228bc645888f1b420dcc14b8f2708e600cc10a8b031c5a03dc24d8091039615e43028bdd0e7a2abc0c0877d05ea0be458483c3094e250426d83010a1e066429a878d00ad06067168b03048a2c147a98b071cfa07dc27681eb191639145828d7515fe16bc3578ae714d23a4c0c08d130d2e02b41ef87b71c721b4c5528e9d1d0e1dcc0998725064107ae54d82910aa62a440be82e90a81071654a8acb0a6d0616121871d1a4e327c4868d2f135a24e402f8215000a1e8c0d88d130f8e2be443a85790c0a002c3818da117ba103c0a48b0902c62b4448f8619019203141d48581081613840e284bb02823c143ec85b90f762b9c5458a51150a3d4c3e7862b1dea2ea475b8d5f068e26bc0668269017e26c40c284a70b3e35d40f88acd1c7225ec4d981eb13ee14647938205160a3a4c0fd41eb9e0a1f642dc87bb15ce29445688f530f9e3bd4584821503622be45d48b051c8a1ca47268231018a16e43dd8ae71d260c0435780f708ea07ac749849308e907ae2e486570cd6091c0f5423186e208c47934269951616e43dd821501922b9c3ec81b101f221141a68bfd03de195c2cf8a15146a0e8c2188a0a84872b44586423185160e420fdc72906e2391472641ef8b721eec57387d90f9e085407c85c10b92195c075869503d70a540f3c89303d5071610a85b90f76032457387d90f9e2c240d88aeb093e1b5c2ba876d0d2a0eac565811703d6195c582805d15a22c3408a8aff01ae037415181df002a157c143818316160d3428c86a11492223c10a80f7072a09e404e8b03160a2b4408a8287157217442af805d15962b3c57f8279046e0f2c04082cd160e0904517847303ee079c3b581c5043a143c13483790d16156414a848d0a0d07ae50a8a35137a0aea0b1c05f042a00143d1891f0c3216e438e87bb15fe090c57380c503d60ea42c487ed0dc609b20a0c4cd0712129a028c5b911a22422002c71d00be08540a485b90f762c0c38b80c9000a014406881ef0282067c0b1895b06e60d5c13d8b0483df2c0c38b87bb0dc212640b14051800a2a340a4894100be0854581871715a22c340648ba90b721c743dd8aff0cba014433f828106ae0dcc30c862112b6193c23b8162833f2a344a0867b143a1d943c3842a800b1c74581871700be085406487271c5e1c74693800b193e243469789ad12721c0c58181490e2e2b445868da10936017c10a85931e0a03245848ef51752179405f89b10f7601443ec81ef1abe1ba45ee873d1ad2043c0a08f530b722b2c314852f000a22a454288590a6638dc4bd89b31c5e38dc5818eb7160a391415980290c663934322832f1e4e1c7c182400596061c5c717800b12721c0c6d0849b1abe1ba45ee873d0b721eec002876d0dad001624f800503f61f1c4ad86f51a2100166ba8b030e2e05043158da11e0a38bc2dc8eb70f76357c31484b90dae18e46b4852f000a10244dd8859039638dc0f8897b13662b342ef8bd50c8a1c7c0fd81a3046230244f68f27033e0c12393c16312b60dcc1ab827b160908c64fb85191e4e08144c441fb86e60d5c13d8b0483df2c0c38b868106e60d5c13d8b0480a32ea458685e5017e26c406485b915fe134404d867f155222a416a879106ae1b5c11883730c42014402181fb03dd164e2c98b02829316e438e821500be2c2c393891f0e7e2e6c31787d70e8e2bfc57c814908f611b4582473f9616085402f8ba915a22c34582872b916a0a14428410f8122043c07b41638252058a393cb0b0b262c0a38bc2e50bc90cc64bd894882bf247c0af41b18aba247c3df815f016a0cc2064c0c9153904de0d881368e2b1ddc2b6c0530ad91b6627c834c8d1f2f54321465385ca091423287088c872c1c73f872687f321641fc46418eea1dc452c4627960a0e044904619828204ec0af4593960a09742c945e98e522f022e4c64f10ed12c633d864082c7) (ReplayFast.packedGroup 6 0x2bfc16e85f70bf21464565891f0b723c1400287bb048a2a6c0f1881303421c5c0a9839d0b02102c57f862b193e24344378d750e0e344c17088f90b1e38b43308b051c8a3c9c75b85731abe35a417488030f0e1dbc28082fb14363bd46d08bb685f7282c47886b685d30bac1d586de85bb17dc2fc855d144626d44298bf909090b6615685f505ca017c13642cf8bea0b9413642ad800a1eec095428187260dea086c10d161a291a12ccf171e320964280417782ee0a52134c347135d09664e289c712b1091e12c8afe821b2c14086824705ca234a123c0050f7604aa0ebc2811766054a086c4fb000a1eec08685f7025505b63dd85f70255043658282511616001416782e50bea17e45688bf908ca2ff403c851915fe04340b68a1b17960ab4278828106a209142c2868711621e6c464899d133e175a0b6c00516160b3c2fa85f9160a0b9403c8b0708ca09445fe810d03422fe448281d710ea3a4c64f890d10de35d457f862b0e0e0d4c1ad8c8b1c5a14643f48eb715a215cc7938e45065a39fc3dd8b091dea368424d816d0e321c841238a230c062102123cacb1a260fac47c858f17ba093c55784ed0e360b9c0f28247023a05dc1ce8aa10b02140c1cd8638848f3c1458589bb081228920f2c6e706561faa0d0c11f04d2161c1ce416d993e24344378b0500f235d457f862b0e0e38b424d8c8b1e4e3914583832d1cfe3c145858d2706a234bc2c289ad0baa23e4134858f03422f7409285b30f0e093c55785ab0b7613b40198247013a05b442c89a31316186c1d78e3700f6084c2ae8e4d083a344c03b864283af2bfc3dd8af90382288c2ae89670502200c14a85bb0b6605b430d410d960a0b942fa807915fe2fe41288b0b000a0ac455987f7021a286c5e584f1050228e451a8245052a20540f2851711d2224456587a6821b09445828b0717f22c2c17285f500f22bfc0ad8d27000a2acc3fb82b1120a322c75b8c9f0ae639141968b091dea043443a8da1034339fc4dd890d10de35d457f862b0e0e38b424d871309da3c9c7828d2f17b623e42c78bdd155e1edc0d08121050216ac5118033048e344c42c80ad1c6e075a0d0c9bb1c5a3c9c4d382950c86259c5ea8d131c9a17ec0d042d59ad20fe2167c0050f7604aa15dc18b10a10ace1ec8e86812b025417d86b085632bfc55987aa8107250450d866b1372020c12242ad8e42199c1e7429b824a25620d0c57910b904361288b0b000a1eec57c866f0382288c0868ad103422c342598b23072a0e5c582829b051a08842fa812a85372b9409541a195fe2acc3fb8295160a1eec0ed812b101e0b942e8848104f606820a9c15313d10a060a98b9c84a309445868ad084a3094427d426d841a2112134c1230b9e134a12cc20d010101ce6bb807284a32c0c5fc80050f7604aa123c427106a15e211ecb0304f616944d38a5105b20ab211cc98d13022f7421641ef900607ba119c4db0e89005e00b8395046508c614584f910ad04f609e843e84431a0c2e68276840b201c2ba862c83f73c5c78c836b1396222a0fbc3ef07ce11ea0f5c851017a07aa0f7c59b052907ae02280f483cf2c2440f830e83970a2c11041c78176069a0c2c3e9149501de5828bd5177e1dbc0c2406d961a12cc334406184b2094201bc76705d500be581836116120c2c1818061047e112403b8545056200bc24a84891362028c01b806d052504ee1eb813a838b174409d41bf898e14ea0dbcb0b1566135c41986c703631b140a581a48317050c0d24061847e12cc03041818b4a249a0a8c883075d052671b83308277163430e41138af21894213410d82a204ec2a340738af20cf2028c355146e0da4340404394362c145e584730a4a01c414986c9098a0b22018c5c708e9007611e85bd00e215b41494005800a0452007c40502260442002c63f00be085438e8005160e01440c5819315a204345d48b0d012225045828a1b00e62a8c3dd8acf15961e8c0078167032e21440af8255039e0b1416383bf08e62f2c00e809b0cfe13442e488b90061007657f84f10361003e6d087a315962b3c02f82150e3a2c1c0c9810d1e4e2ea458680910a6225040638f051c8a2c147a98a1b1546322c64f8eb70f76007457f84f103021e8c4a08215161a07645838aa3175212cc0af8203001e05241cb85d30f1e2ccc02188be83033bcc0c08473179606c61e785ad00ea066643381b6830339fc7168d270016243469789ad12721c0c24d858f17ba1cf42768aaf1aea2bfc43a8b0700e211e40dc84b11a261f1c2bc88591c6e0ebc72682dd0c8602b45ea89a90d9d010e26d8180803b017c10a8ba901222c140c9871d0136211433f867109a2007405f804300ea00c413b82f30286244c5e54031960a0954143832300620b3a086cb05161a2ea40b5803515760fc44698461021a095405f85a113d5052609b839703b22c1c2598473034a05242de847900ce0c340d984a915ce0a6c08788ca83272be433d8482831701cc716871d1a4e002c64f890d1a5e26b449c870300be08545d48051000a2c1c73f8eb70f762c2477a8ad1161a3d4c46884b316163c145828e4503b2057c0408203001e0e5c2e9812d166602cc03580671c6e19844a28345035a25ec1988e4d0e7a119c3288f27031604dc0da8855047a1c520c5caf9038215745118547038e156c0df85a5041e))) (q (q (ReplayFast.packedGroup 6 0xf3a063ce45160e0cb47498e7f12620b8433188f90b1e2f7439e84ed0e361f1c2bc88591c6e05247268e9d00ee3abc47f832081833bd475b804f160e0cb47498e7f1a2624c464f82e11b42198c47c858f17ba2c145688b0d09f61f0c716873d09da1c6c1738b0311a204343d48b0b15fe3c9c72280c114761f54351816d0a32079405488591abe35a2056cb07065a3a4c73f893105c2198c47c858f17ba38b439e84ed0e360b9c7828b0b1aea2bfc7a987c70af2216471b81491d3a3abc4ed896503361e843868f171e32084405689c310d102a658388d11e0a2c2c1968e7f1ea63a4c71b81491c9a3a7475789db061625940cd811d0f422f5400c85a4809f2b445868eb709f6344c4988c9f05c2368433188f90b1e2f74582805d15fe2be443a8f531e4e3a4c05480410f86115c2f2804f037609ec73e82150f321e8c3ea80bd06ae16e40ec8d2706e60d741b3813b0f8e1a045c284df0af2043c42c80cd09da031c57c8b0d089209fc4d8816702622ccc0c340c796123bcc06480d11c5e14bc0a4871b1d3a0b9c75789db0fc611b412e852d027e11ea054cad1161a13ec581891f160a01743dd85b901c21eec5818ad1161a13ec5658acf1b422c1402e8aff1e4e024405480d1128213c418280c714760bf42fb83ce818f2c340488af910ea344c69380c71262327c170866311f2163c5ee8e2d0e7a391455787c70af2216471b89b31c9a2c0c50d8941103e2a342dc8b0d123e3adc57f8f531d26322c0ae80770a5e191438d8e9d0ee6276c219851f09d63aac74c8e871cfa057c07180bd017e223c34185d3042a019c17581a51811038e581891f17fa045c35b40a996062b4458684fb0122017c3d48d131262327c17088f90b1e36845ee8e2d1c8a2abc3dd86630e7a3adc582805d15fe2be47a98f271dea030451d87d505fa1a8c44785f715c61a9c1a980a90a32282c22580e309660be417887610fd6025c18e40e39cfa13b407688591abe35a2070cb09103e0c140ae809101932c2454687bb09f62b2c56789410bb214dc3d1817a816315ac387830280732c3402e8af9019217c454e80b5019e0f6c06c80e301c2084c14380b1032e00e41938b3314590c16581891f0192063c10a86650c1e15da0dfccb50caa32ca076cf051d2638dc1d78e4d1d3a1c8c173830517aa006415a852a8183344c4988c9f05c223e42c78bdd1c5a39145578b0d0122198c39e8eb700ba2bfc3158d7515f221d47a98d270f8e15e442c8e371366031c78280c11916032454e80cf0426082c1af80d9083a02c45db803916660b8a060cf051c8a38b471b8e4d16063a4c03b86451d3a1c8c3b982e713b6259428f87a109d603047168b031aea2bfc78b81bf1e31031e586805d04ba133406380a901da0c620dfc9c7084227142d5820f0bc101de6ba8aff177e2f5403b80ad024606fa185ce9308121a5c185430f82ce04da021c81f00850aa658684ef095e050211fcb09089209ec1b084b302be08fc1c2842e81471dec49e404f961613344b1805d08da09744cd828510a20b44051804f05520f1c20f430b8eb22f5433b88ff0d250c1e27d8438860b3c147498e870ee63a644ed89650a3e1e842758f171e323aac4e3842112a10c0e39b85ec824f1ee408f8127098105963c5816485f7024c195831c850311b412e828085830a1c1608a96810b20ac0af83770efe021202ac43f00aa0a4a163c25d08da0b1c04c857c85d3136412e893485b30a3c17982cf8b5a071200ecb07003a11e215bc6550c45007642a801c80472c2c1c485a28043008c01086ce856b047408f89ba8037049409389ba8033006400d86ce855b2b44586426d87f60faa128ce2d0e1a177c32240eb8562170407541bf93521a5a0cdcf53160e228c27584110336147a0d0c5bf0b520ca20cdc8d10ead06262a483ce816723e4059894481232c14585899b0121044614281828197276c7a98ba6810b02ec0424083919a1e9202fc19b0106001402f82510312066c2fa80830342094456885f70bf20b94086800500be2c1416780a903c613c423681bf0a3216e40f18ab310ca1a8446789790be604d404e80f5041609b41c484b306a60be406540a9960a11b40df8389133613340a0825d0702258c1a986fd095e0ffc054811084db23a446e891084a3066c5fc8b0283af09ec57241a1833617d4172805f04da2bfa0cdc0050f7604aa041cb07021a133426a805f03362c240d082e50bea2fe4571826d16062bfc0418a1b08ca0b140eb86150529068600287bb0255066e583810d071212cc0cd4153841607aa086c11503420ab45858251021a001402f8153031106865868ad083132c140bdc5f70bf22c243cf8a8d103e17d4172891f1596286c54a81e70002214c469871704da091c5e582fb131e264436d415385b22bfc1568b0b04a2043416e8af902a608c458241539e4e0b6415685f5193e24345858251021a2bfc16e8d1305c223e42c785f70bf21464565862b10de35d43838ad11d6e15cc172891f0b723c1400287bb160a39140a9811b054613c435089790bca3bd4716866117fa0d34143885106a6077c04b80d91b422b3c3f7839d0b0a1754343817b15fe2c2c55988610312275c15a417b915e26fc26d83e3179a0adc6af8e591ad22edc78c8501131e27240bd8a0b10f6106a0a9c2ad0bea0b645858251021a) (ReplayFast.packedGroup 6 0x28740688827033d00967498da115fe26146938d2f191609b447c858f17ba2b445868017003a2c1c0128e2f1cfa2c140178d110e92327c2fd811310b2052474e86630e7a13b40708b0304f616e475b87b91ea63c9c5848ef505ce2b3c56584fb0bca115c0e28717017e02f410a8557136209fc11e81270a5e3abc4ed89650f423c14499806b0f2500be5868025160609ec02685b90e9201743dc81bb09f6179422b81c50e2e0d5c05e82150aae1bdc37a84df082a1a340518681021e00bc5818b0d089226c413f823b1666059c0988137038626640c6807d00a900be584850b033d009627d8024803b368457f89851a4e34bc645826d11f2163c5ee86630e92327c75b8017160a2b447a98b0d1e4e3a4c196802f160638b439e8acf159613ec0128e7f09da1c6c0258b05002e1ee457f88c515a22c340178b030aba13ec02f87a90086007402e88c50f72157425881b909f61f0c16c88210ca611cc09582150406059c23c401d96122b4458684b3160a057c1968da115fe26146938d2f191609b447c858f17ba1d2402e86631d6e005c46287b91ea63c9c7498ef5047e2c0c7168a230aba1cf45678acb09f6013c02f88d109b612fc26487a91e0a009473f84ed0e360b9c00e8b0d0e920b6475b8f2708e6282c4aa851913b209140ed8075042a080c08787f91c8a02a200ec01d032e2ea405e820b0fd20b8c73f8e45160a01e464f890d11f2163c5ee8aaf0f6e21bc6ba8aff0c561c1c24d871309da2c1c1a9835b0fd23adc0b3819703be2ea403d8213083a357c16a8642803b2c0c2ae84b300ba2bfc46287b9003a0854447816d09020d4c3fe885506920cfa027cad1161a13ec00b8b030aba288c71684b3160a057c196874900ba3adc3dc8f271d261b9c45f8a93072e1a0c0ef820315de391436684811392076c1468aaf090a1a5c0968267171202a2025cd11032617ec5848ef50226234417388591e0a02b40a482bf14ba3a740c0404380020a1c1678290805f04543e1402585ba1efa00bc043160e013c57c8b0515a22c3400b802510560214584804b051e09ec1438b030afe2c2c142802e80970d941ab84fa804b2c14027801715a22c342688af9004a2c2c342828504ba0e7c076402f84ba225a012cb05002e00940208b02804b00945848e451436250416285311de6121c6d08ad1161a010c583832d1cfe013c6898931160a3d4c7938e93005e26344c08bdd049e13b438d8eb705ce077402581511d3a3abc4ed89650eb619dc78f8f0f15123c12025cd77090e2a1c6bf8d5f1ad100be582804f002e1d241db4025802e013c5828ad1161a010c583808515f1005e0278b05002e2a24585401780961fcc6d08d131262322c1f5804b0e9226345ee898115a22c340218b07065a39fc02784d115f221d45828f531e4e3a4c69385fb00e60334276871b002e010c583832d1d2639fc6d08d131262322c1f5804b0e9226345ee898115f221d469385fb00e60334276871b009e2c145688f531e4e3adc012804f160a2b445868043160e134417d808115f23d4c0af8051005e05a43bf84fb155100be583815f06ee3adc26882fb065a39fc7938e931c8a220c1d78e9d1d5e276c219802f071211542038280805f3c143ac86771e3e3c3c01780c11c6e38b41e680e908bd00be53f8410804b2c24779853105ce391444183af1d3a3abc4ed89650eb619dc0498f1e802f2c0c71781491d3a3abc75b83cd0f8609ec1b089db005e10cc29880c70892005c01285450efe1282063cef313b625943ad86771e3e3c3c5448f04812704ec78740818bea048c14d40518bea11fc12c404b80862c1c57c8ad1161a013c582808d0ef601e4172875f041a017410482470286059c2bb87d50359010e5688b0d009e2c140218b0b0d0a0a1412e839f013221441634043808602043a48ad1161a013c025805080ff3a4c0634051810217d45828b0304f62b44586804f0ebe1a0c22f864900a101361b384ef06ad012e0e985708087010c5828ad1161a013c26880930e96012c0408749009a074c22f4043960a2b4458684fb027e013c0fc8b09031e15fc0278ad1160a07e4584881f14362a344a087f1161a17c457c882b050e1dfc0c7863701021eec2dc891f0bba242c0218167032e02ec46d80df00fd010e40f8a8d15a22c345828081009e134457c80f302862d44160804281e706a418c8ac701e6240c46a413f81021eec2fa85b915ce18c4095413b85d23c12076c82b152d0136049804d03e502065688b0d009e134457c8b0500f20174106875f05ca0ba41048a4501022c2c1bb814304be15dc58481a50c81013e57f8749009d038e219819a818f1dcc0638e9c81c33a4c391871b1d3a0cb473e8148819328ec1e840c78ac21912060c6970dd5028e27a81d8801f2c2c236800f0045013e5828ad1161a13ec0278b07019203045848ad1161a13ec582804f160e1f0c5818aff128213c40518a3b018e148a051c0c11de62b4458684fb160a013c5838aa319161f0c75b8acb159e368402e8c9f15f221d46898f271a4e02b423684cd1336231c2af8381032e028a064cb0b050a13344cd88c710a228341ab8aef017e0bb437840c781de0f3a060cad1161a13ec582804f160e2a8c64587c31c5a2c0c75b8da1193e2bfc57c88751a263d4c79388d1161603044a084f1018e349c51d87d502da)) (q (ReplayFast.packedGroup 6 0x185c426810e830f349457d8c8b15f2344c2fd811881632bec29780b1070505067528ea70676037c48a8141078105365858f05029904660f888d702310086010801b0e7505de42f817683032bfc2688215148a026c1a6808903da1a0a024c2630091046664581f11096182435581250b5501d608c80751236187a0bfc6ad0c2105ee49c892482e32be43e4800882db276c56a81338e3e24ac1738ef90eba3c2c7908132826f2b54793813682d3202c0b4414382860faa0b4c4e9027e059e79386f282c320242ff413f819e04fa0a6cad50a6205320a8ca230d4905363ac8136829721843fb84071349050e41a8974821f3bd45848e99020e276c0878ad51df21d7449580df1d4e0f044838141818e10244bf413381be04ca09fc0c7078104ee74c82b51781032e38d883705ce032a09bc0df1e3e04ce1e086f3018d043e77a8b09021e222437980c707821294093c75d022212dc78241139df2043a088c9650eb5043e4b28f10820f3a7c75840f39d3a1c8a076ce9d1d6103ae437870681c721bc38140df9ea61be2067cf530df5031e7a984dc81730dcc4238352815b252c0db40a381462c1a048c26f0121020e0418b08815314644bc402b80560d2a032c0a916010186170811280bf05045864039815a2c02018c5f912dd008e0a88b04803b0fac213400380062c34568400980ca2be2001c4fb15a2000c0638b0903f22c12001c0b5002e037c01c8003160a2bfc2e587d70b760ac4559819d0b8e05fc581886500622a6c2fe856f09f6300422c81a709022064095874f0ea2162a003cacb0691000e00180b9160a044408a400389f62c2c266801d1606031c584838900c2033c00b803915fe172c3eb8b0508da097419981a70902008c261814b11362184473859f0f0a1e2c27e800300be00241ed8a2d08060804003401d818e2c245858389099a096c00e8b0480c3005c01c8aff0b961f5c06f80c716122be43dc84fb016a2b440308b031446038c585838901d62c140d3846d031e158c0a08481113612ec23488e709f903ae57c8aff0cea1e1434881af09cd038e5818a2315fe172c3eb85c7159e06742dd803115362b2c0754061816a13ec1a78b04807300e45818041160900e601c83b71609017e585846d00c100e602f80c716122c1456888470071017e57f80df108e038c462805e81d70d241b740e995fe2acc075405f802e017c3d481e281c7031c5848b0b0712211c56884bd016a2c1402e8353012611b41b684910802008a06fc847160e02d40d340d99282284c51a8a0a818f0ab427d80c716060da454e40c7816a005c0d382c281871fc445e40c189da1c7a056cd13090e0b843ea80c3193d02a638087c6814723dc2db8481114d024e263821308d502464778afe810b0e14584407d850e0a34110407b852e0b4203cc4cb039101d644c864d08a5015677a8b091ea62c347448e9f1d5e276c4b283071df213ac09988d11cf901460b08b0c809f156415b400b80161c0c6af83ba803b15ec0a28332802f045400e8017112a2c12012c70d0049013654181ee809702743d3401d803a2b4201acb09151a05c428d82bc803b005c4db8017161a13e400e85e510b602fc05e8b070a861e5c582401d802e2c3400e8aff0cba012c582401d802e2c3400e82e511a62c1200ecb03003a15740868b0b002e2c3427c87bb006a073c59085ad009a005c5868b030f7e2c1c0868b0b09661b6405f80bd0a8613e4581855d039e1eec59085ad144627fc3d489b50b4e1fd4000870904821d0421e8bde809b2c24581855d0f5214444da4035802e0a2c582402593b6038a00ec017161a009400b8b0d003a0b944698b04804b2bfc32e804b160900763158da11c5a322c356886f1a260fac47c87030936005c57c816b10ea2c0c7828b0b161a13e47a98eb70f763a4c4fb8577159e2b2c4f089ff12c20bf410a8c9f1a4e17ec2bc860517ba1cf400e828b160900760e787f5003a005c58686d9017e02f42a184f915f21f2c582401d96123bcc00e8531160e39fc196802509da052471b871b1d3a0b9c757875913b625947878f1f088e10d478d8f0b1df213ac47f870d159a09ac4d48034809713e4145875f15dd010e40e858a805f2a1c0198263037e07f2012cd5f04d100765848a8d0a6e176200bc025003a005c5828ad1161a010c57f802f0fb617d41e2404394761ee446282fd0faa076c27d8ae312aa115c5698b02803b0074012cad101222c3200ecb05003a00940218ad1161a2c1400b84fb03f20f840838b06808701045814025803a368469380170f722c145688b0d004a00bc2fa84fb00862b4458684fb160a00bc64586ad1a5e09b44c68bdd130235dc75b84d1002e3c9c7498a230b2202045838e7f065a0bec3e184d50d2e38b46af873d1ad213b46bf871b009619ec7228aaf0f6e3a7475789db0866066c0608e37150e07741be875f0cba2bbc146814c80970cb458684fb19161ab47a98e9316123bd446880511e0a391411c4043960609ec3e18357160e1a342dc8621161a00bc318812a805f1974104402595a22c3426880170f722c143a480790412045444781d315261db425a85971611007600b801d15a22c345828aff016a05fc5818025160e13ec1a987b90e920b7406c812b042a089a012c90509f5007657f80170f722c14568801d160e16e401780250cf6) (ReplayFast.packedGroup 6 0x136c30180cb029a13ec57e8aff0f2a01345808ad115b60e5c1ca8683160a120407e8afd009a13ec5808ad1029a2b6c1c48aff0966159426d83a30f4609ac43a80770fee17e45818795072e0e5434186030c56322c3568d7501d638b46d0849b159e2b2c793829512ce032468980391a4e23e4032858f0af22f7442c873d1c6e25ec4d981691cfe05245828a0d015e0c344b640af80d22bfc259856509b61fdc56d83891616140443a8b03072e0e5434186031e0a18ac6ba8eb70f7602bc07a8aff160625c41a482ea81eb3bd4173875901be357c0f340af95b60e5c1ca868306a60d6c3f4805d141a12cc2b28b030c0602bc08b8afe815f066c4b681c3093e0bdc222845b026a0f2405782c8819715dc17e821515f6349c00b8875000a050c58287a911f2120402e858f01f203d45ee8121024a259c418816906021cf428e85011a2639fc03284ed0af221640a480cb1dea2f2c28d83e5034907de57c81930aba288c5848159160e2b6c1ca839703ee13ec5808ad10966159426d8b0315b62c141ca83a315fa0b943d185f50bee120403b87f705e6087c07e829483ef1a0c004419f95fe005c2f3807682b32c0c57c855d0f76247c0628521033d03f65818b0115fa13ec56884b30aca136c56d838907461e8c1358397072a1a0c3018b0b159e2b2c506805d00960c344b6404b960615643dd81591482186c31d8655142a012c07e41e7878207c40638acd0de61c3478f8e8704122b520b4cb0b10622c0c43281e3123a1a844eb82190d8905360268afd15fe2c0456887bb09f62c0c58380c5029a05a41d18b0316022bf458380c515a213ec2fb85190f262c2a0b4c2fd15f6005c357851902d22c2a0a6cb0316022bf458380c5123e16e40268aff0f2a2b443dd84fb03ce2c0c5808afd160e031448f85b915fe1e5456887bb09f60b943d185f700ee05345858ab310ca078c05486a104d61b6c2f98755160a027410d8a0900ba156419241e78aee0bf45c2821515f6005c0b48b0b03c60a8c5828a9300ba080c18b839501ee1724113416987121e4a0a6c38916062c1c48f8afd0b722c045678acb15a21eec27d8603105212ec31c86d7044e1e243c183490ab2290412c8b18828b2c1c2f1821280ef005c54984db099a09aa026cb0115fa2bfc5658ad10f7613ec5818b09143601341d189f5129a252c1e181db0a4612ec57d80050f5215242d686d7109e170c28b404d95fa13ec5808aff040e2c0c5848a1b1de61e5464f862b19161ab46ba80eb1c5a368424d8eb7159e2b2c5688f270f76091c131857705fa1f3c57d8d2710ea00140a187a911f2163c5ee873d009a2bf457f862b19161ab46ba80eb1c5a368424d8b010f7613ec3ca820716062b44584824704c60bf457d8d27028623e42c78bdd0e7a15dc3e7821514363bcc64f8eb7159e20246af86391ad2216471b897b1366051448f837303f639fc1ab8149051e01a4505822905ce06fc01989ab159a1c3474381691566264c4d0834303ee06941f2849c809b2c2c0f382c51cfe16ac5828e4509da00cc2bc885900ee38dc0a48d131c9a01a433d82e7029a276c0e78e8717aa0ad40268728828b2bec5818b0914362c142af805d08da11ec0a286830c0607f4114426396062c2450d8aff159e2b2c3dd82e50f4617dc2fc860304c62c2c10882c5156620543fb829509021f82131c2e516062c2450d88090c7208a42ac848104c5091e00b8afb05fa23845718b0505be15fc585899b048d081e58487bb16062c1c16184e30b72247c546881f002e229c0ae8afb05fa148c571894b040e242c2bf883f160a24544638b0a844f2c1c22c891f0b721f4c14a82270cf909ae5858afb147611ba10dcb07123e16e41118add1776086c5498017107e2bea115cb090f762c1c2dc891f0bb21a044538b85045505f60be87f50529098e581863b0b4e0d2440a8598812f133404b889c822f2c0c50d881b043e145c303811684b328543fd40c981922c2a114cb0916061e9414a881b0451030e3f080c283e727b40f9420b80d2082a123c77912a508fe5668341010d08f61a9825d05dd08ee25d857484732acc35187d50c2508ce5838459052a22a456e422789762b72110c66b03c5067e5818af90aba19bc511819f0521079e5818b09103e2a3448f85b9143621940ae89410cbe079c452889e842716c435c407f9d2601fa108c4f1048905465818af90aba259c0a841fd83fa2c0a03bce451c5a2c0c64588591c6e0524726806900ee082e1738e87029a08260e789da80f301e41fb8aef095a0e94591420195fe16cc3c3886283fb15643fa87b30d6907ce5848b0b12821ec4119886a83df259c2d541e58ef2092a02dc05b04c105a60e789db16163c1c414875909663bcc0b440f981f203a42e4804f052907763b188b283b315044a3810a839f0cb437f4069865a1c7a01fc0bd017e1de2016c78f10a200b4034803e83870c5c19a820b1315050614781ce80ff3a1c03f8e99028106e627c838f164505067828b0b1dea2c244ed8ad50eba050409941b795fe0a4434e8860835f2c142af828b15dd06a613d8aee821f3bd407982e71e0a3a1c087419f9606214c242419d9d3200645e040099606120c57c80090dde13ec36680b908d21d020cdc3130ac905b65808ad0821f3a6408786ff02d90636341834c821f3c145858ea50676)))) (q (q (q (ReplayFast.packedGroup 6 0x180c3c788150a2228e428b860705d6001a01bc07116162bf457f879516022bec02e87bb005a04ac10a8acb006e1e3c0f58067034900de3ec821515fa2c2c2788941160604343d4801715661eec55c80ff004e20cc27b829108e616b401b850e80e32c1c0388b0911a2122a038cafb08da2bf457f879516062c0400b805d160e00b450d8ad101aa08542bb85f70bf22b942a4861500e20b941088465051e1e3c15888151326023432f82c907da1422038cafb19161ab46938143005a032447c8225128a38b473f8b031602016c57e8b0715fe1e5406a82150aee2b94143828d025a052471b86151abe2b440718da109361cf4276862b1aea21d475b87bb1e4e223c2328603006607c4566870d1d0e01f4038866d0f0a076c17586070a2100ce57e8795193e322c032803300f2344c65a86010c51035657d846d00ba11ec03381eb0abe0632064cb01161a2b4203ccc8b0bf600cc0f78d1280e338b44dd833880b7032427c805b160210dc5818af90aba2bf43dd81c1144627fc14580d5009d01266898c9f191634940c3804917ed016e57e8b010f760324583802d09f20a2c21b812b042a2ae41a68047017e150c07e8afb00b60174033846080b72c040168afd051613e41a68047017e150c341822f0f7610dc095821515f6119c0b5823100ba0f542de864708c201c42258293054a01e457d846715fa2c043dd802d160603e427c84370256017420c8b0905162ae44fb81e100b613e40d7405b96162acc27b805b058a0b2c52c89f1021501e657f8ad100f103f657e8b010f7604ac4fb84f916062dbc3ea89ff13c22bfc3fa8887164612ec45b80a5117903e658087bb002e2bec469888f017e1f540808afe81973a4c196883681932c0415640af8de604fc08a4095960e39fc105408d83b22c0a013c027161501f60e789db1e0e1d8c0ee8249065a23447798132804f06c4013405980b21702016c02d161a2c045684049993e0afc02440218b66193c310401d8d5a0fac47c801d0c0a2f740a487b700420f7a017cc8b005e09a2026c01d1afd00b6016804d160201f427d8ad115b60234583407d809a01f40168b0109f62bf41d18ad1012a2aa422640959552067a03ec02d009a2c0403e84fb15a22b6c583808d84760f0a03ec02d09f62c045688afd009a2bec1c48395072e2aa45858017160a017434180e880b72bec57f8ab30d661eac3a182150c8d00b65818afd011a013458084fb005a0254057402d96062bf40268b0109f602bc5828b0316120e8c57e804d0cf200b41cc8b0b13722bec2338b010f7613ec50d86a9102a02342ff84b500fa0434091811f038207cc33587a905220a7c2a1805b025502562268b0905860e8c48784fb15a2025458240af9612048c08f8ad1078612ec3d88b0b049602ba03ec39916161e8c26882b0805b0e8c57d8b0315fa02340268b01005a2b4427d87a3160a2c2450d82c305ca180c50581c10cf2017403e80e9037a0584585402d960a2c0c5848a1b160201340e083a315f62bf433c8123023e1eec27d80c9137219ac3d886a9101212d440a810d09b61ea4148829f0b5a219c505847300ba04ac10a8261005a13dc49d40c995fa013458483a31606286c58087bb09f62c2c40488b6811b2c140268afd1602032457e8b01002e013457d8b031612048c08f84fb0746023427d82e50ba2234c147828d0afe2c2c4cd8778811b02341cc8b0b0d3207ca064c4fb16120f7400b8afb0f762b4441d895c811b005c57d8b090cf213ec5658acf16c203d45838b0b011a2024057c6d515fd013e10f817c809b2c04568804f09f62aa402680af16090136580804f009a1394583838f09f62bec0e58b04815f2bfc58087d515fa1eec09584fb009a0a2c2e840a5823a0494576404f96022b44582804f09f6253c02684fb05160e9c1d28aee81030204417404f960a01344fb89ff13c22c0457f8b0915fa1eec27d8b030516013c58582c5086e2ae430a81fd0529013e0268b0115a213ec1cc8792809b2c0427d8ad1009a2aa402740778f7e344a027c04d16022b4427d8b09009e0e8c4a087e6809f2c1457e8b01009a01dc0578b031612286c0c98acf159613ec0278b01009a01dc56884fb0129013e58582c5009e2c2450d8b0b058a1eec04080a5052a2b9c3ef85ad06e612040658afb05fe15fa027c0f515f603e4064837300ba2c0c027805d1606172433f404f852a013c33f40f9841a17343668a0d0316282a07acb0914361eec2bf8667153616b40cc8ae681972c245858193019308341ab80bd05761e3a04ac24b073e0e84341818d06a60a3404a40af96062c2450d819315a213ec172860314162c1403ec2e50bea180c5728353051a0254585857f15f601f4106818a812b20a404a81e4811b2c2450d8ad10f7613ec00b894f09a2128c57d83a3096a2c1405782e515c608f404640af815e2c2c162857f1476199c0a083cf0b5a2e1457540af89a209741d082ef013221441ab408d8afe2c2a03bc04d16022b4427d8aa916062c1c48f8afd0b7201345808ad10f7613ec5848a1b0586138c546881f114e05744a783a316c208ac3398139117a2454046404d96022b4457e87bb09f62c0c0fb8afd15fe18ac64586ad1aea03ac5808eb715a23c9c3dd84fb1c5a2c0c6d08795093601340a68adb09660e8c1c48395072e15945858f050d06) (ReplayFast.packedGroup 6 0x56c25b8f27051e3adc3dd82fd0f2a327c5688617123e3c1c0298e7d09da00cc57e8aff004a2c04004804f008e056c3ca87bb0faa223c568800f006d00ce692817f006604b408c8e3702922b3438f870d05ce3a1c3ac86ff12d202ba029caff1602002401b804702b62b44468404f96022bf43dd804715fe1f54447834c808f2c0c580800915fa2bfc3ca80070d5e2b2c06285b9123e00b457d805d008e0b94027828f00a62c040238eb7000e0024012802d1606013c143828d005e3bd430b8c8b0d5a2bf457f862b15f6349c0a180b3025a38b471b897b1b4235d4075849b0e7a26cc147891f006621d46af81f1159a094438f82e70e1a0b9401b82311e4e1e5402e8c9f0d5e2b440628055001e219411081e3136a0a8c3508d1303d60f4c10a860b02ca2182029cb0b1566078c28c82a30d4207ac10a8861159e05a40258802801f024c14382a9050a21440ef809700c6003a027c04705ca0d32023cafd15fe1e5457d805d00122c0400386af160603143dd802d0256085402381eb054601ac23a81471615011e581802d15fa001c58080c50012009401b8aff0f7604ac57d82150b72247c5c28ad1009e2bec02e846d08f6019c02383e91495013e585886504422acc0f182a317be09541ca86bb02be28bc120847302ea239448e4047871213345ef83b500bd00be5818afd018a1eec2dc891f103e057401740379606001c584881f15fa2a340048b01018a1eec2dc891f02ba15d40a7862c805f2a341024025961a10a2004c02509f600940168037005a2bf45818007123e2c040628acb004a002400b8afb09f62b3c02387bb05fa17dc571802e808f00dc57f40099dea2c2407c8f27002e2bec3f98c9f1d6e322c356817f11f2038c7168da1093634943dd8aff1aea089431587d5148e0bf45ee888f0bee1744571873d06a60a34143812d1c6e357c019897b136604640708acd05ce1c34128800915fa001c2dc8b03123e2344266805f1336258c25d827702060a8c50481db10260572004cb0b00fe28ec28c8e7d141612cc00482f9115601143b0403783aa074c3af854e804b2c045868ad080130bc41f1831f04be20fa003c00716020452003cb0715fa00b45818b010012064c584802502da001c0ea81d300da2144008818c800f2c040048025000e2bf4581819316122be42ae87bb15fe1f5428684810c06054439c87cd040100965808ad116190026580805b000e2bf43dd8b07005a002401281d503a6283417280bf0d06223c4288b6f06ae1f740368acb006e2c2457e8b03128203d201bcb0b0ef20ecc17a8b22804b0024580805b000e2bf43dd8f27160e322c3568aff1aea1f544478da1148e0bf41a686cd09022b2c56785f70bf20a341438d5f016e163c5ee8025005e2c24468815a804b39fc64586ad15fa18ac0758e2d1b42126c39e84ed005a357c3f98c9f0f760bf45238eb7160e3a4c00b832d1a4a05fc38d8033025a046471b8149159a032c012402f9606286c4e988150a22145c303896a80132c045868ad0800f2c045838afd005a2c0c064800703262c2400481d503a6214429c806d00220632004c00716062bf45808af902e2288c2ae81c10cde2bec00b87bb15fe002417285f708ca180c3fe846912ce099414a85b315962b3c3d1861b0fee192c326849680132bf4581805b1602001c0c98ef51d6e39fc7168c8b0d5a2bec693814311f2038c1128661005a03244a2873d09da2c1c6888af90bf62bfc0178c9f00c2368442c814900d20b9c71b8ad10c5635d40b88b090aba07043dd8f270256085400281e90fb22b2c00487a9008e014c5858f0500ea1d640578f1f15aa276c0e78e870da62b3401b885100ce01ac6af81ab0c121b9430540379606288c2ae8afd0f762ae401b8853009d014e1c5868300d624ca017c79515f9001e0648b01160e00b400381d503a6283405f806f1cfe322c3568afb1a4e050c47c80e31c5a368424d802d0192001c6af86e9128a1cf4276805b15fa2c043dd8b0703aa2c0c0e9885115ca04ac247810d0f522d7458584d5031a000450680bf157235a402e88751d6e3c9c50d8ad11c8a01b477982c500a635dc6bf802f15fa1eec5818631010218843358880805f327c0178e370292393404a8bd5013619fc12a83230b920cac34b406f9612042456840538f761db4278888105d5001e5818b0100b62bf457d801700ba322c3568d27028623e40718e2d1b42126c43a8b0701923adc7938e7f005a2bfc6ba82250c561e544a28c9f0e7a13b40388b0b1e0a001c5848ef50966014c1728ae508ca2b441a986030fd203a4146828706b601e40968d5f1c6e05240f88069159a0b9c3868e87039e276c56a875d015e3c7c20b81c30392129c20e806f02a5014e0648b07000e2c242598b0100b62bf457d80711cfe322c3568d27028623e40718e2d1b42126c0168225128a1cf42768aff0f2a005c02e8eb70f763c9c095821515a201f4146828703d604b4037806700d60c3c71b8149094e11ec0d68471057206d47228e591c9a2f5408783011666014c07b407d9602032457e800715a21eec016812b042a2c245838357069a0d8c02380bf136208dc25989b1094e0fdc57d805d15de065c033847b035a116c0d98334806f2bf43dd8b030aba0b3c4da400780e22c2c57e8aff16062c043dd8a1b006e0b9457284650422)) (q (ReplayFast.packedGroup 6 0xfc3468080807f2c1c5848a8d0b721eec0038681170a117445d808f009a0a9c00fc43f089617aa00acb07000e2c1400a868d010100566d08c8b0d5a05fc4c68bdd005a2bec51d8b07160201242fc804f193e2c2401780771a4a2a347798b05018a38bc14c800704f618cc6bb8aff003a2b4430b85b91cfa3adc3dd81a312b62e14689812f0252007c05580d902922b2c06082e700a22eec0218aa7048217ac16989830e76021c43c8bc10dfe276c00a8f05007e152c3bf405195f62c1c22e86b90e222752027cb05160201240038b07009e1a34040404f8bf21eec34086310255012627d800717f22c0402882a3014a001c582827b15fe007458385b90f7613ec09580af009e2be402d8bbb06ae2bbc1ca88a90091016e580801d15fe2c14052805109f61eec09580af009e2be4016866b000e09ec58385b900b60e540e283571152155c4cb405b96022bfc58280a509f6001c13d8ad115e1013e02e8215005a255c151800704f62c1c2dc87bb0892179402c805b038a0d5c05e8395046a0dcc02788a9166e00ec24f8bbb0b16176c318808f032a21f410b85eb027a0692057cb0100a213ec0168957054602940038b0504f62bfc58385b9003a1eec57d8a3b0cce1a7c32d8af908920d5c5778373045a0e5411a8681170a0eb44548af3138a2b7a028cb01022a0294582800704f62bfc5808ad100a20004578409b960e23cc408405986ee06a2028cb01048a2c0400e8b07089e029458287bb05220144095829f00b226c45838aff11522c1c2dc8b05000e026c00e4059817e016203bcc8b0d5a05fc4c68bdd1302033439e801f00ee38ba052c0a516020452052cb09160e2c044038b07003a2c0422780a516122c1c5468007160a16e440b89c1010102961228291003a2c24583844f151a001c58285b901a6026e04088dd1421013e5838007037626c4454804e8117322c0bf8d7715fe1ffc543895f1586182c188408989e20184148407389e2014e0b9829080872c1c5468042809b2c1c0168b0900da2a34361404b80a61fbc36e401d960202245808115000e2c1413d804d1b423adc580801715f600b451d8c8b02fe349474987bb0d5a018c3e1808117f20d3457f8d77131a26045838e7d06e62dbc2688bdd0b722e145678acb15121d7c3858aef017e3c143c8877f00e60e8c1cb804b0b2a03c40738b091de603d40588af91a26327c6598e2f003e1cf400e4089961a2b42039caff013602240f68bc8809b2c045828115051e005c57d87bb000e018c5fc834d15fe2dbc05f875f0f22012c095401f9a4a322c2fd817f15f601cc4258d25191617ec0bf8afb1aee022c039801f0099028643c82b2812f0e5413c406d9612250401a405f80be23040364095846a2cda049cb0708ba116407d401990fe20dc4ed807b15aa24ac0938e9900de2f041e08019018e1694038407b96123bd403d408d8ef21e4a03dc113024e01bc1e080c700e201ec25b8f0510d900565848ef30a620052040c27b06ad00760c88555003a0b9c41b89db15aa1d7403783c1018e01c403d841310da021c495887905663a6203ccf1b00f101fe063887f00e22f0408240158eb204da008c011002a167203ec6ad028605fa03dcf2102cd01e6790843480eb3c7c06740719e3e059a037cf2701bd01b632880f280d7099c38d40698ca21c6a02fc6510e3d00260048afa80971f540c04033922200ca007c00f15f900de0dc8b0c805b2dbc02f8afd160a00b458580070b6a2bea016c04b161600b4003897d16021eec1b0803704f6203417e8359017e028457f405f805a13ea02acaf9160e0344421805f0aae228402a4061960e2a345b2404b95fa2c2c00385b515f6012c0308063800e2c043ea8bf90aed018601684fa80bf2c1c2dc87c1151a19ec3b280d1143a1abc36589cf11861524148880308b2141440e858b0ece18342bb405b84f606a41ab846d00ba152c12b807a80ab2c1c22c8a8d125214fc2f7401f803e182a029c1570dd9012e5808aff00962c2c5448b0480a30914602404b80962c12027c7bb160e16e436b849f0b1a1032025c02d1616001c0258aff009e2c2402981d300a1014e57f804b15a2013c5548b0880a3096c5e4404f805a2c2c003804b04f62bfc5838afd151a013c0e9809b179221cc2a58241154d013e025800715fa09ec585802d160e2bfc01f804f06e60d5a01fc567007e0d32027c7bb160e16e40a78a8d0a7a205c1228b851639012e01684fa80932c1c126844f1421011e69c8d3b039a074201bc1d7000d00ce15586bc805f2be43e489ce805b2c345808ad0804b15443de4007800e2c12007ca8d0ae9002664f81871a4a344c57c8c8b009206fc11f40078012001c57e81591601002601284fb004a00b400781d503a6214400482e506990026012803716020024007802d03a60754428800715a200cc0178aee806701441ca818c805f2bf42dc8b03123e1eec5c28395115215d40528232801f2c0c5808009000e2bf45658025018a1eec2dc891f15fe1e543578047089a1f544478acf009e0a3c145815b005e003c4328a3b0a3202a435181b70a52282c3aa8349009622ac504845906a620644188b8d15ba0be453a400f9b4238b46ba8c8b0d5a2bf457f862b01d6126c012802d16062c04004804f050e0a346af80b70b1e2f7439e8007005e3bd401b80470516) (ReplayFast.packedGroup 6 0x16cc58387ad151a047409287bb06ae2b7c28a400d800e000400687ad004e0a741d283a70351003e3d687c3000d00265808029001200044f68b070b72001c13e87bb001e008400382e50f4628dc0254021805200243dd8001160e16e43d6800704fa2e143468356801f009c0068001000e1eb414e83a5074e06a2004c00113c200a4583800d0f5a009c003827d005a01b41c787cb160200240028afb089a00041c787ad115215d2004c001000e09f43d685d119160004003827d0f5a00b44f08029160e01b40068027071e1f2c0bf86ad1b422bec58087bb05fa26040028aff046638bc692817b17ba1cf46bb8459001e3bd475b8ad10a0216e430b8e7d088222a401b84af0956357c0958635093e085464f802306ae071404585e5154e0d7426f86f5029202f41208047055e344c00480c108462bcc16b8ba301420b9c0b7803d077a0044144876313b63c144958ad502220082007c001000e09f43d6802d13c200a4583806d001a009c1c787cb16022b443dd8afb13da27fc4fb85b9000a0b0c3338173048a148c57f800f005a146c58380070002110413e8005052a094c41882db099e0ec42f540298002009c4808006801b1eb4003800104fa27844fb89ff006200343d687c3000d00365808acf001a0b941a6400d800a0474580802d02462c1c57c800100522bec01387c90b6611f401a800704fa00340d0802f16120e3c019813501261a341ab4033800a2c1c47b85b315f21f240168689063623ec26f87330e5e0a44019893f0b620904326803a805f0014016802f00a500c600089ff13ee278457c87c90f5a00b40188001004e216c0034031960e16e4580802915f60dfc398803108fa0a54036803509fe091417e8aff160e2be40008b0100522bec3e48027071e0014398837f0b72001c13e803f026a024c3468356807f2c1c57c800100522bec3e480050e620dfc22c85b9000e09f434484df115200ca01ac007000209f4002844f0aa20712006cb070f920014000802d000e110c21d88fd1612154433d8667089e109400681a1052100c657c8b070f920014000802d000e110c21d88fd06fe1cc45848551052a199c546844f1251009e5868ad11601009603588ed00d1008e27984630541008603a886d00f2008200bc0cb002d0086063801f87821eb200bc87f1d26005a00ecb05160609ec56b401b8036030a00ccef5019a155400c401b960e16dc47b858a802f005c08f801a80330b9c00c401b9d2639f4583883701da067419b40199dea2c240118018802f39f40a4887f1cfa2c1c41b80ed027614ba00acb0515fe0ad400d820f1376200c0a540118dfe0c24083400d960e16e4172824516ea0182002cb01000a2c345684005800e000427c8283000a0e941d38bde800b2bf45828b01002e2bec3dd800700022404469828309f21a9c58380810d1a001417e8aff017e1d7c2284005960e2bf42dc8a5714c60554580400195fa2c040008b0d15a100060008b010229000658280010f86001a000cb01160e005400f800101ae036c2fc81db09f600140108b010002005406b80db09f6076c14c801f160e16e43dd8007160a00345848449002226c400e80590eda025200ec02d002a2c0400f800101ae036c0ed8215160a0174003827b0bf21eec17e81851e0a18cc5838e45001a3bd443a84fb1cfa3adc00e868d0101007600e8617160203147178da119161ab42fc87bb05fa349c03e88f901c6126c389858f17ba2abc3db80c105ce35d456580d701b6076c3ec862b005a2b442dc81a30d022e146898a5100ca1d645d7806f150e01fc1e0402195f20094018868d051e0d5a008c0bd0bc9003600a8b01003a007c582805d000e09ec58380010bf21eec17e8acb01ae036c0ed87d90f9e085427d802d156616e44a08a8d030a0044013825f09ee1c1416683ad0ee21d9c3b2867b001a0a5c0404011805a14d429384d680032c0400082e5000e179408a40019602007400a801f160e1abc01685190f2a001c2bb82150f9e1f64582805d006a001c5828b0709f60004346808080032c0400a87bb159613ec003801d003e00845848449160a017413d85770fb21f3c3ea8215160e1abc0168519156616e43408b85030a00442398a3509ee178c0138001054605e40d48395046a2bcc5628b2680032c24583844f0522302c35f8001048202145774011800e112413d802d0a322acc58385b9007e046c1518b2f002206a201fcab3160e113c148800110662bbc360839702621a6c049403595f223144da81151596113c01a868d010100d600e802d16022c1c2dc87bb000e1a045c280350b6a001a01ac035146a1c140a28659062a03da01ac01d160e16e404d802d10662acc360869b08ba0a543da8a850c9a07fc4128a0a8023097c0084021960e1abc2dc802d000e13c40398055089e0a44147808900022c1448c892300ba28dc17280bd0d0615dc0cb82150faa1f3c3ec892d0159007e57d84fb00c5005627d8b01000e2c1457f8ad1002a09ec04b8af0802b013c5828b01160e012406285f9000e09ec57f801d0b721eec5848a8d005e0054106805d007e2eec0e28357154e15341b98241103a1a040478021005a2c244a085b9000e048c153801f0069008657f8b010f760a54010867e807f2c1400a805d15fe08340248b09005e2c1c0278b01018a17e4003827b003a))) (q (q (ReplayFast.packedGroup 5 0xe8c0948032803313e400388951609000600087ad0be1004e5858013074200c40338562802b2c2477a801e8017002c57d800315f9002e0008b0500160104581400b801615fc147804e80172c140058aff00022c243d68020801f0084582400b8016090c580400b95fa003c58087d51b4201247168b03008e391458286a31476010c000800300160134565882309363adc5848ef50f5a2b3c00a8519004a0b940d38e7d004202c40c78ad31a26015c01c8d5f003a24c4059802f02920304173802710ca3a4c0168019006e3c1404e8916806f09cc13882750121009e02380150a3228ec0248b0300022c143d6818f15a6344c498800f007202cc02b80250076000c5808acf0faa208c0218acb01620134584802105ca069c73e8eb71b4238b4005849b1c8a1a8c14880a90546060c0228037013e218439688e90ea61d541114025809238b4722800f16021f541e28d13126200e40598aaf1b42002c24d824f14761a8c001804b05fa07d402b8047002a146456787ad009a3bd45848eb71046010c5818acb160a00042f8802101620a1c01f88651d260094173802d1cfa12cc0e38027072e09ac26d803c807f2c143d680010be20a1c001800f16022b3c3ea8a3b1046010c0248acb016201345848021078a344c49880390166015c17e80151d6e3684716800b0936011c722829101520a8c3a68851038e00fc0228e7d006d00b6749887f1d6e052400c80171e0a276c48b802d013a24ac40285e91d3100de74989171e0a006200acb010faa035c06d81da801f2bf40268b091602000c3ea8823002a010c0248acb008e2c143518a3b00021eb45678a270042003c0c781770b8a133410e80370a3227743e8404d80922c0c0238a3b12820132027c0010be21eb2026cb79079d012e3ea86d080932c140208000808f2bf458087d501de03740ed403f807e2bfa005c0031a4a002a00fc4b7003d010e0008b070f5a02d40d3403f8faa06da00acafb06e9001600a8004806b028c002402b81060012012c0251609002601a8009005500f645f88d880770b9423240378692001201ac7af000d00ce05383f2805f1ba42898994803f2b543ac802f00e200cc00f401d9abe2bf40018d250775001600e800480670024063401980120062018c009011900be004806e805b002403d402980120fd2013c00911a1008e0048792804300240fc400f80122a4a006c4a700132c045684003800a000c580400795fa00165828b010f5a001c000827d0ba2009c000802116120e3c003827d0012003c0068afb000a0474092802d024608e457f8b070f7616cc3d6835711522b7c28a40218002001c13e8009001e) (ReplayFast.packedGroup 3 0x2f743ea802f01ca2abc43f814900be0b9c00a89db002e00442268005178100260008b09160a001c01087ac80032c1400c8b0300162c2c12e8043103e286c0038afd151a00343d68001031e003c143828d001200a43bc80b9034e0e8c00d8098801b00640218b03123e00640038b030f5a063c57e8aff00062bec50d800d08e6282c4a58522801b0064021800716062c143d6818f0fca19945808001051a0a1c0018afb16f21f54546800b1616133412e881f1436004c0b180bb038e0a7c00f89e7001a0e24061803511aa231a006c01900862a3458584cd160a0974011800d07fa01141dc802b006a245a00fc3cf0312)) (q (ReplayFast.packedGroup 1 0x243ca8afe80032c0400c80070f5a2a8c73e8c9f00122bfc722800b1616000458483891dea3c1c7168eb70086368457e8d5f003a000c2c78afb130e) (ReplayFast.packedGroup 0 0x58088d9160a001c0208afd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080004004000000404002000000000000000488400000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080004004000000404002000000000000000488400000410000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080004004000000404002000000000000000488400000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 82, 87, 91, 94, 157, 170, 178, 206, 218, 235, 251] 0x800080004004000000404002000000000000000488400000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 47 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 46) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 46 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
