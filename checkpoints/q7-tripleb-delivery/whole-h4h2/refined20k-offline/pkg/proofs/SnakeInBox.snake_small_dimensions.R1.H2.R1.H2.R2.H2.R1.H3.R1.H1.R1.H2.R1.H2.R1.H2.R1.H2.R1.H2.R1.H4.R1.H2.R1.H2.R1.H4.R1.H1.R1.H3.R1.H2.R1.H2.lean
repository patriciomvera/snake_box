import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e635469853)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d633c6584b)) (.fork (leaf 0xd219c32849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3783f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b434865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xee19c2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb215422815) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b452825) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x202304588a1)) (.fork (leaf 0xe61ac31843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a23344684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394628a5)) (.fork (leaf 0x11e23445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a232463889)) (.fork (leaf 0xee1bc33863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61cc3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0x128820))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1622a452889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619431843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e470881)) (.fork (leaf 0x1622b4558a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x18624c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x104a07) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235469855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21c434867) (leaf 0x123816))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b1) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x6d05a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15626c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1181f7)) (.fork (leaf 0x1d22c454889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31823) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x17a2b45582d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21e434865) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b81f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15229c52889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762ac4d83b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5582f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744888d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45a839) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021f42e83d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c436831) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427811) (leaf 0x110a1f)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631461883)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x5702e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x14227448821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x13623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1101f7)) (.fork (leaf 0x1d22a452889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0xe61ac33863) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x117197) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c470881)) (.fork (leaf 0x15a2ac5288d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x13224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62d459893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1111a7) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x116a2b)) (.fork (leaf 0x1021f43a83d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x13a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1d239c728e3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21e434867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18622c41803) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b432863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c64869)) (.fork (leaf 0x1a625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5689d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8b1)) (.fork (leaf 0xe619c31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19226444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1151c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a453889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45788f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d454839) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a2334658c5)) (.fork (leaf 0xd219c32829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0xea1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722844c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5602c)) (.fork (leaf 0x1da2b44682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da374668c5)) (.fork (leaf 0x1d61b435863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x19623445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x20238440861)) (.fork (leaf 0x1722d452895) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b232463889)) (.fork (leaf 0xde19c31847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4d897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10d1f7)) (.fork (leaf 0x1722a452889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1da394668c5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118a2f)) (.fork (leaf 0xe619431823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61dc39833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45582d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x18628c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xea19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a472869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0x123896))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1121b1) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43a839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1f61ec3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1da2c45682d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x15226444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba16c2a853)) (.fork (leaf 0x1722d4598a5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10d1c7)) (.fork (leaf 0xde1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x122814))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x2022043f879) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10f1a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a631c61883)) (.fork (leaf 0x103163) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c69857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5a034)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac2582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ca31452865)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x112a23)) (.fork (leaf 0x1722c454889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xee1a433863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2844f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1161a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5588f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744888d) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45a899) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e3346584b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xced96242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43683d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1da3ac728e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d639c718c3)) (.fork (leaf 0x14624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xda19431845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x102a03) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c54869)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac678cb)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x87)) (.fork (leaf 0x1da2b45282d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1922a444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2cc52895) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x115623444))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45a899) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3785f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1e635469893)) (.fork (leaf 0x10416f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ca21afc35f17120d82288ca2b17fa28a2287cf63090a3d92286cfab0a4e3eb2284c8b117d622ba282c9491671140e7dd82851f7913ee27d8b208a03290c43984f089ff222444b88d089d3241427444fd95f22c2a27dc67b178a19f227ccb9d076d13c6580898d145d125624a8b2889df04c412c44ed83aa088a274c90304b1137e0b2818904c113563ab8bd10eb1133e1da8b28898b237446f8b38897b191c5e28644896f215c59644ad87722ca2253c7f7164d1296591872717a21c92250cad515b22ce2229c4511712114a0fecdb703fa36e224bc8cf17d6233224ac96309170c341de448790822afc4d54469836e0962232c5690ada117652186f314c611664398a2888af0a142a8444990e220d4458444784d61e4c35b86b2888b1e4c221cac3155111063678756886310c4411443d87220e3412e443b835a073c3ac4439871e14bc1c04435964e237446f87ab0f662af455c8b3908631edc217c7b507fd10b64688be911a9109e4c98425932a096220cc79317ba09644c98ab087ff238446d826087fb100c28c43fb86520cac12343f38d9e265435943f18ec22f3c3ad43d991ee23ec12c43d786320c5412343d596520b041a543d39fba3fb217fc2ff1c310f3e17f8e16878f0bfc70a43c585fe384a1d9c2ff1c210ac61588d2e875f0ac469643ad856234aa1d5c2b11a510e9e1588d2685b30b6469043a585b2347a1d0c2d91a390e7616c8d1a87370b6468c42e385c6340a1ccc2e31a010e561718cfe86f70b8c67e437985c633ea1bbc2a519e50dce1728ca286e30b94650436f85ca327a1b6c2e519390d9e0698c8285b70b6c639436585b631c216fc2df18c90ace16f8c62855b315415682b3188d0d661568c4286ab2c7c42c4353963e1b4a1a5c3c9076d0d061908246860f1d9435d872c86071a5c34c8b3880cb019412343019c62215c71942ff9c1a09b470742fd9a0a1b0468342f991e623d459c42f7932e266412c42f398f631f4175c609164d0b8e67b826b19f10b6668a8d1702571b440958b2c85af34145b48d06859734c4699815182a22c8c37a42b19a4609cc69242a799c633845b18cb8854b0a4466e8ccc85230bac17982e5194a0b5464b82e3190e0b6c63c82d9054e0ac416582d7054a0a447f58fe918110a461488c16854b0a9461242d785ae30ba165c2cb18790ac61588c4c854f0a9c62e42d985b231aa179cca7196d0bae17282d501a633246658cb9194e32cc6518c9505d3320c63d8b5918f90ab61568c3104ca30ca156c2ad18690b9664c827119350b5606982e31909034e17282e905aa0acc1568c5718b231446228c47188230d40698c3285d30b7c63342e585b631d2171c2e305be0b6463442e385b631da16fcc5f04de318216dcc6d04d231ba16cc2a705aa316a153c2b1054e312a158c2cb056230ea165c2d7059630b216bc2d705b23fa47f38c0685b30a4460a42d7854a308a16ac2a705663122153c2b1054e30e2158c2cb056230aa165c2cb05aa3f9c7f28c0485ab0a4460942cb854a3082159c2a7055a30da153c2b1054e30a2158c2b105663f947f18c0285670a4460842b1854a307a156c2a7184e0ab41588fe11fbe2ffa158c29118190ab61528c1a854f0a9c1568fe31fc23002156c291181d0a9e60e82a5963a3062148cb191815002e0048baf00150a1e0048bad00150a160048bab001509fe0048ba9001509e60048ba3001509de0048b85001509d60028b49000d09ce0028b47000d09c60028b45000d09be0028b43000d09b60008b41000509ae0008b3f000509a60008b3d000509960008b3b0005098658f8b1b1669097658e8b191665096658d8b1f1661091e58c8b1d165d08fe577800a847b2bb4005421394f2002a106ca7500150826436800683f721a400341e790ce001a0f0c865000d06fe4318006837b218400341bb90be001a0dcc82b000506de4148002836b209c00141b3904a000a0d8c8210015068e40e800a8343206c005419f9032002a0cec6eb000d066e374800683331b9c00341938dca001a0c4c6e3000d061e370800682eb1b7c00341738dba001a0b8c6db000d05be36c800682db1aac001416b8c4e001a0b3c625000d0596311800682bf188400341478c3e001a0a1c61d000d04ee30d80068273186400341338c2e001a098c5f1000504a62f68002823317ac001410b8bd2000a084c5e5000d03f62f0800681f7177c00340f98bb2001a07bc5ab0005035e2d3800281a7168400140d1800e167c00240cf800e167400240cd800e166c00240cb800e165c00240c5800e165400240c38006164c00040c18006164400040bf8006163c00040bd8006163400040bb8006162c00040b98006162400040b78012161c00540b58b060022059c581001102b62bf80088157152400440a98a060022053c501001102961598004814309dc000407d84e6000203dc271000101e6137800080ef09b4000407584c20022038c13b000901be09c800480db04cc002406b82620012034c10b00010196084800080bf02cc002404d815a0012024c0a70009011e0528004808b01c4002404180de001201dc06d000900b60348004805301940024027805a0002011c029000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d004e000801300050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c1a3e7cb2907921b5a3e6ca4308b10eee1dd85d48f9709ac203811102191f2613286528f8f09a404d807e8b532cac24185a88f7709a4041831300fd13f600584fc8b07160c59047b592e614b23d9c2690a25145628a8b20860f0c1c59143f384d60fca348cce30d2233823d8c22516ea08a23d7cb270f662f043d8413d84e6120c08e81a7022604f23d6c80f001629bc4b88b0a8f57114c5954447932a111a237c46f16591ea63d78b268f4f1eb459347a58f662c9a3d1c27710451cbe3978b228f3709b4416479984fe29ea3c5c9ad16551e164e58b2c8f07274c5964781939a2cb23bfc28515e11df64e48b2c8ef72744596457b850e15ea1dfc3bf16510ef61de8b288ef30eec594462984e218a213dc26d04f5179e13785e68eef09e44bb4763889a2caa3b0c26b02191d56134807e8ea7099401742b584ea0ad2225c44b165511462288b2a88e311c4596447988f22cb23a8c47716591d3e23a8b2c8e9b09cc09e4185830a2c8a0bfc17f164506060c08b228307060c591474184d61aca396c9af16551cae4d88b2a8e4b1cac59147238e5a2c8a38ac72716451c4e4d98b2a8e230a1c583470f80162c2a375c7ab164d1a1613485f28cfb1a14590467b8cf62c822c2c67d16410e5633f8b2086df002c2c242df872a0b7c67582a719c2338c6768691199e334c1b742df8dd61c3c3758ca705be32fc654836d0cba0bcc1b282b30d060d6461f8b4d18811c3e65c836f997a0dba2cdced10b363b4a386cb270c0e2b0c36087aa82fb05f459146f99ace1db46b44487890e2caa206c40d048d1576005855d0b091bde52d86f5945a2fb451246838d06314a286c50d1f611bb62868fae8dd71a1c66c42f385e631fa32ec65d19191ba65288a2f041a234a373c4f309ba2cda372c773039a0984371c27504b91b866f982551be11b7e6e386dd9b4636aa36dce8311c63a1236ccabd15722ce236bc30d07750ed61dd8b9107691b5653185d914491b4e49e893916711b462a081ea87bb2ca41e183dd077d1b2e37c86ff04b11b1e11a82248d8b1c34387825888e711cc59645e389ee178a2d6c2650b591ac6384870304b11abe4398a3b11711ab659387b3179a1eba353cb2715821ae43d5406980d202841234377871e0e2c59b42a58d4e1aa415882d90d2a344c17182a5194e0d9c65783770d570a9c66042a586ee0a9c1b88cc519b60a9467a46a9859634f2353cd511a9e1a9c16bcd3f05ae3502353c6950d33343c1d283af0d2f0b2c69d469587321a5416dc68719b60b6c1b88cc68d2b33c43438cd719991a1e16d8cc306df329c16fc2ad19550b6e156836719610ab61b786870d2a0b6c16f868305591a561798c808d0f19746474683989e174c62846819bfe09dc70046779c7e09d472046759c9a21dc727466f96423c2c4b98f0c8cdb3e0c5228f848a1b14347d685df1f5514362868b2a8cc73f341438fce86e73f540058fd686e30d9c65a83730cba0b54649436786e2198c17983668cc7197464843019c660c0459682a31c6119865938ac10d7e1eaa32ecc89013e322a140c26d057e0a0413d465b964e1afc5938ac10ff61ec232bc7b1164d124e7b184931ec919564c18a3d1455194e31685b10b59194632a864a8c872cac41f89b303c2082446746418dae25d442e462796421774312c62b0c5a0962311c873147628aa310ca6308821884428861e8c431764466461f8882096230ec88106c1186e301826911fe182c2894619964e2b0c3d646179ec612247b246158eb617c4084826082cf2cac4d78be51361050e590814302ce19f2309c5ef0f6e1312304c7a9164d17c63ab81710eb517be3dd87bf07fd17b604a825c8bd736dc6dc87c3164d17a65538bf1155d0d0618e83408bcb289c5ec8a2e8bc70a8423745e1930a261c12c41878e522c8a0b7c16f030e1d622efcad1164d1776590867f0272176e34582608bb321f443f82588baf1204241825c8bab25cc5904139964219fc09c867a8ba308941178b830fbd170629084090a3116be4d58b2a8b573d8c4ef8f648b53044c22945a79656120c089845082f71c6c0c08b7302f5169659682970902168e23c8b6d08e5081e6db82071b71168635386a91671167e2a489d28b3b3ecc2a38fb48a6314c42cbc0330b2e2c8a2cdc94b128e09822cbc4651651140652c85008b2b26444c782588b2721e4458459187fe22ca2c7cd6d1b051636346868f0a9114c601185310ae5162e42a8a6b092d162624c8b368b0f27345f489d08a2f145c59145838c76190433f45819f2e09fc7cc4531806600d401b80230b0614ae5918a430a622ca45ce83b70b0214aa2c1c0331646129c5908031806200dc01184bd076e2e7459445818c022c9a2bfcb7f044915f612784ec8aef3b441c98ed28aeb3d8c7b289ed13de09822b9cb2907722e6c1da45718de628aa2accea71d7115563798a6310e614422a9cf1904f23c6a2a8ca63146115367db854c8a5b2ca418f83b48a3f147c29685428a07140c7e0454d8a063efa2a5c9d913ae2ce2223c6ed0d9e111a2a4cad715a62ce22a2c809102213b22a1c9cf165914c659184a7164e1aec252452d83f60824457451f837606f4457428d851a147a295c3ff10e622ca28fc8431655147659689cb17f6273a28bc19903121c9228ac9730b9e13ea289c62b0be50ede4b18361876e) (ReplayFast.packedGroup 6 0x260c51d86bd090d274e5568bfd155527462ea842d0b8a2c822d1c5a31659273e2ea88d1139b173c59049cb90821aba4e2c6bf1645168e14e85a28327064c32b49c184b21ad43a049b99d923b7a4dbc15b0445029e0538b3693670ffc130884911ad26c61e683608e471c5407d8722935f2f2c0c349ad88fa2cda4d5cb290ef22e4c1b049a59b2e36aa4d1c9a317ce26a22ddc5bb134926a62e38a6311a5269652188b317c222d24d1c5c714c623424c8c5ff0d09262e5218b229313173c2c5497787fe098441e86ae8c0b181448c49758b5e064c389497384462dcc11441098b7622cc084818692cf28ec4afc841116203f445c495b8b721a2c3264957965628ec4bc894692ab16f452588b089b31364260495192ba16f44a849538d16137a4a8c6070fee191a4a6c6f30e161b1c591494b84660914114415f8dd6057c32b49498d1218043254947965623d448541ef83de2dac0f8494594a2250651a8a2e830b2c8c0bf8b67030924f6144838d06c524ee0b08163068119462fe86510f6524e62d985ac8297052c1234933813e19ea498ca550ed61d6a2c3c587165924a646688d1037a1852492c407080a091a48dc7071223298c512490f8c061a24325490d84c20ffc42588d692172cac389872b107a242635e8260920f1cac0fd85ae920325f44bf825891f720dc3cd48f593b6277413045f98c1617e2479cac1155110360f98b6103e9102e205840c91cb232c463808506bd233e141827a9197069c0d5843c919304843b0441d883e107412348c7834e06ac12e48c58826177e29085188b47168c59645278bbe149c59548c1957e260c55448bf85a20b4c12348bb9312262c12c48af931222a6427879a836b06e40da877c906715dc76f4817965a1504092846e902b3cf47ac48139e7a3d4a1e2cf2d1e020f12408ced71dd520167568ec690033ab476047fb9d123a7a180c3011ce51fe672f8e728d03397c73c46758d0219d23facdbd1ba11fc66de8dd68fdf364c6d347eb9b2636b21d3c3a71b050b2e1658d5e8fcf35146af47e5859635623f0cd451ab11e263708f67102e3d42370c677102e3d5233bc6e10cee204c79746e1902a3cfa33bc677078a204478146778cee201477646778cee200476c467787661fec76143b387661fe475743b3873a1fd4750439d86ca1b847454365860219dc73a430186020d941ce83b31c450c061808e6086cb1b941b287f11bd11b9633687ef1ba519b633687eb1b7d19b633187e71b51198e33187e51b29198e1d387e11b090e9e1cd83a71add0e6e165839b1ab50b2e1bc82cb1a8d01fe134808303a601fa308c76f038a1b92289c9050bf609a43ca86110a2516065818788855b0ab441942f3855a334c179866d19d10de615683790cc63352286c5810a1920862c08820903b207441048a59ebe3dca44ccf611ee1223e7af8f7091133cd47a548879e6a3d22442cef70d0521b67668ee490d73b3c77148699d9a3b8a433cea71d75219673f8e9490c73a0474a48619d023a5a42fc3ad1cd50bfe6ee82fe90bb377c17f48599b6a372a426cd8b1b3d0a961528d7a90870a946bc483399a60de2156c833055a32b2419cca9197d0dce7e28372905b3f0c1b9482b9f8a3f22414cfc31f911a5634a8d62904f1a546b042a58d2a0a946b2435986b2352234ac8250d2e0ebc1d282df0d2a3442412c3591a99208e1ac8d4a86e73f1c1b945039f72140a286cfa90a1920867d3850c8ddb3e94376481f9f461bb22c0cf810b0120767bf85808fb73df43ed481b9ef61f6a3ebcf790fad20667bb87d6902f3cec40ac8131e551a0e7848682879f3c1c1e7466f9e0a154c3378f128aa7154c79048139022204c77f866f1e1d204e2a98f1c90233ba4402ced510033afc3fdceab0ff33a743face870dc339c433bc3011cb90eb671683ac875738a41d543a19c4a0e8233ace2107390c061d986750cee387c1808e348cef19dc72146758cea394217fcdef05fd0dee6f6837a86db37ac1b646819bce0d921d9c7f107661a046f286e11be91a063408e028fe3373c3f7cdbb0fd736943f3cd910fcb36043f0cd6b074f355c1cdc2cb1a850de667382f2859719b416583a707363424672837885970b2c69a466d99a2198e6548cba8567310415943d3987e0aca1b9c3d306e6198c7e9437386e63f6a1e9c3d30cda198c7e8466d86e63f622c0c5811f2a19b47c545818b023e7a3edc7db1f2619b47c447db8b023e723ebc7d71f2219b47c347d78b023e6a341c65d0cde3c5a32ec5531e490f3e1e3866f1e290f1e2a98f22878b0f143378f10878b154c78f43ad875a0f141808e3c878b19dc72543ad8cea39621d5c3ab075a0c0471d43ad8cee39221d5c6751cad0e861d083ab060238e21d5c6771c8d0e8633a8e54873b0e741d083011c6d0e8633b8e44873b19d472942ff85fe0e743708dfc873b1a04705437b879e0dec3708dfa86f71a04704436d878e0db43708df886db1a047034365878a0d943708df686cb1a04702435986b20eb416f8d0d07410d661658d3885e70bcc1d5839d06f6342a179c2cb1a6d0ace1b6865d05e60d9415983590d051b0e3618b268ca7262c35c87930e81190636585d904b2172c32943538256271c15183530c820d52218c277086119fe59088070cfe06c43ac47d3829e1b1a2fcc2690bf217ca143c28715e6))) (q (q (ReplayFast.packedGroup 6 0x2e5436b4b3f917623ea52aca5511be27fa370cae515ce0acc4f382fd0dc122165728884878b2b9c57283c490330f4c40c467785fa2b9c57282b313ce19dc7ac466f95ca19ba411c2fd104519d64f386748743279c1d043ab93ce0eaa42fc9e710bd209e17e8826967b0bf41ac42cb85660bf4165469585fa1a521d9c2b313ce0bf41d98ec086cb0bf44f382b306c90c0615982fd13ce0c021cec2b305fa279c1ce8e9e8fcb0acc17e87e496770acc17e866d1ba10e9e17e82b3074d0e6e17e82b307350de617e82b306f10ab617e82b30559198e17e82b30cc636b259ac2a510992cce1e9881c8a1b0f4c286482187a620823edc3d30fb52cc61e9881a91132b9c444488795ce221a1e7cae5079d1a0e5728ef90d052cbe5738f3092c32b9c799471192c21c4225bc1250ec105663f484b6808305f4020818282ab05540ac8246964b12ac5228510963f18b438485ac963718b43848938962f1b7c6c78d96962b1f043de826096270f9426744b790121c1c3ef42a3854612da507c851141d2c4647e88ff04b10d7e186843d06bd0e7e2e78a6b11990e5e1cb839f166d2c3e15f82c3048d1b5e59483cd0dad2c360a486c696132bfc48d43b5876a2ca2391cea90aee1c8a583cb290ad20f52582c97b11ea1caa581c24f04552c067b68f6f0b563d3c7ab4afd8fee1c5257bcf6313ee3d9257ac2b305fa0e6c2c786f895e31e440eb824f0459122e59483cd09152b8e281881f0a9a2b8a577c87110ea0962576c56d0aca17a2575c873145512464ef849116590f4659482c107a213e627c84ac95c30f94186837c908728ec51742a585fa210c5758d5315d22b841524aeb904e0a92574c1af1a7d2b9e793899b1e510bf66828ae71a0a341c57482fd164d2ba608a8b2295cf2cac3618d0687a73e3c53142b3856616fc1e94ae59dfa258c77d4ae39f960dca570c3590d292b460a78acd89ca1302548c6f91a8119ee59682a109ca11ba098c14d152104a609881290cf514c602785310ea5178e2f18b2c93ef27dc4fa8260935323844d4493d94ca24f412e482f905e211c3cd436986d21dea564cb2b0d7a2aee41b85ae956b0a841f28386952300e43a949b193622ca2485cb2b04c2242c41e8209117103f634580fd0c992a2e34585b912b62a165de864894f31a343478b3894af298c2e786b1125127461f285d507fe27444864a1189ce13024e2cb2b142228ec4b3830693831fdc2de84bc935f0f9453189ce894b2c8c52586bf0949216e34687f30c9d20c63f987fd09890a1e51f82868fa70a0c14d47b194c6173c46641e79166079c45846c9829a2c8a11ccb230de608e232dc2590d621b244e045818ffe1fdc11381411645062637581890f510a6e14d827a86eb00f43a9417382e61d621b4c1e10ef90c1e1ff8261107a22e211dc5370a3108e659187650d760c1c5da872e8467093c4db40799652295c3bc89ab0baa196c03c823b046a08e41198b27164616041ed83e716420da41f383db049e088c0ad815106ea263452c8a4314550dd65968541024e26b4239837503d50da64a68a63139e173c46689290eae1d6c1b481330ece284c3c387a9157a2ae42624787827605942c24355965a15041aa46938eca098231fc7670eb5160603c823516462ca452b836103a2074c1b5c8bf0aa908367b68f6f0a1e3d347ab40b585860afc500408790621e6a03cca5706c2021c11284bf129a298c2888a431652295c3bc85d5010e08a44d5865b0f6225341b08a631642173c49483db11a2233405a8b23044a05243d88b210b9e04cc0a1894d097e298c288820d0eb61d5c4a58a45004e28ec51f88dd06d61f4c2938a13164e1b643098693034218a404f807f048e01e43b1811508690dae292836913a614e42ef43698256151c4e18b2d06ab0a8c4d74133828e04cc2c240878cb62ca452b89ab0ef217541b083db07ce2c840ea8b7f03a2074c1138b27117e009c500826d00f201f404389fb02ba2c8c521827794c61442043ca63139e173c38585550a22238446d88df119a24a43ab875b0be22c8c5228a3b027204ac13b852715861d8c1ad8363022a021c1b4836b03da1f0431f87a484ef04ac1388b2313a624d42a389c30a4a11cc59683550bae26b442d81c704ee16043c3457b9eae3da222bc9ad0a46115a292c5250af51c8e75882f39d8a3b6a156c2ad054e0bca32dcb2b130629e4542823b046a27145938b23158228f432d815f120e1cac0ce82610e462532542ca791656260c52b8361044a12fc53fc70b14fb298c3114a799652295c595836114762dfc0e881d3117e29f45318a7894fb089c11a8a7b9646155253cc70b0a2129de51d88b517661aba4e2c235138a2c9a53ace631ced29ce5108a1b155129b67b189f71ec92996042839106bd06be6b381af1ad12976591825d118e00fc0c249a391c2268a52bc3cd1651270617b89c0949b1b343bd819b0ebd29065968473171a1d4251bcf411ead26be4d684728e4b26bc3924a17905220b24c5cd670ee635a242bc857070d1f4e53e8a7f144a28c43e9898a8b7723842dd4a15932e283a509ca5f09f928465958983108228ec4ba4a0f906a1e6a506c2cf0592091a500c1d103a6091a4ffc8d117ce234a4fec5c511a127ee11a8141044d1556521855493f3359c3b78d6893cf386c1468e1c935b11fc4d644879656) (ReplayFast.packedGroup 6 0x361a635cc091d4915463838a3b15fe260c439855098d325742df864698cf212c4868bb911a530561ff89fe873b1ab41ce442f8c2610bc26247af82221d821cec7a90f5e149c60a40ab92da1ec2053c451014e1d8c055845086cb316c6048ca706ca1fec408839c95c716744108ae293ef266c4c68a1116591246248827113ed2dd62a08b7498cb1ae45f34c638b9e04e449446f7931a1bda3adc5cf14c61d6a3f8c7f106d9010e591804316460444269817c98c328ec4c18a26881b049c2064811902239ba36fcdb10dbd317e59388db11c20ffc3008c5d89be193e3258bb30c9d064e0ce819289bf1bac26f87a8919304444644c5b9afa075c6bf4b179b4636bc58b4c598daa17643a188d298af15b42b28ab098ab2ddc7ad4571948615c2189c7070ded054e59589db0e25052e0a9814a80ff1fd433a407181360c4c03f406b80d601c42064c5390020f12628c84b11a52d861c28b61070d313e6db82011b712bc60a0823515e12bf61028d8f1b72365c57e4b9596520ef45ca8778989b15a41194c4b965215944d84c49994e2c84666869107350de66538378988f36646d58c18988b173c4b688d898872f6c73d4c4190f221ec12c4c3f848e026c1be4c3d965628ec3894c3b86760e1a1bcc379055a1a446674b6b94b625e45154b47964600e45a342b596d610f412e85d705692e661b68dc11ba90dfe1be8b9906fd30ce6198aa698731c8c33743639656044c241844a809b0d6c02683628f9704943e5436d92c20db233ac9610ce90dee4b0837a90bb258442e42ff92c20bfa1b2c96106c90c064b08300873b25841ce4c37941a2e1261ac30d06fa0e041f3837698672f745584c31825611c2617c5d70f5530b6187828f04f530ae4c68a59145d30a61c183810baa0a8c46b4721964e181c3904c27849e088a612c5630465308e151829d05320e7c5964b8b94c62e2a610c78b120e06741304049870e01241be4c1f83ae1e441194c1d92ba16f432349df958623e4555449193be124412e4b15962a2c9a60dc5cf101217c260ccdc31b1e1fba5facb2d0efa2fd43c24c179ed23dac2d58f39102530563b18c13822a2c9a2ffcb270bfe1e543754c118ffe1baa5bacb2d024e2dd2607c15d0af930363c9879504b11a862938521155d1a6e34d86a10ae925866f187ff1bc11a564b0869518172df46ae46958d2a35d25becd671ad22df46a94c099d360c8c74c4c07964e2b043754c058512112a601c62f16411e2e595878b17c61caa5eac1ad03522cda5e7ca2f17aa28922f1cb2d0bc613dc1508ba508e11c865938ac30fee1e4c5e7471f8e3e1c843754bed96520c341f28bec980308d42bf4bff84aa27343ad457f8afe089a5f6cb2905722fb25fcc323099d250e35887568a0b250c282432386462ca25f4c0bd17d12e0e2ec8b8297db0f241df4955906e25525cbcb11172d2fae30186890c992fa636587c8958f2b1c3bf485990b2368c6d74be796562b042d74637861a2ca20a3c649028e191a31ac6350c6e0bda341c68311110e86341888686db0db41d04827904e35d24b0c6951aed22264b08888875b25847a343ab8756279c1d68e6c97cb0eac7344bdb8756399a1e7cef5079d1ffe3ff8b269783032c5e04b9781822e5a59fc0c1167d2c165828b2a82b318bc0ac4a4d949a2cb25a1c3e516511f4e16483150fa529864ae8bda840f29841034a0f8ada2d0a03dc871141d01de03d807706720e1a2c0c7e90b011b263f487ff0fee1b241134a1590f228524e7c3e5139d2536383894c915f240c4574b1b880a0a74467461790f62c6a246cf631eca185c2464b63893a2d8a190c1d306421f1a140c405063a0a7414047e790461f9a5f0c30d15692f7e56d8ab083cf290c0f348b1908228ec4584bdb8c0e2f425e9c5b9116d2f464208acf12312f3e35b86ea97972c9c30387f70cc12f2677983ce978f26642224bc38b9e1d5a5e0cb2b11ea1af43c54aed931a2bb258dc5c916352c7e2e48b1e977f0da41304bb197621ec25dac5fd0f652ec64278a568bbf09544b9423b83aa08ea208c5df118a10441234885910a221a5d7c5ab16592eb61cd83a70b1e06bc6a94bab9db619be5978eef0cdd27c64f88f648d271da43494ba98d222c82580cb0116612e9e287857516592e5e2f088390f3520467418b971d090f1640883c4974716ac7ab8f391e812e862e788d08acf159c5944b9b90e629145174b93965a120c08f8a40972305240a68246971b296c5c5c6b114492bf66d58dc089fb2c8c2de8afc840f203c27e41fd840e07f459b4b8986222e1e29c85c0970b1d4c1234b838b9a1bc42d885ac891b123459b45899ec63d94249858896f336dc58a8db88d832c8c11a817e822b04543608b2296c7121424d8b2d04ba27b45b14b7792c23d125bacb2d09ce11ba4efc48f13be2cb25b8c28916ad2db61c18b8b07012d5e1b18b5706b92dae144825c90af214c42b4781965a1e0c5e7878096d32b0c3754b6384de09825adc8530f352d660e381cb06ed2d565218a30957728ec48546c39656096445d8aba89df2c8c0c08115822a1b0c59540f781ee06dc2774b4f8db63a3231fc8070c7d2d364b1830d077d2d266b38d69038a073412e45db8d12176a036c17d00da05fa052c0a504b91eee04d87ba968f05340be4b4596520f5c4d84b438aca23025a0cb290916)) (q (ReplayFast.packedGroup 6 0x2ca2248cf6309223d9231eceb31d8a17be2bb8eda8b6f17bc21744b59656210451d8acf0b5d12c63fc87fa895b20d45ad43d190a22bd20c6cdb7040a36e203acb2100ea2c8c59386070e42063425984b10c4a2ca41e8844913810f4625884b3031a2ca422480751646290c31e83d0893f21f4606418d92ba0632224c3b7173a12b20d1cad31561063603a8b23094e2ca403a8b23031a2f2c257849f0e1a1d8c0d18b26831b2c9c03a8b230e42063460684b11486181c59185bd183a0f461e88448810f211c04341a3964612cc25881a2873b078412c433790e62d520f0c2650c81068e19b8361079a25420c6c0b91705062e3dc8b3882cb2c8c3b485b7030d01d603a8b28814f354c50c407580ea2cac25a84b1014e15fc3ff81a3144605940c588fd0319062e0c58b20831b1894590418b82ca029c25884b50afe2c9c30387ff00ea2cac55f81a30312127c257839d144618ac31288390bb202cc53b8a6102d60ffa0b2c49f095e029c25884b50afe2c9c30387ff03460e7403a8b2b1446300455f84b30c9e05940c5832311fe0edc1b085d9079227120c5cb2100ea029c0d184b1096a15fc59386070ffe2cac603849f095e0e74600864f03c22afc4c18a7112a6173c0c684b3096229c4504818b0f6a190a0f0c4af093e12cc25a84b1159a2c4c5968b2116562afc4c18953107e054c5038a391466163455941a3814e12c425a857f164e181c3ff807516562afc53881d7183e1e4c3ca8973164209540d186250c5a23f441c85d90b9e2e5c05480b314ee29841ff88bd0285068e05384b103ae25cc12a84b50afe2c9c60f8b210f2a1e4c30387ff180201d45958abf130612cc538864f0d121a2c0f080a71642127c25984b1096a3004593860700ea2cac55f84af159a068c59641e18bb2173c0548261107e078449485d50ae5029e6018ae315fe01d4595898314e22c9c30387e9180e029c47f88fd0d8a29ca053cc13014e2c9a2eec7b1037a1772571c791164d288e59386070d4d28663f28a18895b258c2564a0b8fb62b8a0f0ca2314161c4c10481e111a52c164b889690a95279e28686ed13cd29ce51d8873146128662c78a9112c124ce4b7870e8eeb25741ff89ca8edf2cac06580cd0d7a2c12309cb2b107e054a143c83910a21e6a11ec1e115e906fe3b7877304c1068e4ae8b2b12f228ec420895b0b5e251c3ce8948833336dc6e04075965201d4590418b9432287c5544075815a12d4258819910e612cc0c584b10646133c2ea836112c62c9c3038ac300ea075c257849f14e20e740c482870b9e273c1ff8787101e184a0c5c0ad096a12c40c581998ffe15fa0c5c18b0c2e31f42e7887312ba2c9c561807503ae319c4e98607015a12bc24f84b5096229c41ce86eb050e08f42bf8235138212f42df84ef031a18ac17b8aa903322be4333842f11a106364ae8b270c0e12f42dc818918ba317c41d8af5037e24620c5cc7d10e625745938ac300ea075c63389d30c0e02b4257849f096612d42588a7113ee28445548b2d15f22bcc5698c0116fe27042c0839d0dd612f421785bf15ea13bc151818d0ea60c344678a0080eb2c8463e80ad096a12c41128b270c0e2b0c3ff897304aa1b1c63384af093e29c403a862b0c5a0bdc0c580750c5a02b425a84b1044a2c9c3038ac30ffe25cc12a86c7096629c43c98c1f181a2c442e780a912ba20d450a84bd123221142dc857304c217540a1418b873a1bac4ae89c1050e12f40c585bf09de173c0cc88fd162205b44a141998b9e21cc53989d315521d6c11e8af903461dd42178b3902df25a446840b3861a0f52054c16f02e6182203ac0ad096a12c41128b270c0e2b0c3ff86c7096629c403a818910e6317c0544075815a12d42588225164e181c56187ff12e6095436384b314e21e4c60f87950bb2173c03a8c130c12193c344817307fe02a64e7857280eb02b4258897304aa31f425a8225164e307c3ca87930bb22ec42e78607046e1ffc03a80b30d8e127c4a88c690c2e30240c08b11142a0c340548c7905460ddc5968541186a24cc1c34173833205ca499c5d512652ec62e7896d02722ec263ec4b109660f942b94b1386462c4a63dc7fd0fe62ce263cc98d00f63022633c1d509622e2260bcc6704c1302660686169773144c5904bad84620914115430186021fea4f5c9e513d62ce257ac8d31772235a0c5c2250ffe062c59089c1097a16fc2774ae78b9624e250bc5770789279e63a8c73142d18de5968f4d1eae305a2e8c81f18e50d3e118822c815b300c59387e90f222bfc38387df16422022053c7e90f22127c2578607073a2b0c0c4895d165212cc258834f046e08c411a864f0c8e05942dc8573015a18dc1ed8b0712ee029a1a7c7070fd21e4457f84af093e12cc25a84b10ba207544608763069e0cdc1b0496198b6329c5d647d798b6329c57a46e198b6329c60489610dc11e266048c5b194e25841e982fd15ce2b944f382b30f121f5a33bcc0918b6329c4b086768ff730243fd48679812219a2accc090ab10b2e65382ca876730246538c5b12c20eca180cca718b60c023f2cca70fc92cee6538c5b16750e9e6538c5b074d0e6e653839a855b329c156458f98b6163a331cc5b194e198a59acc5b16690a9662d82a518ef362c6d04c758b3a140a639c59d0a9931c66048ea298df316c6c44c6d98b6) (ReplayFast.packedGroup 6 0x2e443e54d8594861bcc288406593063532013c0a1004e01924a3cb2b12f62b044a34b55814e2d526c1ca63066d0be62dc82f90bcd360657f81589aff22743bb474f9ed23e845054615964213ec307861488f32cb423c8b6f0e9d35f61698a008f3f15a4673479d8f3e1e743274d6f96461b2c52186b6977b2ef46914d6d91c2179a602c7f9180a09726b5cb290ad226c26afc271185d356e0dd81bd11691ade35b84fc9ab32cac20089ad0f552b462008569059a2b4260aca63182925de1ff88730c8625da6abcbb311693556500822282ab1734531849680b7091c0aa805b0349353651d85e496ab354c5918d3f0df22d526a5c83716b531165358c449a930a8c42a83809a8f15845944295965a0a5412e4d459a6602925b4cb69164d350e35f8be6995b3d347a18f570c6e3dbc6564d3d82be064c1304c3b825607aa196c32d187534ee43b85729a73181c4ae89189a6f15041c44d35948a290c0c14a0994122caa699c379104635746048c4696eb2cb414e841716e9180e4ae86029a6305ac3d44d2f8b6e1ea25e9c8e117a52cee6d18b3a93d727ac7b14b4b96962c8a696ce5b096134ae42888fa96932d2459186f89a530e0c2ea88cc8a4b280461344d189a21492693c5570abe2cda692c873148a13246154d23964e2b043d3477f8db21dfa568c4c915a1348609582a308dd334e3ed857b19a63daa14ac5d7052a11e268fc95d0b7a191268ec1270da132d62de81868a670f6465a43eb87d614cc2ae4d1b92f62cb24e0c31d13810e562ac886886070e5409c83029a3325742de85089a2f056c2b484c08af72cb47a7850f0af51dfe3bf8b3893e327c47b1430393ae276418145af959e16ba68ac42716b527964f28f6280f7264c03d4bfb955a2fec5544d0f9b820dea686c3c30b11342e4cd8a2492132f6c48446498b721a2c3244d0386f2340a684c3db172929765508a9b1449006e00d8019003a2972683ce9110cd210e54d88429a0b0f6c3bc4a2f90e6210a1d9c3b3142d22b64568a2e9a071f9c6044c11830a13bc6084d018ffe181c3754cff8ad22ca24e0c2c9138133f64fc898b19d512c673786db096107060e0874c99f725742d9850899f3213c0554cf7945e144438482f698e70c341a2838718e60e02415c82b06e5305e25e85b9182d26264b6898899db21544b6839e99d70ffc60b49238546248c1c343cf9db60f3a674c5db0c9d339e0a78c00927f2f9473d4605927e1812672c3ff1366171c4ff4c6b99c6168467046038c0624fc48c45af84b2240435c85ae95fb31ac416419995fa066266cc2ad0fc1242673d832b9d22330a194c3290656242240ccf431eae3dbc598850d18d620644164b0382822c0a66acf431eae3dbc598850d10560dcc40cc06b10323da47b5850f19a73cdc4094cd19cb62d3a63fc84f142930667658ede8393359c0e48d68969f1a045a746ed9ed21bb257ecda318fe2bf460c4b4d96520f942964ae7969a2ca242ec8750c5a2b9a1d5c85d07550bfe17f83aa90bf217442f4ccb85fe217a415cc75105531ae63a882890cf31ac4334cc998d63ada661cc6b1d69209e4138c6e8d2b1a54637437b9bb60dea660cd7318d905be407816e98532db4614465b981a196a059c0b316510a1e4be828696eb2dd45964c2d8ada0d825f4c0b917d12f060668bc097ff0e442a0830d07ca02541508388967f093c5ff4b1b817a2cfa508c401028a1324508427d84fa30b23e9c4050fa5285647e8a14861f0c3c58d4cbf982612da395c7cb0e5612da658ccb10ce932d62ca8cb4997b04e41ff49eb93d63d9259dcb3b0ce92b8e5718f6293cb27947b24cbb9b821fc2623cda3188d32de456888d0a21194e3678652831736dc6dc85eb031532d662084ad04b124ce40789328b1f163c3f54cb19b1e2cea1a8ca0d06a20c824f3cb311032279a656cb310dd92e7617983ce9697060c5a5818080872c8c11a81490085288e2a082a107ca2e741648bb0938f173c51189c7073d32ae5948ca9861a32961e483bc8ffb2bcc51f87fd0e21327e59182350282169452e4c9d961e0dd264dc5db0c4a1932639c09f0a292bf62c7827515fa2d22421c98310851bb6286881918ea1bb44158c7306e51cae609872a99330f6c59b4c97827e23220b7cad3100e2edc262816f0a9110be593842f10621ea2221c56d0aca110a64aca3b16d5323e596884b047a1e0a641c8510c4924265c882248c43288c641862082cf24240b34c7f9b46370460c8c7f16f11b8e6db8db916f2081410086e2991b0eb47ad4c878222091a642c231045d320e3588c8190a20e7a63fc98b0b1d31f64f18a7898e30a8c1bf4b4f969e31c263cce77172d31a61868377070d08f6104823c98cf0bdc61fc6b10de9307e0e08b36983b37641bd4c099ae231b25dfc1490f952ec61a08c3e973b0a841a0829b187d2e5e7468c7097072b0c3ca8aa886070c0c47a4b558fc2163a589ceb11d892b8e3fc8f64957f163c6cc4ab390122f0a53bc58f0fdd28e618685ed887a17b2035c6ed18e5012603580488c3f1ac430f4a2390fa1764367894294333a346388eb09413210461e41bf9ace35a45a48271037d281e7628baa8bdb0e1c1c182930bd902966ea836c80930e1c02480a493830a6413d484792f2210a3fdca4d177d1fe624d849d04b91c364bc86228c8716e445944f989f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2ca2726c1d517112b463798ad11645392e5968bff165138662b1840909812f365918a4b17992df670c8c0919822df46f84e49913e2bd2722cd8f1c89391e2c78e45814a390e6d18a769c832c8c2698c109c7f15a42804e3d9642333434887e49c7713a45ee429387ca00741498d889c7321dc1de4e3787ca0ae46554e358db2152455741ab8356069c51c493d861a24f223ccb2d09ca11e2719c535159538c670f8b16894b1fdc2524e2f939a0bd2716caef11f5178e2f18b2c9c2b38546048cc116fa33625f4cbe91aba33046fb8d4119b1340e5918d3f0df2340a715cd99157e2a4259acb3505fd38a670e8e1f05fd0b2e5f482ca9c4f3a4c6614cc99d263322433ce9310cd2f967488cc890c32f944304e2597ca39f2711cbdb10c1370e6e1837a814b370c0524827904e366a710c8271b390a9641382a48d2b1a546cd4e1f8d2a367270ec69505491fae3eb87ea9c371f5c3f74d998fae366270cc3790fcd385e1bc88229c2b0ab43f34e138176030c05f8a5b0c3d271e52d89c68d27033434940f981f22cb2701c30d1c051b060a086c0824705140914dfd972237f2704ce09165127764ee8b2c87fb0c441fe4bdf97be2caa6fac9791b1511a605e84689b6b095404f867c895b21e425642f594e20bd2695c0bf1a5525f6438897c872f032c1cb46938d261aec3984d1b9622110a680c56d16512fc66c789a485ff216417f4be790e62c2217fcdf505fd21fe43f8be697d30ab44114be78b962fa22f1c1270bc519066e585411a3505b65908b271a961904594856502da2f0e0a0857c8a8b1ffc6da416d97ce2ca43208aa517e223fc47e8e13029e15942a28b270d62298c5e1816d1a0215fa709caa1153623fc47e8e1190e62e2a707ca59108d2f9e58886168ff72c9c3038b688c832c8c39088ff11fa2c441328b230c822c8207cc4410d9e1d7c07c87fa829713240a584c096e32cac51d8be68dc30e345b846778cee1b847b54e0d80f60962705c5c116551eee59483e509161eec5064b9f816a25ca234c0c309d22e7a085c10b08d12f8e5958ac112f6251c1308be317811dce2de81468923359c6b48d9309221dca5c4cd4717110f661ec86029c13004c006834b87ae0d2a703cd47082a1462279c4f306dd38164318c409c0722fc04187c693af25745e9490d93ae1e6244dc3ff085a29ac2e3890c9117222c44d88d09c0317541de4dff85a20c3a239cb2d023e120c2394dfd94021f2c1234a85950a19322b5cafd0ad620aa1cbc0d11629073e0e7839683c3265c0f04cf98bb233e20f0c2f7133207824fbc14513ee13246fdc983165537e628286289bef354c37c8dee9beb2c5c60e4593947620dc2c94df390f23352632c19b02ea1d720bfc963135500a6014802d02fd25864b087ee82a72cac41e81528b3f2cb42a5859e90c73194595486190c2218c4088e7a988b21546224df186f21f82321c87319c90c1e1ff8643060d1c4e595883d13b61c4a0ccc199014937065e988e10b7237026f7cd5d18111c4e3898b2a88573d8c2d5842b165537b60ea8b028b0f05c40cd85869bd72bfc189c98d062537a61228253166d29be2e7897114de125a6f3c1cf0eda2c8a0f3c5bd03cd37966d18cb09bbf19bc6e2c07f1bbd36be6d78dc4996b290c65a4de3900e203c59c446f8dce11ba63cce6f00bf1b6c63c4047808e017c1c14de194c62f0a1f0c3e107162d826c4c30d1b112b9e1668ae686070c0c59049dd93ba1b3428e4ddf969e1c8a6e5c5470a722aba02ac055035606925e6cdcb16451cb662080648e271c4c5e6872c94730f9451c4ddd95722b544e94ddb884e0964428879b11222bd26ecc6010c9d37565258dd38d7e13f21fec52107f9374629385211b29373e14189c095cf0f945734dcb8b7a1c526e4c5b31161371e6b48d671b6e36e40c687c10c212aee55d8b2a8d830974463803f0d8137065f188b289d706342754d1d965a135c23e8478978b17545ca43fd8a6a0ff20a1cb210b9e050a4c7c09b1a3925464a887f70c0e2f1468f44a5964616f425244eb96f209bc627825c87e3170c3b483f087d7094c27583ea895b263c2564dbf931a296c5164dbd829a30026ddc9831b651c9659186f30d261c926dacb271586181c3d44acb852e0e341c0435f879a0d7a524c8bf16891c463008b270d5a16dc5658a490e2136ce5608d9482470b4c16888bf024636c268bc2c11a2d060e5ea818297bf292c5ef4db1848e102c3d749fd91c227f26d6cb2b0d7e28f448341f384aa07ca363cb910d8d36a64c68d4394b228925efcd4316552f7656d8bdf17ba2a9a6d3c66f0bdd369634d89ea9b4315045d84d578b9e29ac220465191fe194245ccd571171367e151885516c12d565918113034e2d2a2fbc5f70c161a124b0c37916a91f5e3eb896116450bd62ea82f5092d36066a385c09a8b1ffc3f48224904f209c6b3869516f72cf46a08d3f16f635a2602cc05165534561d38d44821304245914b9f81823452194cb9f0651352e3c88d809a57030c6b7497d92fa34aa66ac97d1a9532b666a8cac895b23dc256441f883e076425b4d95955e2fcc554407b91fa01ea64ccabd0ff90eee4b183ba98d332646344d93803a00645a44d918042007c5a44d8d913e396a4a0ca4f1281362e52c8a728b4b2cb42a085a49b1310f45b04d8785920b3c50082c9141a) (ReplayFast.packedGroup 6 0x8d400d85d7079a0c342a08f21133616942d1871911c93c860a0823500360f346e8893d174e2d5238cc0391bf91c5e561887306d62bc43038c99085e2bd459045ff8e321c5c2ff86ca9e3f345c127836b13f734044fd474f90da1d3a78ec443144a23fc47e86b09e373ce475b4f198ad22842021c043161d3c46289861705ed3ade75e85771d6d3c3e219893c936725b44d94ec3927e3b0a781ce6f1cb6310c74b8ee486d70dac5944f019eea3a9a774cf411eda15ec2868d7d8fb60dcc2b54d6b9eea3ae265acb230fee32d21b5c36b131a0c3468b8c4d94f631346b58b751af90dae68b827784ee01c443983cd1646298c78084f91dd20daa780c5690ada2f3a579caf30efd3bfe14b82b49dfb0c345324efb95b2081a778cf6d1e8214347ab8afd1ed21f6c1b94eed948631042f24eeb983a24244dc4ee983a2309a772ce631dc733247498e9e9dc3323475c4eb790d23ada13bc8731646290c0ae815b04ed3a9e72d8ebd1d2e398c5f288671d261e2475348998ba2226276ec37310553b367668ed98aca2ca2766cd171d9a37b659182351bd93b5e2ea86d69033229440c46ed98aa3db4598886b175622147a083ad1eae1bb233bca5b0ae101ae33b806a9dab1bcc64a4ecf8fd62e62766cd17184b075461285549d933dd459845bb90e616ea763c2a30f612f9636d8be49d871b6c6834eb7910a3ada760c57710d63064753c3a11d4d3a8e2e88ea2913322644154ebf90d6306474f4ebb9c2a2ba41654eb9914a387263acf41075a208410685d118e933064428909111e26e42e88bc918aa330275bc9b91d4d3ad61b98afc9d5f2294436850f1e993ab67a088209d5739bc36d88649d4f223c5e48ea58ba23154751c82b1eda226274fc88517923a1e4478c551c3b1744660cf6d18eb2bf444ccb3106e5204e4098f6a875b0eb444c4b33875a3d72436cb77113120865bb8f5c8f133b24436466f9c3a2162152c2a510b117467d08b328a1b3e8441043739f421742035c789104e2cf46ae8df11982365c36f8c1d18860cac7648edf17922ddc7ad8dab1732398c73b8b971d623b1476d866f1e823d5c7b787db00d60a9442c885f1c4615644348885114a14341b98c751f950dce1b9882d1a01115e74f8b2a86070c0c59040b7816e115a716c9ff1d0d34a65b68d28993b003464e4693818238b2068c0d10d251b063608b228a77138c29d4ae795ce2ca26c1c6f31b050a4e01082928cc73664331483190622c82351c6a316411fae3f58d9996fa366268bcd4b164132d665a8b2292eb10042738d169217296457542cb85963022178c97512150bb617882ed07793a5e72d8e96936727f44d9455d91c21572750c96d092d3a7e47085b70aba18043564da58d721e9a456c1d1080e325a34dcda50d3a1a6a2aecb2b11ea22b41ff453b8a76157268bc4c71a2d3a3e37c8e8e9d3b273c1de4e9b854a216474ccd8f104d242672d8e6f0db6242274bce6318f1211646d884511a5059e5958acf0c2623d40b34e9592fa0962749cebd1d2507be04a804703dd3a4e41988111d91332675e857710d120465f28811199127ce5cd8b5493e327c44f98b3886072c141814e8f8736391a675cdb71b723a0c3e08cea98a30ffc62882609d1b39bc745c93f1d013a2604a839116d9100e2b284029a5335246944e87885a234c2ea8c709d0b02d427c405f9cca017a180c6db0601239659188e503093a0e6dc83971b6d3a0636d832a9ceb0a8c61a46819cb633443408cc88c7b18f43374a339d5215dc629490d949e28cc48645298a52146269ec3db07ce2cda483c78b120e34f2201c4031ce9277e56d89de9cff2b0c47c891895cf0f94573468f8d1e1a3471a4ae7859a15ca215cae7165110a67b1842b15c610a40264e7d84d628323dacda30f6939e655f8dc28f471edc3d14e75862e148411d4e73972e3322735c95911ba22ca2d7cb2b108216ba6e1cda31b5639ac6e14e279cc6389a3dacabf0f6939c655f858e9cdb2cb42a085e29c4f38947134e6b9b1e29da5e6cb230d7e2f32456c6bd0f15223644688ac97c7032c06680d117c522be43888ae9c17266c38584bb14492e9e52284c90bc91f966a98be90fca38aa418cbe90d47354c6668cb90d221f94733469b8d362e9c35189ea8f6b36ac72241cf9ace35a40e481cf169105965918a4302c91eb61888d808ee722fc50845918ee616420dbcd4716422ca441881b703ba077c45f87b51cd506de5358b21132621446a38e0b15362a240d981b7152a2a9419187ad15ea17045938bc116562f7c1ff8b230e2218040a787bf1a8a1ab2705cb291a8e0c7c4be8e0a906314d44184e6b90fa3202418c83113bb393459548319642214453589dd132625f44388a6f15362a545528af50f020ffc4ec8711964e20c43884e699c362ea2457c837115d399e5908ccd0d2238aa4f9cf6313e63d9231ecebd0c79219e683881110cd398659684831cc137de5be8df71a81398608f84709c6f38dc5944be99aa62fa2713c32b1c4e20464088e769cbf2ca472ec2cd07ca39662b485729caf095440482229cab14e418f83829ca32cb41508e4f080211e472585d716422ca42b485410cf604ac2f18ad114c6378455982551ca612ac21f89c11ca23552729cb2d09ca10047278b290ad213047278b2907ca24ec2b484ce9ca3058c2984e4f859a)) (q (ReplayFast.packedGroup 6 0x2c841ff851b8b9e298c4698ba1139e0a8c1968bc489b30f0c68244ad90e615945968c0f1b51102646d83ff0bb637621eec5b90b890e765918d2b07390f666c7858e86a33af42bb8b9c866721cc707417590822b3c35c86bd07b2098203ac075164605d459382f192a22c8203acb2905e20d440ba8b270aca12b42648409029e0b3426c807507ba0ccc28d44ad9642144c256860388062cb2178c35102ea2c9c0b68b210a260bc22d7cd4509790bc65958841130628ec70282f086a32ca418f8565164e05d42d78b2b0a7223145a68351135516be0b68b430a7225743038bd106220e4c5b082a1165a25ec2d787ad0d8116be0b68b4312ba181c1888bd107262d841508b2d0a722db404f8b2112462f8c4bd884112ba181c51d8a1516e2218c38986251936176c2d9879d176a16ba178c95d16562b3c4208a3b12ce261c30182f080eb053c26480751c31228e3ff822487d736ac0cc417582ea2ca21eec14f07d60b3418b856107ba0d841e586ed9bd2321459b4529981a1a9c312451b8a3614a20bac1750d97158457345e796461b2c6ea4175965205d45918a430aca179c5938175094b2c8c25245e796560ff41e78b2c8afb2c8c3fb86f317990f3e4398c2a82eb2ca40ba857706223af47a88dcd1eea3aa472d8cb91c2e159438b8b2b1e720ff45968f4d14b6263437a870b0de635045be8e1f0cde332c29c8e8905262eb45908ccd16921a446cc857d0dbe354c4b9857f183a345412982371b1e388c7318e27167615644dc8cd11d623b141e78ee713563434376417596523d4c5958b270aca32642018b2d15b6263437b8a5b0e161c0c38484e91642144c49986b1188233dc2348853105e229c44888a30f021df40ba8f250e861ccc2f38d451eab098430084bc9ea7318459387030e5a2ee26eacdd516453d4659487071ea231864398c609ea32cac2018b2d131a296437a4f4b96aa3cda6d3c8051b4d3d262bb8c189e8f15dc435498792ba26144c382591b9331046e44f4596421a446668cb91b2e3aec418490b9486242a792c5db13d231f2778cc551de131f663e85da9dc7399402f8ee29adb3c9428789d093af0f94506857293a33ce44e88b2a92b700ec0c2491792ba275c48b895a8b8b1a2c2e24d09878634222e2c5c51ad93cfe74b8c389e7b15dc4358f248fd734fc65c86910fd632ec6d18e1a9e770b3472c4aed9a022bb2798ce8b1e613cd634a866e9e67258403f4899914a083444c4f319cc626e473b8bc9172e2c4c7944f2f90223ada55bc6170a65068e55b81a29e5b31046c244ad895a067a4b0ccb912c13cae6a98cb91a8237c477f4e1d99722c846668e1c9e5321ac5d588851ba138f665c8e3c9e4b3ce45958f4d1792315434188a50ba22bf41b98b31041a3d046d34f1f96520f942b988770ae13c765cc8e269e37185c50a825894af04e452b4eff94ee2a4473449619642333434889609dfb017c7584ee99d7a3a4c3c48e9e9c1b2c84130860f0bbe13ea29dca6b088238321f3c3e70a7537467a08dd08e371c6c2884b019e822ccc64f85d115fa2c041b94ee1850237f2766cf4f1d3d271643989c49d472cac79c850f1dd134664208a4b1a3139a665c8e68995b26e45e4868310020f147628bab19593876348836499a73d3c4528f571ede14344158cd306e532b67a18b331afa143c2d58f371e9e327c6564df794ee2a4470d48199e862ccc40c85ab075a38726e8cb331afb0eb4751481990322cb26a6cb2d1e9e123477043019cde0c02631cc631641327e43688a50b563d3a40ccf4f10312f3e344864e975f14347b48d7c96ab143c5d74aed9dce3a7a4e8c86b1756221463a493d8aee3afa489ce171bed0d7e7548eab06bd1f3677f825c86d7388458b40d781ae2cac78f8d1706d61e9e594879f0e2f260c360c8731a99035e06b8b288c333dd44238f1a86bf3a342ac8eb6833f1ac437b40d78e2e067c06b828f879a3bf20cfc36b15e21c5c4c6819f1a2e05046008f1f04fb29643cf88731e39035e1b58ecd15e2263468b814118022bb456b89df1e3e2b0c6e5809514b21e7c43986f5185628fc221832304e2244c1c88d29070630a406b89d10b6e346c35a8618833f0dac38b8f1f1a4a29644c68d170307093c11a8141045a30042af85570f3e2bc41e6887318562f3c00d8b550d820d7c49e82eb0a4e148c6e886a1128a28fc0cf8a01051e09f46c4843307b6060a13ec28f04fa0ec46c4419f846a050401c8b47030a304c5ea86eb0f4e09e40cf85488e2f39b44398717165a150418687cd012a2c844f9c39107020e0c15185d50f611f3659685411a2e093c1b58235028208b43cf8f1f13e62b0c2ff89f310e6345c1b581410f3e30045788f1f0dc3110c47f88fd171517fe4cd89970b4a298c46386e10bfe1f32370c01b0dc206124f9c3cd061a1c5c59685411a2e093c1b58235028208b40e9879f18023c7c0d4899b0b4a3c94472c01b11ca1b862eb80390b4628020d4c3cd061a2cb42a0855f0aae08d40a0846513e6249401c88e5030a0a5c37081a9035a148c63449f394c627cc64f471786d63b34578871716423c9e4b68873061a0f345328ac311f2274c49a87b08e2f21cc766836b15e23c7c68b824f046a050411681d30e2e3c961b58d171e47050460084648e2f3c8456188f913a62b5449a8ad914c61c5a790cb2d0282) (ReplayFast.packedGroup 6 0x3d345908691199a3dd479b8cb91daa35046248dcd1cb6385c1658e1f0cde332c6cc86df183a388c7738da30f6a398c71288671dca334403f8d8f1bed01265d682a10a822b8404f830d156a0e4c1c783e107ca2c84137868b0b8628e433e8db5100e07cc27980490456080411b8c690dce09fc2388b390a96152456343d19d5230e46c788191c3a314a194c24f08190be6594823f1cfa133a11fc5b91516164c312421396561c5a0e6cb2b096a1ae458840f99b922c42035c0f915fe01aa07cc0f900d62a745418b27042601ac59480f9151e2a5c54e8a83164e2c840bd823f02821c2c2018b2d14b6073211fcb2700d6159c5418a9d152e03e45948b2102f62a3c2018b2d184e296c366877b0336173c72b875884272c8c3fb85bd0d76290c28b8656839b1b343318a4c82f703340658b2b0d7a28ec610869281f305ec5c480f882f701ac07c8b2702f607165958a211ba905ee07c8e4d16520714035856702f603e450f879c838b397407c417b965603e40358567029e2c9c72f8b29143e288454e8a831a8a22f432986b9165a057c2c741099646290c3fb810909a103e6593806b152e2ca41e880f902f634ac5918b210a2631042018b2d0ced05ee59584a481f30f44035856712be2c9c0358a9b07a2159c5948b210a2608fc0a08617083e2be42018b2d10ba296c2908b7306521c2c64c8a8f152e2a744b9817f04aa0be412c86cf07e603e43bd875f182609c430086890c1e084c4398511164a07140bd85bf097a1fcc3d08df8838b07340e28c0485f32cb452d870b0c8908fe035856716522c845938a97151e107c30b8bad07a2144c3488ccd1dce2be464c8f75153a2a6c5418dcd1cb632e470b89731a8a309c1128e5704a6354c48986a31b1e08dc71e8e1f166a2c5c0da8c1d1cc6388c712886708060c5c596817f1356296c1e1858910ba3ce411f8b2d14b63d3472d8e631642185c3488ccd1972287438186f30d6214cc6a0882f10a63aa42ed8da30efa389c39987431e8e35a44428cb1111e33447588f49179231547b689e71ed23d5c7a08da71c3a36dc6dc85eb16f21ee417c423f847e2cb452d864590f22d6c2888891188908fe30f82590d9e03e43bd875f0c021a244a482130c8a1ea433287b7047e05ac4398b391afe144220fc06b0ace0f4420f895f90e61e7242ecdf30d62257a20fcb2b00d6159c20f870b02922ca41f28317147621cc4d58b4d16d62834596832101360a8442e441f965601ac54b83d1164e2c842898617083e29f24afc65304b1107e59483e5062e2cac51d8a9b1506159c50e87030d621b0c66a8b1b18262cb4151841f13562d3450688c58642026c42ec33d1a6d0f460358b29152e2c9c2be806b16520c7c29c8af9151e2a5c54e8a9b1506159c5938b2112be231443983d102821c2c0a6885d14c62bac2018411165a09a46ed897304aa355a1e8c87316420c7c64c8c2714c6173c2018b2d191e351472b8e1312ce03143008c5d0f5218942db83d092bf01ac54b8b2b14fe2c9c595806b0ace2a5c53e87031a8a22f22becb230afa2cac2018b2d0de6242a462cb2907ca0c7c29c88c513562d34506832101360cf472a48bd80d6159c5948b210b9e21cc51d831f153a2a6c5418b2712be1804344864f0c4a395c41b8b1b0f5222e445e878692bf21cc51d8b2912ee0ffc4b189af0ef122c63588a7c8bcf2c8c5958bdf106e179a3d6c601179d198e5db8c650ef513462de87f703ce3d52256c07f1b8e32c20bacb2b14762b3c0ba4209879608dc26841b59c8e1be46e38d411d9d05d64ae88411162257c25a8a09117216cc104817480d72ca4593806b0f220564590406b80d601d65918b2708ba12944ee406b80d62cb45938539036a2f8c3d680751cde1b6c6e68e5b1972385c5908691199a06d44fc82cb1c3e19bc665886500d62cb406680cb0aea3a0c4c48f4d0aca3dd422e8333095a350479c8d530d46198c68a86df1dce343c7318e971886219c7498cc907422f244478c551eda279c7b48f571e8218f40dbcde51a5906d6439806b165a2c9c03a81b5063e159429c85c1165625ec0db814f16562c842e78a6b1bea28ec38186b10e2618942fd85db0c9e1ffc11682551b6a19f4716860b07fd14a6327862d0a5106d65968b21063e29ac2b286f7079e32644398617131a1c2c3818d4512ce1804344864f0c5618946ed8851154a2a5454481b514de34bc62c496790e6173c535889b18a20eec4d48c830c9101ae593806b094a24ce2018b2a914f144c43986170156213c32d406b914e0c7c590806b0a6e15945938e070b82149c5318b2b0d7a03340658a3b130629cc30b870318422b243618c0d0bf6348a453c8730aca24ca349cb2b177a241a28dccb91d623acc7548d2d1a3201fc6a08e1a80d701d40358873114d01ae4398da300ea1594499858f00ea15945938b211b1e3d146d58dcd019e03145bc8b991d2e1a24300831f0a6e170479b8b2b1c0e15dc0a78ebd0b9e1a4466686db1cde396c65c8c271a8a395c28d8d5312c2193c03f862d0c5634b477388bb0c7a3d043608aa50f26303441b81b70d262f7c7a782a3117a350463984fb1d52027c0358e33037d24ce032892387fa2caa453c5650f391c4606287108f3b2c844b685cf182a268c388c0cf1c191b063008b210d5a1e1c3df89710e21163e18f85371c0e))) (q (q (ReplayFast.packedGroup 6 0x35046e68e5b1972385c5be8e1f0cde332c5908691199a366436f8c1d1c4631240358af90c2e21cc64c85cf094a01245318ac116aa309c6a28e571aa6363c0da8e631c4a219c6648da312c212b45a78e9317921a0c17c8c0d153220dc4be8b1b0d5e3d3c4618eb91a5a18f464642f9947605cc4bb860102be1ab44d385b70d5d05ce35e81730cad05760ae8c268247048c78c422b8fa637f20f9c2cf05920f9415087cb1b41067661c8d4c80932cac594804907a105d66f4834e8273144c30b885d120605d42744049809204e459584a51642144c4c1819d12bd04e6573813882eb1ac4329413996560124590851300ef260c45788b080932cac5948b21009201dc09c8b2d0b9e01ac4c18be30456053c52c8a3b0b563d3443986db1cde15dc1868c991d7a1a446668ee715823cdc6e68e5b1972385c1198d451cae054c6a989130d46363c70980c50f5a38f470f86df166a06d43128ceb1b4630744328e631d2e20dc640807b12fa146c62188671d2630e445c897106a221a41d08f41191a115c7ab8f6d15321d3a09ccb2b130628ec5908ac10272032c06686bd033a30843ca8692827301dc5958b29094a053c0248a631642173c30b887313060c3451d8c99158208cc6a28e5702a604e430086890f5a3d3c294862b1c2620dc640897d0d862f7c61e85d507762fe44df8b05097a12a43ac85bf0ee213ba09cc06b16522cac0248077094a053c6d18bad0db639bc2bb830d1d7a2c843488ccd1dce3cdc6e68e5b1972385c1198973044a354c48986a304a6363c11b8e3d06d638a40da8c1d10ca398c74b8c4310ce3a4c43483a11792315464f8153018a033c5bc851b1d8a2eac7a08f571ede143457e83730fb604e47b4415394c621cc51d83ff12ee0eec5d0413989b2123203bcf75009221cc36d8e6f00d62cac4c185771d7a2c843488ccd1dce3cdc6e68e5b1972385c53e855500ca1c2c3818d4116fa366470f86df0cde217c60e88651886341c434807717c629b42438f4f1d52330203bcee71e6e3af40358b2b130615dc02486db1cde396c65c8e1716fa387c3378b210d2233346cc86df10be21946e68c1d1886341c43488851892129409c404996520c341f28049059a133a024c06b03e62cac2528b2907ca0c340ba854105422b8404d8049029a05245c88a0d00ee288a024c2a116522cac4c1854115c2026c5908617094a0f941868a3b02ea2b045d6841f14b6054c5f185db009218ac2678d3b05f233dc5068c0d15321cac4de8b1a85f32cac4c18a3b16522c840ba8ac102fe35142b982f9141a32fc483404996562b042528bad083e2c841df82a116521504570809b013e12941f2830d19322c8413785c305f228e433e8959023e203c02443bf92ae228c3d641f390e62cac4c181f280ef01dc1df441f96562ca4150854115c22f841c7830d07c212940ba8b29135625cc1e581e908dd103675e8f3716562f8c53684871e9e0f664478c391de105760ae81411ba905d65948b2b02ea0f462b683298ad21c5a0cecb2b158228ec30b8ac90cb505d60ba8b2b13362b0435e878b164206740658a3b0c2e2b246068692860706bc1ec417593362c84115817512be0ca20bac1750972128c25784bb13360c0c194cae702e90c0e5958b291642173c5318873061a08ac51d8ac104460edc1b08d450ae6395c12989771b820f2c1e185d5135e1454300868909a21ec43c3809f097a14a41518609087216fc449885118261bb40c08c3d165a122421d8541186108ae5958ac11646179c3fb8dad0bf618ac6744175933608ac59085130bce257c0ba8b29061a05fa0bacb2902ea0f9469d417580d62cac1158b210a26185c1e88f4f165a3cdc4cd81751d52373465c8e170606244c7148e5b1aa60dac60e8e230ab238f42f38da30d4636ac0cc8e271cc61a446668f75065203142cd84d11a8225cc12282531dce2ca46e6830d13560f2c1e1848d1d7e363c7588df7095a33421e8c85d192a1c0c2744329965628ec4bb43038bce0b2e127897284573dd4035899b1dce3cdc5958dcd1cb632e470b8ebd0aee084c2528b21199a1a44115806b13360c0c7ba887316520a4c150854115c2026c04f830d156a3af40bf8dcd1cb632e470b8b2b16523334590869100d6266c5ff8b490596387c3378ccb07260f942bb830d1dce2b0479b8da31c62307471182f91576134406786010d123504275862918922c543da8e631c4a219c43488850652354c6588681169e26e45e4857716520c347738dcd13560cfc1e8430390e607ca115ce6f0db629f42aa870b0e0635045be8c491b32387c36f866f10be30744328c431a0e21a4442813982722574754890913722f246d18dab03323a5c61c8b0082731b6c7378e5b1972385c5be8e1f0cde2cac5908691199a366436f885f10ca373460e8c431a0e173c30b806b15f215dc51d8c991dce2b0479b823f12ee033c300868916f2368c6d58b990272396c6e68cb90d2236646d58b991cc639bc70b8b7d1c3e1b7c60e8c431d2e3a4c5e48f371d7a1b6c337885f10ca341c434888510e601ac57c8b2b147632643128d45184e20dc6a988b91b1e16dc28d86ad1d8a2a645d5897d10323d3c1d984911e0504e64a487ff0fe608ac12a867d0272182c4b4825913e220dc7818c3d06063d3a0f9cb2905262cac51d8b2d0e2613ac25281bf0b56) (ReplayFast.packedGroup 6 0x62c36d8e6f1b9a396c65c8e171a06387c3378ccb10ca1fdc11c857702ca34ac69f83bb1d7a298c09c8f391dce012434885cf12a204247548963061a156466688691b32221436f8c1d121226e45e4822518a21eb43128bc51901089679c8ee700d63d3c62a814918723a5c6c787ea836f2c841dd8ebd048a298c439806b19321b6c73781391e723b9c0248dcd1cb632e470b86910b9e06dc666869107760124264814f1d7a091453188730db639bc09c8f391dce37340358e5b1972385c28784010466354c48986a31c7a387c36f866f10be30744328c431a0e0efc2bb8869110a089472b8d451b1e06d47318e971d262f2443683c50b9e298c3038ac3015210aa1e2cea918723d04599820d0a1a2bf41b987db1ed220541e288011a5a10ec59d8d410de60fc46d18ceb1e650efe12286db1cde396c65c8e1700922ca41dd82331226387c33786a30dbe217c4328dcd183a310c6838d531c7a053c6668bad0d22132475e81391e723b9c0358f4f041215dc1868869110a25cc11282531b1e06d47318e971d262f2462a8149187218f44a88d2d1a822cec6b381691a1235620dbcb2d1e9a08cc6a989130d4638f470f86df0cde217c60e88651886341c2bb8869110a06dc30b807b181a2b0c30385cf029e298c72b8d4503120efa0dbcea9036e24242de86f90de6290c6c189b90f6a18fc7358af917923a5c4f583d8836f3aa42bb8ccd1d7a298c4398f391dce373472d8d410872398c74b8e93179231544528c391e8208347ab850d15fa0dcc3ed8f6910263d8c7b283c5093608f440081bf036d10ee53188731ace364c67e81691abd0eee59082450db639bc6e68e5b1972385c03585551a822df470f866f199621945918f751d7a298c43981391e723b9c024869107763d346668d990dbe30746218d070596354c21c8e631d2e3c0c74988111ec63d9479e849b047a3b140df8eb3036d0eee34882450db639bc6e68e5b1972385c03585551a822df470f866f199621945918f751d7a04e477380490a1e33346cc86df183a310c683857707763d3c1658d530872398c74b8e9310222f244e88ec51d623acc7548d2d085627e46f243bb848a32e403585551a821a446668c490092143c09c8f39077510e66a08d99164634546e384318dba2e62215c2cb0b9e185c53183bf0bbd107e6c98d911b110efe03d8c0d10e6384c30f8b110c4a17dc48b8c5087771b6c7378dcd1cb6385c2aa8d4116fa387c3378ccb10ca366436f8c1d1886341c5918f751dce3c0c6c781b4848b091459187f7077634ac3798239077e2c842898c41085604221dfca7b048b2b9c1dd8b210a261a446668dcd1cb632e470b8f75083e2cb47a683bf1a822df46248d991c3e19bc21886df19961e4c60e8ab71b46388c7548dab0ab206647318e27048910c659083bb0a26107c59683bf1a8210c21dfca5b077d10c61dd841f165a01ac4ef8ea91b9a32e470b8b7d1c52396c7188c1d1c4615646248da316421a446668d991b5606647138e631e9a3dd4122c2cb1aa62ca418683e519723124024820916421a4466681391e723b9c6e6806b1cb625cc3bc8253048a0f0c2c4893d1b1e3ac477f84ad169d107e024819c877f111c79643bb87762c8c72f855487772ca41f283bb1e763dd21ddcae7009206745968a5b1b9a396c65c8e170596244c70f866f19962ca435186df183a388c6a98e3d1b4636ac0cc8e631c4a219c1868049041201ac0ce8f4d16421a4466683e502723ce477389730ef23c7c1298245078635042c48ee51b1e33444b084ac833b2efc0ce43b399a201fc2aa8f2a869f2cb47a7850f1d4d05765968f4f0a1e3ada0a4cb2d1e9e143c4478ea282732ca4035815d02722b0468085691b2a1e541944139894a0574590834f02ba2c8409c8b2d094a0ecc0a4819c876705740248b2102722cb425287cb03390d3e453895e86532b046ca87930e590676594830d07ca0a844eb88c513550576594815d02ff3404194415d82ba25745948049094a08244b18b210b9e21cc5d98b1f14c60c345608ee7076e05fc4b98779077609541278515135e0f6c3d88583013e236c15184391bd206740a784b91a8a02a468e81531902182c30f419d9d7a15dc7548dcd1972385c2528973049e244c70f8ccd10621b7c60e8909137239bc36d8e5b0cde217c43285591e8e2f243418d531c7a2c8443987b1048a094c12a85cf14c61a440358ac11eea29f438587031a8a363c05481b50c4e3a5c428819c82e71c0c329415d9b9a32e41a7815d1226354c590836b183a38f42528ccd1062368c6d581991cb6385c7148e231cc638944338cc910e6370430b8a3b1932053c2e786910092298c7738ae71a8a395c74b8d8f1d2625845e4868302e6303441b8955108a1abc6a08b7911be23742568d2d0c7a0efc0358ae716522c842e784a50092298c4398617181a21146c7814f044a08dc72b8d53175a13243488ccd0db6396c65c84010a821f2c20f84b3117e0ecc5108a991bc225f46908b1a87671504594830d1cde173c75e8ee71b9a0c8404d8acb037e0ecc7a18b3319a63204694833d1789107e59485730982145426b8e2f013e39d21dfcb2d10a225f45378a931532167c5fa8a310d1a1ccc218417390e628ec64c8b210b9e2b040b982f912ee2be44b886c117410d3e5318ee71eea29f42aa8a2f0e16)) (q (ReplayFast.packedGroup 6 0x2ca4149821b042a13dc093854105422ffc02a8ae104ba078c09e821282173d342778245009212d40e981d11cbe2e0459080f7965228341f284951a021bdc39c87450e061bcc4c68a5b0c2e2c9c64c821b041e075c51d8ac100ca23cc557864110f203dc0858ad315ae06ac0c285bf0a3e2a1464d8c7d0d1e1af448688831369091679c8ebd0aee3aa472d8cb91c2e3cd46658e230ab221a44428da3164e0fac2048e631c4e121c75b8bc9092631540fe889900fe09147a044ef931a2c9c72d8b2b1e6e28ec2d5823f1d6e13863898b791e39137659184a514861bcc5958dbf1cd9136625a84bb9a02397c7368212808b01144ad44b596520124257c1d303a2275a254c20907ca0c340e881d3141a2dfc3e9822b0a822ffc1508b910a62128e1bf8ab50bda13cc1f085d703ca078c1c781130e9a070c60f448d99722df46248e6689133cdc5958af7128e3b32243cebd0aee26e2237cb591b11102665c8b21199a1a4470d43d99d7a28ca181cf571ede14342b583730fb6204c50b4049809202b211ccda31b56343c6e38dc280930124593423397921a0c0dbcc8d1d7234046be413997323cfa084ccb9046501260848999132e06dc09c810900920f6209ccb2100d72c8c3fb8239148616f44398a630c4a1eb420481390e4901260248109131a2cb45df8873132e2664594806b1a821fdc2de86f3148615540688b210c4a07842c8840904d2258c4d7830d117e0ef2035c1b70db639bc6e68e5b1972385c5be8e1f0cde332c432804900d604244c68b2d177e21cc5318f4f13063ce44cb899917fa3b9c5948b211892399c30b86250b9e1b7c17b8c1d04d2310c237850f1dce2ca46e681af0606048c7228f0088df11bc7ba85691436053c45f85731a8a395c2ea87ad125111be36d8e6f1cb632e470b8b7d1c3e19bc66588651892399c36f8c1d18862c8434883eb069d06de08481b707b33c445904233836a2ea20dbc109131a01247288a7b131a2cb45948233033904e66ad8af482133b9c59480491b9a01ac72d8cb91c2e04e479c81091a0215a47ba8c99036e39bc36d846510e6298c4a28b231a821bd45be87030e12387c3378ccb10ca0f641e284e9165a3d3c7188c330a1e307456c8ad5188631ac68383f1199e0e6c6cc8d8f036a398c74b88111d8210e67588ea91a3631fc60643d996420f64594806b021215a468081b714c61bd438187090aee3af436d8e6f1b9a396c65c8e1708ca35045be8e1f0cde332c43288730bca2c8c7ba81391e723b9c0248691077630746218d0710d222146d1843908af2c445c18dda88733aa448489b9179210e46e68cb91c2e2df470f866f199621946218d071d7a3b9c222c50f1e620faa21ccf4d1d6e31547b18f651132126c11e8f4109d630e4215ce9717e22e621f8ca6310e6144c055884f187d0fae6d18cb916fa33346248d9907d50f660358109036e04e479c804916422ca42b48d0114c61bd438187090db639bc6e68e5b1972385c2328d4116fa387c3378ccb10ca21cc7ba8ee70d22173c1dd8c1d1886341c1a7815d12123aa44ae8d1b181a368c41a884517a62de45cc8ccd1b3236aa1ddce1716fa38c20dbcb29021215a468081b707b20eec59043d9964634ac7768bb8878b1bdc38187091c750b9e17387cc877706dc59481090ad201ac680861707760efe37b87031c750eee03581091a022ca42b481b7009204e479c8ee71b9a39b4196c32d1d5232e470b89131c52396c6a9836b183a388c2ac8b2d0a1e3d3c6d185131eea33344188e3d1b5606647318e271d823ac45a78a630dea30fc1dd890315aa30ca1ddcccd0c2e368c2898691193232e438186f309d231046a08c330bca32c456c8937125e28d46b48a790e6a1cdc2c2432d8c2e144c303895d158623e46ca8c33088a303478d8835124239fa0dbcb2902120e745908dcd1cb632e470b81b71226387c3378ccb1aa63af459481090ad23dd40358d0102723ce4773804902ca3aa42bb8293046638fc37b8d410e1637c41dd8b29061a0f942ab82a1177e15045f087d303e60f841c78bb10a6205d61de8a39065a0ce41b184cd02ea349a1ddcf4d1b4638c460e8e230ab221a44428d8f1b2e36ac0cc8e631c4e26e475b8bc91ec63d9462a89ed113206fc2758278873b119459142799e8229dc6ef424599a230e2119c30d07ca155c59682a1177e15045f087d307c20e3c5d882cf029a14c4112ca391cc213740ba86e682cb185c1f28ac303162cb42a082250f263034588883502ca2f82112c5691a02346c05f80c31c2106de59483e500d604242b48c991eea157c2ab8d0102723ce40248dcd1cb632e470b8141035e093c7368b21045a363c71f86f70ffe08c434a8f351a821d2439c874519962df46cb8b17183a388c0c58ea9036e391c62441b796520c347368a5b07ca3b9c7318e2510ce389c0db82a3054214747a6877d1d6e07be2a38ad71ec627942c4869b03de27bc13c8b630f4615220dbcb29061a093c1f28ee707c22d842c488cb06ee3adc02dc4e11e9a2efc2a081270fa62ec4006805a831715a468086f70e06185c5618d1b1622315c3ca8c0d0a8e3c6c41a830d10ae05961c98d38821309140848165021209144398b21114e1e720b2cb2110e6144c055884f0739042659081b716461bcc65a876b193216f41228873148639ac6c18af91652) (ReplayFast.packedGroup 6 0x1ec628861b121e1efc358853b101e199c21788d0827701240eb8b27016e2ca45bf8b2d07ce181c0a7857f0ffe2da46098ac30f520624118823703a2074c45f84f903c6173c64c895d139615cc3ba85b70baa04ec40784fa83c72cac26483c31ab1064605b8b29164201240e881d3117e2dfc0a78b271586181c4ae89510c2e078c03d85810216173c5318873164e01240eb8189097a16fc2dc8c510d1214a459584c9182206440c784c10ea6102a0f1c1d103a622fc4fb8b7f1586181c4ae81d7165a2dd43b98a01165627140e686c91a6229820a9cbc90d06054a05bc0b71651054e5808f4b046502de08580b7164e052e4398c99164225b42e78a6314aa23444538efb19ca236c2db85db0c02183c3148585100e1412084cbc91ada2caa05bc5771d7a3aa408586db1cde373472d8cb91c2e0eb46a08b7d1c3e19bc66588650ab221a45908691199a312471586df183a24244dc80b71e720e845958b23164e363c0848e971d620d447738c391e822ccc1068eaf0a1a2bf41b98ec90216373459383ad16463aa436d8e6f1cb632e470b8d4116fa387c3378ccb10ca15645908691199a312471586df183a242405b80491b1e042474b8ebd1dce30e42bb89b91d620d4479c8f4116662cac106886907423abc2868afd06e61f6c0e981d10292052c59584c9029e3ce46e68f57102a3d341ec8773080234b46a98b3b087615fa0a5c2451ec63d94287849b13da18dc27583ba816f15dc75e810b1d52373465c8e17075a35045be8e1f16421a446668c491c561b7c60e890913721b6c7378e5b0cde332c432855910d22c8c593887314c6260c7738bc90d0602dc5d9814b1eea29f40a98b551b1e042474b8c39046620647a783d91a5a078c4c585c516761ce46a941538216052c7ba8b21075a3504591830d0912032c062815283c7363c0858b21164e0eca0a5c0b7061a01240e881d3117e0eda05bc5771d7a042c7548dcd1972385c1d68d4116fa387c5908691199a312471586df183a24244dc86db1cde396c3378ccb10ca15644348ee717921a0c531887316462c9c6e084a9021621cc6e085771d7a3aa46e68cb91c2e0eb46a08b7d1c3e2c843488ccd189238ac36f8c1d121226e436d8e6f1cb619bc66588650ab221a47738bc90d062c8c5938049029e0c0c5aa820916fe07440e98d8f117e042474b8c3903c601240e881d3117e363c5bf8209029e2c8443985cf0d2233346e68cb9060e15046ff840107ce1dcc0a58d530afe13e42b984d705ea2cec11883c3135e0a8c6c98d9118d20ddc47182b5040602da183c10b14c621cc5908b27165a0eca0f1cd2d07b23d0c599820d048a3d5c7a68f4f0a8237fc20083e7029615fc27c84d708d608c41e18c3518d20ddc0f180b68607042c4398dc10aee3af47548dcd1972385c1d68d4116fa387c5908691199a312471586df183a24244dc86db1cde396c3378ccb10ca15644348a3b1dce2f243418b23164e3cdc6c781091d2e30e42068307019e2de46d1840900fe34b440083d9060512a67ba848916aa363c0848e971872206411983d91e9e34b41d9cceb076512262bb8ebd02163aa46e68cb91c2e2df470f8b210d2233346248e2b0dbe307448489b90db639bc72d866f199621942ac886914763b9c5e48683164e12240678b791b1e042474b8c3910320eee1ec8d2d076701fc6d1840886073d0c5998c9f102a0c0c7b78f4f0b5609121d6c04903a607441868b210aaa22fc59387f70b7a290c37980d1076e21cc52185bd164e22cc47084d085e33b9c5e44245875a2eba085c245164e042c59182f0848b2c84024810b164e09141b2c8f903ae3c445948443095d091602481d7164e042c0e981d1165228341968b2907ca074c0e88a0d048a26342b9816516410cb659483e51656210451d898310c603e41868a0f099d09165968245095109e65c8853081f3257447f80f88217012425a821f1cbe29ec7738049096a2e046808e5f164e075c13c8dbb165604f479c810b1b9a2c84788832c84f3397c53d8dcd1cb632e470b810b1226387c3378ccb1aa612d40248d011cbe3aa45938b17183a388c2ac83bb0dee1bcc6a08df109b209e426c810b1aa632e472f84b500922e0468083bb0dee1bcc6a08df11d7a15dc7548dcd1cb6385c4898e1f0cde332c6c78b17183a388c2ac88691b2e3dd459385410542143c5908ccd16522b84348810905262ffc0f18ee71cc6389c5a48db71b46121c1b283b317923acc4028cad1e723ca213ccf4d16523b9c5c08ebd0aee21a46c78d9703a607446808f751d52155c2af830d07ca28346d18dab0332398c7138487077a2f241e1868306663ce475b8c550926162444c81fd039209e226cce5f096a34041dd847186662caa1ddc4b500920eec1228b28877712d4109cd011cbe084a122cb2d054215040e981d10436155c18683e517fe08ac5068be115c20f8429881c1871e07940f18d890bae11c408981c10dcd042e25a80491702340472f8b27021604f402484b51702340459381d7021606ae6dd8e6d165504f64c683c4821712d46808e5f164e137402484b516421a446e68e5b1972385c6c78f351996074c0e88b811a02397c7ba8ea909b21bdc5948ee70de61c0c2ab855f141a0c341f28d41077a12545be83bb0786368c6cb8c1d1b56388c2ac810b009212d402ace5f1a02))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c4398cb717d631421ddcead1d5e0bd457e83bb06e50a1e2ec8286881b21b475683e785ea0c0475a43d9931a2be456b8ab087770c04181850f1e9a28da0bdc17b04b10eb62e78a5b06be25cc127862083cf271c4a1417b8bb2320202fc05f02f6351c0f3817b964e017c1d681d50e162f645908b2d00922ca471b856508062cac2e78983158221cc5178a9d02f60eec2ea89af11160ffc45086010b5d0eee02f8b290aca012418883b487671ffc58143ad965a017c5948933130629f21afc255101225ca1a7c70319f21ac2183ca631642173c2ee8ba086073dbc76443019eda3b2217acf750ba10b2e6838868856b2e5c75942458aae0822101c1d1177d063e4b78efa82a70eac755414b966a3aaa085c6d309421dfa02fcb270596017c0a540b7857e0b0c29240b38502093c101405f9652017c591824480bf08cc0248b2d00be2cac0c78aff1b9a3b9c6808da3050202cc5938ac30c0e143c79c8f751e9e32e470b8b21199a1a440a98e311c52363c60e82b51a820fac70d8861059639bc085893f1dc612b46a98141115a149405b8c26856b298c56186070de61fdc39082b503ae1e544b985d90e362cfa15ac71f0ff6144438e8877089212f20c7cb271a2e08cc531805f164e37346d18b2d1656143c79c8f751e9e012465c8e171642333434881531dce38c47148c1d048a35041f588611b1e39a41658e6f021624fc43982b500fe12b46db8db91d06354c3e083ff115a273c0c78ca8856b399463c8f2e848b08cc2aa405f9652017a084c8ff1705017e590810900be05fa101c2451dc1063e12780b5131e2c3a0a9cebb1225017e5938233164202cc02f8203164502de0eb803d193a063c720405f84662c8405982cb1dce39bc59685411b4637343488ccd1eea3af47a780491972385c2bb83c9061a0bd46a989130fca38f41b58e29056a08e4430893f021621a46c782031dfe35042568e6500be3a4c40881530c7a02dc7748f37076a13e430e85d5058602d43d88ee10546026c3aa8347070102de7b18f650922123c05b42f5849e0c3402483c90466298c5178b9f1859080e5938a630de62f2c43f849f0ca9078e59584d30b5102ce59080b30213352c59340b39652373465c8e170166244c70f8ccd16421a443f286df183a3aa41658d531c7a0ad47468487165a15dc75e866f07563aac2ac886902122cac2878f391e9e080c7ba8aed1dce078a165ce370091042659482331eea15dc75e8ea91b9a32e470b80b31226387c6668b210d221f9436f8c1d0cde0eac6a98e3d056a21842ac88691b463d3c02481091a023b9c71b8e6f164e3a3424381531872017c6a98b210d22333465c84a50aaa35042568d8f12c10ad66d18dab0f6a2e645938d9313161b8a084c2030e2d02de4fa84eb060102ce6e68b210d2233342bb8ea91d7a3d3c59680491972385c75d8e1f016e34040598b2b1e72143c5948ee717da25d46c78f751b2e2c5c59a8c1d02123aac2ac88691d3e26e474682cb164634fc74740b3809202dc68080b316520f2415a804914c62ca418683c90de6187432a42b596463a1416542459402263a05bc24504663dd465c8e1716421a446668ebb1c3e373402482b5164635040d7839b091a363c36f8b351cf238dc77380b6856b08cc22e42458e2e08ce59482038ad2079e059804883c70eac1af410b9cde3b0a084cb2907920c3405a8360816f3d3c5968b2b1e72143c1af80ad9b1e391a024c0ad0092075408480b71a022ca42b48b21021604e65938f1107e1042605b8d0100922c9c0eb8139158604240e6c07b17f623fc67f819e82132c840848f750092075c593810b016e04e4594815d1a023b9c07c8f390db639bc6e68e5b1972385c6c78f351996219434a85551a822df458b8c1d18860d3c591869103c503e664c8ac30c0e25746808a0f145e272c07c8a5f0b6e36920aecb2b1082283c51d898319f6073209cc0b71a02373408586db1cde396c65c8e171d5204246c786951e6a332c43285590aaa2c8c6a08b7d162e365c60e815d1642042c7738ea9121221cc0328f391656298c7ba8b271b4636ac09c8f4d0d2215dc75e810b0db639bc5938e5b088904e675e857713722f2443483a110e63dd430c8c551ec63d9444c823d09363d04275813882bb042c65c8e170d2a15546a08b7d162e307448488731a02019479c8b2b0db639bc72d8f35199621942ac8f751dce0572084ccff016f042c593804903ae02dc3038ac3021223e464c887314c6274c56c8ad5085e27fc4e64109964e02dc561860712ba01240eb887302760424590413b96461fdc68f81e70b76137a084cdcd027615546a08f75164e01240eb80b70c0e25747738b7f1b1e06445958f390406368c08586db1cde396c65c8e1716fa387c3378ccb10ca2c5c60e8c431a0e1a4475e8b27199a078c7318e9719923a4c4088e1b02121a440858a6310e62c9c65c807f095a36dc6dc8e8319d6354c3e088e10b02305a101c10b0db639bc6e68e5b1972385c5be8e1f0cde332c4328d8f162e30746218d071dce1a445938b2d1e9e143c78181e399722df46cb8ccd189206d20c8c8731932257403289cb130629f457c870b0b6e151411341099a5a3acc7628577021104ee590804903ae2c9c05b8191029e042c531887319322b0c303895d0b9e185c2bf87ff03121ea425e85b90276) (ReplayFast.packedGroup 6 0x298c2e7870b0a2228fc51a81d71d4225b44ff81bd11ba18546f1892b1bb9094e5908d4b01ae2ca4183894d14c610444398ce7046a08a459082551bc204ac2e785f104a62c346de83411296300420683cd048a3b5c03887b117421b1c0de826d06a630b436b802707b60d54709862686a736a45128b2d13320d4a208c411164110764398a630be23052208c94d060e0d7c20880d714c6173c4a6830706be17c44b686430e2110464b680d714c621cc6318c02881b0c1c595855108121c2c60044099306298c2a88ce70c450c1e594830707d70f9436b430790e60fac4c68b230de60c1c48583e783a2074c59488bf07cd0c1e18383ea873f0e7c5904307931a2c8c379890b01ae2ca45908ed7073e173c53186f3060e395c49484d513862ca45908ed701ae081c1cf8a631742173c379863f131a0c1c72b878709aa24c40a189bb11ba2bcc6c143eb9646155459483e705a20b4c50084b3097221dc5a08e0316421754763881687cf2ca41e684f887bb3d3c5968b2b1e72143c62a8d6a87672c842e78ed7197a2e821a3c8bb10c60962183c16102c615a40388a4885bb2cb47a7850f091d0a565c9829484673af42bb8a068093012411941819cde24fc05940fb904e0a9205fce711c89012659380491a2d02ce36d82ca80bf05b47568f4d1d5e143c222404980be01245948e3714b20c344c680bf10e615c45918141016615b419986f5079e2e6c59587090e96227c46989af016f21446cf8cab18ce232c16182bf05ba09a46438180816702fc02f8049165238dc52c898d10e615c45918141061a0f24590849f01f602cc02f8a59131a21cc2b88b23017e2f0a059c34715f20c1c05980b707cd0c1e439805f14b201241e480bf16562f8c3868ac10e921ce418383dd1c02255c05a83b30f590d1e64c861710e6017c52c8049079e22344a08347113e22ac2fd8795174219344b8868e87cf32640248b291c6e173c439805f14b20c341e48cab1c0226bc44588db113e228446f8a2b150a1d14792858d0ef502fe05f86f300be0eb64c6890a817f2c845948b23017e03ec2b680491c6e18ac316834780be296c02481e790e6319c1e781e681f72ca40248e370792017c27c87cf164202d42ea862b0c5a0eb205fcb2900be02fc07d83038aca15b409e40fb817e012459483c900be38dc1868b210c3a33b205fcb21017e012407d8b290ada38dc02f82f5931a296c43984f1171a079e4288e48817f2c8459480fb0aca1e542fd8269017e059c2b680491c6e0c3402f898d1646296c43984f103ce3b847a682f50603363464c8945111a2e8442d896912e238d217ac0491aa63a6c65c8e17122638c46e68c1d1c6e054c2bb8ebd1d520e547378ee71a8237c45918da300be310c740848717921a0c0b68bab050f3b146c789a5033229d436d8a1883cf0f24161889f1c022e820b6cc8d114a0bd4415837306022e8c1814167965205fc59540fb9aa63a6c65c8e17122638c46e68c1d00922ca471b81530aee3af405f8ea9072a0c341e48ee71a822c8c02f8a5b093e2c8434885cf07d63a342438bc90d06059c14380fb091a3b145d583e71e9a0a0477087cf0c3a280413485d506be32040f341679dce012471b8dcd1972385c4898e31183a02fc7548b231a822c8434883eb1d1a121c5e48d531d36054c2bb8ebd072a1a0c02f8ccd1b46059c02f8b2b02e605b42ec8a5b108605b402f8b2b02e62c8430b8e9481f72c843488ccd1a822c8c6a98da3197203ea143c049165238dc1e4830d1642173c24f805f03aa14e420882690f9e21cc1af85d51902295a0b6cee7009238dc6e68cb91c2e244c7188c1d017e3aa45918d4116421a441f58e8d090e2f246a98e9b02a615dc75e83950d06017c6668da302ce017c595816d15360cca0b6c7950bf62cac5608b210f6617dc04f88730a72012471b8b210b9e017c4c68a5b0aba38b20b3c40d17563b1424680fb895a363c20440bf80922ca471b805f131a02fc2b2856d021203ec07ec8fd10e62e3207dc05f131a042456181a3178e0f642ec86d5171a1c2404388510f362454590805f10a22b0c3038a5b0b9e3204374896918f61174054c64b0152176a05fc0bf12ba012471b8b210b9e017c52d887301f601245908e3700be129207dc6b10c2e196c21d40bf817e2b0c0248b29061a38dc590860700be26343ca88ff15561ecc4ae8049013e151c2e7805f14b621cc6948e2d0726225448c40bf8952012459483c9061a127c71b8b210b9e017c52d81d50a720d1c2088b2b02da05cc143830d1642017c4c6895d0c0e05b454e87b3013e186c54781d50a7210445958a830b9e017c52d80fd018202fc303805f14b6287450184890ede059c30980fb193503f66948e2d07260d1407e89190a32124441f841d140a09842c38488850f0a1c30b82588953017c4c684a900922ca41e4830d093e2c842e7805f14b6075429c8347082211c2254c109095223f40cf44a98212012471b8b2100be2f1c2ec8b8d094b32042ea87ce868f14e40ea8b29061a017c0248e0901361d5443b83471a51127e59482c306c11246595897902cd10365958f370b5610321f3c3bb191a3ce445285ab07cd123e62a886d088912367378efc8913173c59f8c3b0eb91176303805f089311240bd86670cbe192a224c62b0f2a1942222c2f506023b7221dc05f0092)) (q (ReplayFast.packedGroup 6 0x3ee59480270aca15a405985011646035c68086f70e1608d419983cf14b626345cd806f10e604f459583cd00e2068472d8a650aee3aa47738f390db639bc6f58dcd1d7a354c571825d087a0a246c7882701f60d0c66583b110ca36246cf8395052e26a44428f4d0dc60c1a1a1cf391dce3af42bb86db1cde396c6a980fb199621941ca8885104e2cac57183cd077a33344e78be911c62c5c60e8909090e2f242478f4d0b4e1f32037cb2b02261eac0378d34860f123c6d18bc9039f36bc77541a1913e010c74e418f8aca15a46808109187e23f42214181965628ec0328983108221ec43c8109068d02ce0c08b23165202cc1f28b2d004e15a468083cd061a38e40328b2b0fa606840c78a710106266c0e7418f830206840598b2d1652009c6808569079a0f941868e3900ca2cac3e9818f0597266c5318082831f060459181a100322ca40138d010ad20f3405983e5061a38e4032818f165506861838b29004e34042b483cd01660f941868e3900ca2cac0d0818116462cb41a1899b080e11845d382cb05df0bbc55a4343860e2ca40138d010ad20f3405983e5061a38e40328b2b03022c8c0e7cb2d17fe073a183cb29004e34042b483cd01660f941868e3900ca2cac59683071336101c165830f965a0a842a08e6114710c1e59480271a0215a41e680b304f30f941868e3900ca09e459542ef868a0d0c1b1843c859702cc59480270aca34040d08285958636540eb87ba84f32cb42a08bff0529068659480b307ca06840f1c2ef0915020e591803f079a08d45d386f50e1601140208029018e04440418c3683432ca401380b3030234042b483cd07ca0c3471c80651656078c591899b174e06820f1cb29061a0f340138d010ad202cc1f28e3900ca2cac5328181031e2c8a0e7cb2d0fa60a842a080711bfa11cc6c38b91026214c417341a1965a1f4c1e68b23046a0a842a080711bfa39846c38b91168e14c4787418f965a1f4c2a0820300e237f414a8a0d04f106065948027029715a42aa40b3804e2ca4059818111fe298c680856911fa319c30b8b2081672c840a587071b9a1c2c0c78181165a150459480270ad215545918d0114c628bc595820300e20bc406b8873165a1504594830d050a01c41e68ebd004e15942b48555164634045318a2f1656080c6a082350abe155c6a9818500d2333466c80b3133604245cd8c3f00da28540d082a3076211bc1c340b39dce1b6c7378b29004e15942b480d70aaa350459e8e2910ca354c1b58c1d0aee01c418683cd16462cb46808a63145e2cac1018f3910e6073c49f80b3110a0b745e489b91ce629d472d804303c60682142c09513e5073e6d1819917e1052e0138d0103022ca42b28bc701ae15a40998997031e2cb45318a2f0aaa2c8c595887316423b9c0a58e5b0aee0c3475e85411aa63a6c6a08f390db639bc2af855700d20dac30b8d4b0c4a217c03c8c671b9a26442fc8865183a027c6218acb0596221416e8bc9137239cc53a81cf0f6a091666c8ccc839f27e40e783ff1851063e59480270aca06045618d0110e631fc0c78709181a2ab449a80ab1641063e0c08b29004e21cc06b856914c61444590810b947e28d4561887314c6173c0c7896d13fe16dc27f88dd112218144d9841d18ca201c08541819652009c2b4855516462cb46808a63145e2cac10182850a8201c459082b505e2035c59480271a0215942b4855514c628bc5958b23046a0a1438583cd061a29945968b21056a3af42bb80710e0e373475482031a822cf443986db1cde354c034836b1c5230744328395048a34045318a2f1e722cac2aa8b2309a6242424383a103010916036824500860682178c03f00722494123830f053a0ec42398d88856b144c1a742859652009c2b48d0102962c841228b29004e094e2b48d0114c63c4437a42459d7a2ca401385691a02159406b8a63145e2cac59085771cb63aa46a98e9b1e721b6c7378ee71a9637346658865072a221416e81bd979226e44848c1d06d601a20d0cb23046a3804016c30f17422e444718185170a00b43e6418185e20b720a5ca63145e21cc2aa8b2b0a22227c4e7814380e2010c655413382121b5203cc7930f2a0bdc36a406997d23332013c02707d62ca2013c0d702662ca4034830703aa2c346de83fb10e62c841af894d1802339c5318a5d02862a7401380788287298c52e8c011c1628945518078804f01c40138c4a80d3035c034813382662f9c439870714c62c8460d88090c6a0eca099c25307cd01a659080d714c6173c1838b2918021c2c12285f10eb6378412981d11b7a0d541a08ebd1b9a354c6668be906d630747378ce703a62e444398d851a8233646d18d8f134a066449f88270296144451f8a3508123ce436d826d03ae0f3476b85770f622e844948181037a0d4c46e8d8d0f0e04cc0a18af9185a29d477380691ce6221403c848715022a345e487a907ba06844dd877e848b035c407880706aa3af46e68d53199a2fa41b58c1d1cde0c1c5948ce7081a094c0e98c01172221cc5318d851a8233646d18d8f134a066449f882702961c2c2888a3f08123ce436d82451dae15dc3d889fd1742308c0c081bd113e36342628b7914ea0a14739848707420d4415a8d2d00fe29dc6b38d690392107c6f38d3c86a33ce41a883bb1dce08ca1aac0d7060e339c1298c0110e6) (ReplayFast.packedGroup 6 0x13c00b8752853f234c2f883fe85370a5c1c6836a84f709ec14d829f14c62332214ca430551109642a89d4884328ec595441f90a209621e3c3ff078e098220ecad91425099e596811d0906099a1d1ced107463b4a20dc09d01a91046266827e881f092411343b9965a3d3c287888f1eb63db41dc440d946a1e62204c74104b10fae27a836e87cf095c06a43dd84ae26da1edc25109d90f1e41e88b48777215452c88d687530ea412e43b9903a206c281881f1052153441643b38bf61a121d7c541024e0b621d2c25101a90d0e1a187bd0f820e921a1c7b90f821f0c3de834316710e96475826083b7076c0ec88be840f0754103434f8e0a1c0412c430b8b6a16b2090c1210802105459588f285630fa41e04207849e08d40a0822e805f1bf4158400f801e00341328059040e00ba184c30b11ce23b4184834e85d31c044bf826b0d9e1ae417442438ade090a080c56f0201022e2b7808a87433bdc1cc4007800e35ea1cfc0071af10b6e16d8d6285bf0b6c6b0400785b6001c6b242db904a1a5c1d783a505be0b6c68843999e120e620abcf0702ad0d4e782855306a63c4a1ccc65d06a63c5a0abc3c706a63c52090c41b165a103c4c08b2a821b09ac0ab812102190e1e5608b2b158a0a2c22a42a795820a9a193c2690c560c9a019cadb15ba00cc59642ed83a209442b48161045d098e20082628017002c17640d384ea034a1b8c383171e0e121b5c38716ba0e021b3c27510dd0d8e22a8b2a86bf113c595427f84fe141a1aac251045d0b8e12d805701a90b1616082c512210b6604e825b03d50b5e015825c856328f41a242a796562b14145844c83bf027436841dd83be0774123417b965611fc229400785ae1aa415882d905b6344c1718007194e0d9c657817b0d55001e0bd82a706e2331466d800719e90b5e6a88d4f05ae1a6416dc39905b633c43438cd7199e33bc6718b6519c10d4e78683f91e150d466708ce30d4a1a7c130434f84c20d1e138825c868b28b45f78a26868723a4130432791fe17f42f9430795b62634553422386fa04a41c1412596520fb41dc403b965215a41dc403783a205842b4803584a2088a019c12503d500c62118421048d005e00b8596804713a45534017804615cc0198035006e008c29580331646129c00b803b060e00c4192c25101bd0c1e5ae80230ae50bb657d8ad7101a2c2a174c78d0d650b965318a2885ab1d9c3b58b38859309fc261847d09ae141a15ecb230e7a1d1c39442b791ae2eec46a42af965a26340b742ab890a114a154c6f314610a96438884f11990a46596842702dd099e23a8b8f08ed098e207816e848b2c8c3f686fd164616f45218726840f0af415b824683872cac22684550206120412e41bd9102296446641b983721092072c0e301ca09720d8c327064a091a0d0c1f516de07c20cfcb2907aa0f5a0bdc00719e5022658c808880c32c74030416f965a2b6c42a89c8826f02741fa80d481a720f44ed886e8057035401580da800f329c14882d505ca33740038c93194632cc14882e501a633740038cdf198a331c65c8caf19420ba46484007999e32245af8c8a800b001c2cc8004801315e400441358a9e0022097c2af000904b6155800482530aa4002411984ce0022083c2630011041609b8004820704d400240b3825e0012058c12d000900060838000815f041400040a382060002039c0b10009019e057800480bf028c002404980e60012015c067000900960158000802f009400040038002005c001401580020054001401180020044001400f8002003c0014027964e0124594830d1652009c2b48d010aca02cc09e805f07ca091428086f70e1637ac4c68a5b0aae0f3471c84f107ca0f3471c8071164608d41de82ed059e0b245068b6107c228040418111071e10f41168d35038637a202fcb29004e1594059898d0ad2340402f80d7821201ec0cf405f9652009c2b480b314b626346808b9b048a140459182350dee1c2c02f855f0aae035c020c03f00820614219812881af02cc0138d01165215a41998f3901ae15944c6813d1dce3af42bb8ea91cde1b6c6a986f70a023a641528deb1b9a296c1e68873048a0f3c03881a11cb6332c4328395110a017c08c80a107622e6c385842902de01c459182351bfa119c01c806d1b1105be7a6848f037904a621b8b5916ad046659480271a0215942b480b3079e28fc4c688731282035c37b87030e12296c24585d5139e2c841cf8c8111ba173c0bd8c0d02522c842e7816f138615243ac81b10cfe04642c2412998662abc1038129100e1b62122cb29004e15a468080b30467296c5178b2a80bf2ca41868b29004e1594059898d14b615a46808501027a37ac37b8b230e161c24381823500be0f9405f81810212063c5888c671882075c20c826d142a2e9c116854705460df404d81e90f5e283412380390a6203ee0368a38817f0f942b48501164608d468086f70e16263452d83cd052638e442384f1165629146e78a6500de020c12e405f81662ca401385650ad2340437b8709131a296c02f8069821201ec633405f81ae2ca40138565016615a4680813d1dce0ccc79c8b2b14b60f3c43986db1cde14046a08deb1b9a3af46a98ea9079a15dc03881a11cb603ec6c980691b1e388459a8b1710ca30741ca8909110a121c5e4805f0466286453a80bf0489))) (q (q (ReplayFast.packedGroup 6 0x225c0a343a39da60e8c1d446059eea0c8c58345fd817601cc367899f084917e62eb84508bef28041aa43d396461fdc1e945f396461ada296cb290ad20b3429644f598261eaa0ffc87b0d8a13d2073c2511aa9039607281ff01cd17c63c88ac1155515262a48579875e2cb21a5c34b165114b62968b2882530fa418f8251098611bc04e802b025202ce059825c8a13302437c84d888431fdc2bc44098f2e0fca154c2f714860aa208ecb2d04ba175c08e41c3824e096c0fb4093965613240e140738d9e102202fc07300be0e0a00fc01f0032024c21e8382851b0a3414184210a1117ae1a0841e88a7091c02c84528bcf0a7420f45df8f1e1a122bac30d0ae9150e07185428bbb18343424305860a09fa06ac09f0ce2035208dc11b05b1088e2a3809d044502c6058810503d9175618b84fa849b0944500897281b3175c4d68051049a03c406c41a596520b342a9410382061d8a0a2c145118e069223ac79115862fea08ec11d08e9172e3f38c090df10d3e1a785c48b072bfc4cb89990b051176319845c87433ce4595886b1d960e8223ec34108f90e861a983a089bf246418684de8b930fa45ca409981320dc226fc39306e10e8626f83a083630ffc0d8446f863e11ba2e3cda3056517162e684f488df0fa423745c388fa22fa0d8c5c711a500c62118031036211f2204c34f081111be29c846e865f0cbc19f83828abb2cb456d855c88bb25742d9845c8adf26142b745bf93f2113a2ddcb590879125e04e84968b5f116c22845918b22359a16fc2df18dd0b6e16d8c6e893f0d1c24f4125824a2ca2279c4f3165115d62ce8b28896b1e4425a41fb94b207ea2b7c8f70add151605c85448827396459442418ffe090209fc5751651028e209813e80030004051400f829a003a2c1c6c5188228a21ddc9ff0776174c1fc80d486db2b7c2c142f38d9e0aba159c2b306d9066e0cd8784824b0ae409242198aca07542a541eb8432087c0f5415785e6055a26cc4d918d915d618f8565076912762eb8a4086bf0a5c12e40f599c603d4670434796560d8c5b3835e868729e432742059ec63d942ba849d09360d1a100cdb7068636e20eccdb71b720804102413f827e07622d6c3e90779169e1f4846e8b3f19d43fa86e28b3b0fa43bc43b5876a2ca22ccca2917ee28922cbca4509a637ec516459384a208b22c8c6111ad1163e12d8136825b04b412e43b587d20ed22c6ce651ced161e04e80b28b0b0274171444f889e19d22a1c093092d07ee4c68aff0dfa0cda0ecc1d9119106ee0fd81bb0a85160e405870e896b075c01a429182560a42228c36308a2149c25a457996461d9435d872e86cf27b41b3456f907222a2102c20504b9012e1f4841a802f005c025456b89de09ea207c231081d12ce2598b2880c3174c03043a18b3a0e82159cca718b60aca227cca718b6113a226cc5b0899001e62d800718ed157642a87828097012c3a9452d87da133a007c03d001d12d660986ea8497092c07584b4822f045c3b044b387d214b2097cac1096501260398049025d00ce1f68251074a01641238a010065156e1a788090fbd154e594854f87da15ca2a2c0bb0b9a15121b7c53f06dd1536128822888970a2c225454b84a225ca2a2c5d913fd141604e85048a7b1e343c782588a37094428d453b9656097414481c2883f150420f45338722024c1b8453198261e92295c09d06fd14a65bc8b988a4b16a428f45218e460bf228fc43d05360e0c049825c81bb012406e451b87d20c3404e8371005610f228bc2a1056d1456595824702222cac4928c2e87c70f8c07980e08a1b0274244447b824e11ea283c5bd16450f9e02e83e689ef3d8c7b289ef09ed02ce12881f1016607aa081c10306c5141612881ea8a07019c0f8434589ca0d1227fca3514a628c227dc323154d130e04e83e906f90b6e2618c0b05b635d227bcf6316c63d9227ac6331271045659387911586181c08a87e90dd513ce18b89b089df0fe426744ed87d200aa26fcedf09522dda26ccd410fce2c8c6b88d73035e354c3f042a994c60aa226ac87b11be29442e589fe85af0d041f4822305ad0e661cc888889a30e6444342df85be35d2261c2db1aed055e77a8156815f0c7c59440a3815e028a103c565040d072e2e481ca883b25ac20e408985d6022225ac09101b507d6095825103e912ce3c88aa889533bcc0ab44a7964616c41e944a584a2068224fc35f06c604545228714892f036c5a880dc86a70d4c44340df81b62d4c06f44919db60bf65978eef05f9122e6718ce101dd122612880da825f04bc12e447f8d9a29ac3ac8bd70eb9072e37887c8838f071c0e58b3688fb02643aa4477813a2db223acb2d09ce1d42237c09d070511763f486070c8d1156535816e8147028c086445381b2017c06a441f813a0df2073c0e701d22cda1e9cb230d7e28f438a43b994d6110420f849687430f4c1dc435395ca0e8217ecae506a50ace17e82b30cda375a16fc2fd05bd0b6e17e82da889f0bf415986e4889b001c426415795ca055a1cccae51df20e621f7c6310c66096212fc53d09c60fbc12f855b06dd1116318863305ed10ee1238341053a0df221bc4bf1ee910ce02c8246873f150409381ec871b1b14512435987f215ca003c2fd073e0e346a98ae906b2001a1c6c2df000d0d661ac82da86d72a8454a877c809f) (ReplayFast.packedGroup 6 0xf9a064c7f101920f5418c8b290ad20f540cf8315022103261548d9b055a208c6ae8509162e001c42c83ab165a143c7378f4f1cb61b6c5ed88651cf615647488cc310d60d4c4478e631cee2e5c7588ecb106612a45bb8f5b1eda282c2bd8f4105fa3b6c40284b1125e21cc2148ce51a8216fa049cb29164e18c42b480ff00e62cb416c87d50fba053c11a83cd05da0d540e988bf1362104c5a2831b00721d4c09080c9018e02141988335012622ec0974101834a33fa07fc63300e62cb42b181d50a6e1f643ee863116520c5c2e0820b165501ce67f80ff00e608d40a78b2909e60b4416981dd06a903fe04c8adb131a01cc11a87d50fba053c27d8b2913620b4416985f680e702643ea87dd0c6618c453580ff15b6109c03986330c6202643ee87d5165215a407f842715b6175420a8101013208441748b2682032cac350823a80e7008c6ca825900e61b3c2fe8c13084a2cac2648401055503fe5948569034a0b64000814f07ce0fec1f4830d10ee0b4c07f409985b200040a7809907f62ca41f38569061a21dc16982cd07d21b5c07fcb95078618bc3ec87d1165a0fa4535809d074a094450082df0912018411787570882018c11881f507de0404033885101fe1a7c14f43fb96520b441f3409981320f9e59485690019026604c8b288417298c105409981320d062a88b2a81330fa418682d305a20b6426484010aa214cc2d48515087a0262148c2d3002d0446088840b029e280425b82911b610b663178b2905af09440bd42118c6218cc57783ef09d20842135c8bb1b6508464278b1a84171784539408d810202343aa415f8b520e8a006cb29001900060008b2d0fba057c10f81d503a2074c5938b29117e2844595820b130604ba105c21f064610820afc0010af1028e16983d680031f543e280010ac60754594820b10ee0b4c16080a307f6057c31886330fb21f744808d8a82bf2cac5c3410d87be0f0c5ca40a38c6218cc593826b0846043405183ef18262cac41b89011582057c5e086eb07fe18e431d88b6841700042b184b28003263467f824f1652053c000822f05da02ce0e9805f917e00361f48572800318bc1088cff164e000459487d50f8a1f741f4809d07ce161424b83a50ba6082c04e862f16520fa41d285d307ce1614127817b042208c411b8cff00022cac26487d50fba053c136802310a20c342b985c910ee0f0c02f801f016604ac6d88013001a020419e83830a7e14bc3058b3709b6298c3c088d30ff2046a105c3ef04d60d042e484cf10ee170c175833d05ae367c6ca8bdd157a2ae4493891d125a10b446688df14ce16842db84350c52082a16bc26b07d216141a085c3013a093c0bd805f003e0cf46cf80b30d9d082e35a83fe8237238c13f40b394b21df200fc5470446007c059405f965613242a084010a4900060008cff086e0c8c0a7824f045e1082000c437064625ec59487d50fba082c1088b270c5e2b045578d950a8e0b6408d83e9013a0004244858500be0b5a21bc97b0fba04bc5934421965207440e9841d917e105e1f484ce8813149c2858aae87a70a8c28b43b7965a29642ae438d931a29641c643b585fa17ba1d4c5cd0b150c2e37d830a874f21f42b743a3965609742eb83a886eb174c1ba400b94ce002a1b7cb2b099216a2005c97100150d7621e828906b90db6274830686c72ca41a083b485bf174c2e783a485530b7c6b382db16f502ee43982a880e702ec03942b3856606c61d38d328197032c0d8400d801a11f20ffc0b903fd088e56d822286c31084591434f8e0a171219bca6906d90b262658596857b1c0420440d584aa0352153c3a31da1030e2e584d8804702f40618adb00450a3629382a7174a112a131c25b02f5068645d81930f1505ee04e84ec820f17d42ee40e786de0dda015cb2700562c8c5218903120a1ac40738b2b1ba5039e7ba802b01ce2c8c5218903120a1ac419185f30b7a1fdc21082591882061c3b587670a5a298c2e6841d0a8a305446e86010db21ff42db810715321ea2083ca6300562c8c48189050d620cdc54f87a881cf00ac481890506462c8c6b782590b6a0994620825514861ac45948f750ad213f41e987f71826061c15e852d0e7e1cec3b681ff0a8a0abc01b826311c6097c164828d01ce280412384370956153404b836102f606841e583c3020e2cda146cf750ad20b44141856a84f7121427a402b84f602ec481890506462fcc59486b104d626641468b270cb61e4c7ba825f10e6298c2b4814f04a214b40158f75165209ec4818323120a02ec135828d164e1e4c2968251029e15a432d825f10e6298c57f8a810a96089c20781d30ffe08dc45f84ef06c233941e1860102be1a9c6098b2b09923562015ca7314622cac52286a1080216a41b187e902b20d3c04b81d3045e06843aa823704620bac040853b00560fe41ef8ce51ab21f04298434f965610042b488bf09de130467282710a76005c1238283069e233a1b1cb2b080216a42968b29029e15a412f854b081e074c45f84ef06c233943048271068e14ec141801701cd0d3e22d836285e70fb4229428d94c60bcc596427b8c0a240c482832304b22ca47ba852d1eea15a42e6826510e616cc1a7824d05a213bc1db858b051a2cb420b827a8c1b202c20e460b87960f0c5ea460987960f0c4d643a985120d1a0a3c89d07fe)) (q (ReplayFast.packedGroup 6 0x21ac60c815b89a2056a0e1c86b183205120dcc9b902b7223c2548ea4828b0d4c2548e86825b0b6442c4007800e216208ec9ff068102060408b288007000c59440df8992037a088c4010221043e560828c805f0a245964023805e0004087898d0f222bfc0118307120a2ca41e68adb09f621cc108838c821f2cb4093809d0a8207ac153402f965200bc0fd8207164500be0178b2b1652180a081c4d304d500be5948001034a081c591802f16520a9c0008561034903be300842e81870a2408040818572329202bc5b9074100061338b290ad20c3420b826709720002006c3af0185002e53c8a84800315441338b290ad2003400587dd1656099c0008b230c622ca4317805710ee18cc1ba400b84ce2cac594800b1a96015e59685410b4a2dd4131820b04b6027408e805700ce28040e1400b84ce2ca42b481db15fe020400580c983f62c8a040cb29061a2cac1338e4d0fd215a43c8815b04c6082c12d859d07d2174c02b89630ae621dc1688a0106f202043c88475066a17a422e81b881030204591830b0b7a2a1432380ef05d617ec2e18427021e1a841ae825c8017066c59582671cbe173c594830d0fd21e4452c88730192099c59485691656397c4398a590b9e002c18687e9157a2ae408183e90ae60b4c1688a01192e22fc3e382eb067a0d0c6cf88df11a5040e59485690b39032606489630c9231440c482eb0642040c1338b290ad21072064cb290ad221cc52c84f901920b4c168831f14020bac64b8321117d040e0e88c9681030b4450083e9061a2cac2648c97048e170c04082eb06920cf41a68451020604b45b0405180a20512049c09304b9034e42588db01a50f5600388591b1e0aa21bac6fd14860dd20cdc62f019a066a18fc31f0312317c42588d8875f338c3528ce087131c1c531859885c702741f482e285cb1c1c172426790e62bfc1338da90e0d0d562d68b28868310b446983f918e1099e6a5834116522cb42a08aff06aa01441c4819704ce266c439891a875728041d743a18d4a2a121c4c30d07d2147a0d2c79103490aae4bd84e90555096e1f4825a86f726744d088b8834b2bfc6dd419b819e06920c3ca47030d05c60b8819a84b7096c20d4379861a0fa404e801e802b0a0c1a3400380060054587834a86eb29642ca8a3086d71bf45218aff14510c6e160831a86b72e6424d89ed09d503662eb80f301b10d561f4809d07490d3e4788a35149e27843cc433591fe11d2158c2c107920ac2090c69f02410c6e43b8d428187333c70a8d8f1b2e36ac59380c319760b8607a86e281bf291422c40918122037a135c28b05c106ce18d8b28825f10f418683888253122c5a440df8a06037a023c1d5025209441f48046825704ac6a3812f03aa20dc491412f82562ca429b81d5025e351c2348334825f09ac236812e825729ac42881d503660d3c095836a869f21444c98d470f360cd643b84b2836706cc4be89dc825704ac09743319c3629dc2458590863f1ea437589530c9d0c76150854107ea14aa18bc059026d095649d84ce81bb2cb415084e51c9e100423c8e4b0bae037459485690a8219ec09585e315a2298c6f08ab304aa394c255843f13820c5c6aa40dd87ea014c04e80dc862f058c027431585ee2c22076cae301da1622188c2ed162d0516273814485ff113417f42fd85b20bb417f401f95b6007a154c2a91b350bee1548d9c800f0aa400342db85b6366a176c2db1b390b6616d8006858f0b0c1ba428d851a2caa0d8c1b10b8d0aee37788030fc61f7a159c95905750a264ca82b28477027425241ff85122ca20eec0c103b9032e2b4823a818b03140654017858e058c00b40bd817a07fa166c875069d00be57f8983005d02160718085018d0aee46e869d0eed0ace3678454855b0d1c283849e854f2ca40ed403180622c9a0edc3cd014d00c61888deb1a8e027429c86310c6600c459484b3084e3524237887703b6360459582e9054d023e02e858e80632ca418f8d470b9212cc19e833b05a6076c01885188113011c12e40818102023c18c81d30ea90136026808906b50aae56d85f0854f096427488fa853f0fe41de428987d20c742674249849232120f8c4d709c62cda023c095008e07c213ac5470a09037606e82fa84d70c7c261423b829e12d459342118b922ca2105c3e90a19044615d811083eb0bf46e241dd81722c9c3f4853d0bf61af437541a58bb60482097c5390a0904863f48dd8822f1afc3984111898e2b32061c7d71b1e1fbc1bc80c3188e2c9c3f882b3031a2de413a8b48821f043c08b410184b22bbc1a740ff8a8210ea064c3f91729029e2ba8b2881332ca41f48caa80e718cc039409396560a24240845080e718c417b809905b201cc59687dd0faa03fc3188b290c5e2c9c1358b2b080213242d482a70ad2000408080931972363c6a982a91b36333c15688231aba142458b800710b23b9c7378fa11b2a149c561815f1d52122c0538c4706f60eac0c680c900560c8c5838e5b0db62f6c4328e7b0ab23a4466183a11d622e5c73b8e630fe2368c3f740c9965218bc59387dd0faa026407f863104d62cac2648073165a100416c8d950a4e057c0c68d8f0002354c1548d9b199e0ab44118d5d0a122c5c0498cb90916029c623837b04e22b0c75485a9054e15a40808a631e723b9c7d08aa71b461fbc0648b2905a6) (ReplayFast.packedGroup 6 0x5fc2b480311a0201d402d83c5165a024403a8b290092014a048cb231a561bcc5218eed068a144c0b74053965a15041288091165a05ec0b781370b0e0b9a024c05b165205fc2b480311a02185c1df8b2d02fe2ca403a855f0aae0f941508541061a094404e823b0b0e34dc09781350716014c0e380e101e201244d683770dce104202dcb2902fe0e74594817f0ad23dd42af8557006234040238f391dce01d46e68e5b1972385c02d8d5312260bb40968ccb015e373472d8cb91c2e016c48982ed025a332c6a98ebd165205fc2b48f75006234040238f391dce01d40b28ea90aee0a4c08c8e3f0dee35043858df102522ca418683e50aae0a845df854117c21f4c0f983e1071e2ec4027817482533d346d18311183a388c2ac886906a6363c6cb8dab0332398c71389b9037212a47b18f6518aa27b444c81bf09d60542057cccf01da0b5c128831703162cb47a68e3f0dee350438187091b1e37c46cb81291a022c44619830d0a8e02ba094cb171d5230741498e230ab206e47138e47025206d20c5cbbf05a105467a08a7703e9046618683e50aae2cb41508bbf0a822f843e983e1071e2ec4167814d009e089202dcb2907ca00c40bf856919323dd42af85571a02011c79c80751b9a396c65c8e170282093c736808f045a363c71f8a5b0dee1ffc11882db05a635043a487390e8a332c5be8d97162e3074711818b1d520c34149805b063a027402e8da31b562e646db8db9031a13ac0ec87b9118e0da40dd834f07c615242a3827503fa23bc23b84c3032a1334182839305460d9a02dcb29061a39b452d83e51dce398c71288671c4e016c15182a10a3a3d343be81b903dd016e594830d049e0f9477383e116c2162446583770372016a004c1631652094410582d707d224ec02581190ef20184004815082ff2ca40bf803507d212fc12a417f8aaa2c8c2a5416f87da0a842a082d7013a3984097415b9cc638947a68b2d1e723b9c594821109ee0c341c8838482a3018c121824082572cb47a7850f02b5030e5968f4f0a1e06e2023cb29008e05fa057c3f50b0e17b203acb2b16520f4459580478a9600d40a88dd48063011c57f8030808f011c5c48074808f00c403a8b27008e071203ac03116522a5c593857d008f00c42b3854a80632ca459380750f221fa4018804701862cb453588550d9a05bc28e8a870325011e02382cd0f221fa4560828f0d7a06845968b8917c5011e5958047165a2e24189403180ea0c1c1668b270f2202bc0188075018715444994031965a00bc018831314d6215409580c309d20ecc083809f07fe21cc672826111a506866a383fd03ba0682130c3f905bd05663c887e90c5e144c2ad40af80ea02bc03a8b27008f14d402340af965a0c4c2a88b891655011e057879102b2011a03ac21900e9072e4b180a681a7072c12c40c594d62154062889b11ea09843c0891f01a5055e75e857702ad0c7e65c89130fca2afc185cce319c2122c34f8590860f2ca43658b2906162cac7a8856508062cb437b830686172ca46308f510aca0c1e38583da85f720141da42eb9aa637c2028c01900a108361eb83c90781060e106850f03050b6656a8aac83073ce40c18b2a856321dc26742639d2e1482040c3d7010103ce74582b081d703ac7b18f6509262b8c24c80f101e5029670a8d97197236ac5cc80a51d06098a16acb2907da0202169c2db02590ac673189b91cee12a45cb8b130561061e16a818716710b461f682a10bd503ce0798b3684f7354c65c8b231a8237c413d42b190d612441a98dd0841b3ce45958f4d095231541cc88a50ba22bf41b98b31041a3d041da428f90e60e2213dca77152209ea146c96b066d092e1f484de81db0fa416b820b15c6092c07640f581ea2cea144cf4f028909ee65c827b14ed09f61868569056109ee4fc8e1b0662033c1a842779e6e0512131c3511c3500ee59483df0075096e596802f06d9081e1f487ce83532bfc18341a784f610920c1c86b09220d4c63a40e98aee070a063cb991d2d008e17d8b168037006c59582890046098c3d3401b80362ca204acf75108e09da00dc01b018e025414740c784c62bc400d898d018e008c0a08c01051209f204ac263040e2bc44c68023028230044ef82891586372c04a844306460e441c183e8818f098c00d82891a4a29644c680230305006e736887300362cb42a0830d018e025412d839107020e0c15183f90f61031e59685410046093c1318235028208b43cf8289018e2b0c2ff80c710e6008c13181410f3e300457882890dc1031e1e6830d00362cb42a08023049e098c11a8141045a074c3cf8c01051206a44cd85a511ca031a00dc263040e2bc400d825b1e4d006e439820704c62bc41448dbb165a1504011824f046a050411681d30036031e13180231e45006e00d85d71e422b0c6ca899b0b461c641e6802304c6050411a801b1802157c2ab8185034e0e8c291835717aa031c07442898046093c13189fa84ef3ce40dccebd0aee06e2135cf4f165a2cac79c850f1d0d099e7378e5b18863a5c108420184022e62131cb2904c6263418680231899098e011827684b70fa42a142119cc633247498144837321a40dc415b9cb63af474b8e6317ca219c749878902b5078628981e0840f3b640118ded004630920fdc3f707d506e61a981b883d7131c1c341db8aee)))) (q (q (q (ReplayFast.packedGroup 6 0xf946a083bd092a2df402983c31b46365c60e8dab1c46156402e80010092015202ecf4d00e60174000804903a6074472f8b81011e03da02ecf3900ba0274070804503b22e6471381b901d61622039c98d164e396c5958f37147616ac11f81b909c1016602484ba80af2cb47a7850f03b5014619c834680932ca400084ae806b08241f2830d03a2074c5068b7f0fa608ac2a08bff05422e4402784a280633cdc5958af7128e0a2200ecd41199e32e46a9827b0092167a000c035164e0004594801d1a962bfc189808d165900760188001164e326401a87910fd22bfc00e88730e0e352c5f382cd14c60b94306844513320bdc2748a350fbe17ec1d988030c9e027c0158ab905b100ae26285a113fe174c192401d965200d459380010062352c1f681a516562bfc1898b2d0fa61fa43c8870700a211143ef801d177e00ac13280bd048e174c04b83a4805726641f682f709d209a41d9802b0455014601a800100622bfc59387070dea29c40d28b2b06262cb46a5816f165100ae02c80d4803b1c1c3c88aff0fd211143ef899b06262cb45918245196a290c609873f06d6160c69d8269120a0ecc11080d5096e10ca000c03515fe0002006c3e904a20b5c2c3808880032ca40188035015a2c9c72f800d003a01441868001005602741f48a6b0ad201cc0e582df0562015c6a5803480af0fa412880af061a036c16b8057003e3144139847f087a367c0b840af8336048406d405180a22ca412f8b2b099229ac16687910fd215a40a7824900e608245df88730146304c15e8e3b09d203c42134051859a1e4412d400d806a2c9c596800d00572ca46a5808c801b2ca42b48e5f0db639bc72d8cb91c2e000448982ed025a00745948d8f162e217c4328d53015e35046f880ad164e365c11c8c431a0e368c0188035165a053c1288b2b14c60374667822f046e13244398bbf0492097c7a782cd0f221fa479c8ee700e6028c609811502d23aa46b38909001a01447a38e9700560d4c7588c990e0e18344d18f490fbe12a44018c5502920bec69680f105ee365461984ff1572128463584c512ca113c15b884916f103c613481070bf60ecc45f87a5013e0d64252839719c903764b685cf054a0562057c0ad165a0074594825f165613240a7824904a22efc117823702f2028e5948d5907be04340518412811b15042c3851a803b2ca42b48b23006a0b34593801d017501460568b2b165a143c7a78e5f1e723b9c0188ea9121203a4758800d1d2d007659180350b7a1fa431885fb0396191a000c035059a00c40568b270f222ca40008579051a014412d8b2b059a007409140518f221fa459185bd0dde111c71d84e91326109c5fd83ef0bf62af455c82bb0c8e25640c3401d96561004264825700021e4413482f71b2a149c18c808d024e057c00e8050815b00d42a840a585d20aaa002cda3197235045be8d971b562c8c5cc8199014a0e6c00282e0801b333c6d18cb91be2363c53b800d036100d601a8b26812312a41cc81b680eb179c6fe406b9732098a024cccf1b2603d2023ccb901b900d60238b291332265c0488035008e26345968b2900923c442a0820b05ae02741f48587047604bc033835e806b2c8c232855500d6094401a83dd001300241144049965201246a084650a9501260188047131a2cb404886db1cde01d44c18f3917fa3b9c5948dcd1cb632e470b8b7d05da04b466588650a9615a47ba85791aa637c40568b290a9615a47ba83e9013a094404886db1cde373472d8cb91c2e2df4176812d199621940188047131a2cb42a08075177e260c79c899713322ff477386170c4a0bdc60682690bf610ec0a6822d0ffe2c5c3278c1d0cb2310c1938d07009102b6667831f0dbe3074621812b0a363644056409180ea011c4c6899b1652024478880ae81bb06d41858e46815f0fb459682a10a820b5c04e8473025d0246023898d00ea037453d898d165a2ca408c819c80933aa419580c2808f3b9c59480751b9a00c472d8cb91c2e011c79c817f1a0215a47ba8c99009239bc36d846510e6298c4a28b231a821bd45be87030e120bb40968ccb10ca02441e284e9165a3d3c1888c330a1e307456c8ad5188631ac68383f1199e0e6c6cc8d8f036a398c74b881103b610e2048c031165205fc2b48d010092298c37a87030e121b6c7378dcd1cb632e470b84651a822df4176812d199621945918b9b1eea157c2ab80471e723b9c03a830d012202bc0488b29006205fc2b48d010092298c37a87030e120c342bb8ebd0db639bc6e68e5b1972385c2328d4116fa0bb40968ccb10ca21cc2f28f75008e3ce4773807500a630746218d0710d20d4c6d184571d5224244dc84a901e22ca42a0825103be11b426140f19e9a06e462a8f631eca226424d823d1e8213ac290842a815f0fa416b80ed013a007c6198b17162230747548559121206e47a68541083e119c2924091965200c40bf85691a02012453186f5061a1194591870b173621cc0238f3900ea2cb402d83e90a82146c12885a7013a107c08f84830b5208b41c7838b03ee0b7c15184630462349c082811b11a5016e5968b290ad2340453186f50e061c2418686db1cde373472d8cb91c2e11946a08b7d05da04b466588651eea3b9c2a08053183a310c68380c312123aa45888b831e360a8c26140539c2e2df418840499652) (ReplayFast.packedGroup 6 0x36a40cc807d15f23a5c13389eb02b6253c4b482b280e700cc03d86db1cde396c65c8e170aaa35045be82ed025a332c4328b17183a310c6838ee70c2e173c7ba8a6310e62c9c64c8ac30c0e257400081d703121ea425e85b919d631445cc861b0f6e243c0b587bf04ce319c33589e515f20acc59c4055802a2cb42a0809d07d20cbc053405380022ca402a404985c60fa4018c09d01fd005659480151646014a00acea900661b6c7378dcd1cb632e470b80011b1e0b4c66588650ab20b6c0e981d100622c9c0eb887314c6268c0248ea900661b6c7378dcd1cb632e470b80011b1e0b4c66588650ab20b6c0188b2703ae01cc4c48ccf1dce00547ba85551a822df458b8d97183a24247a3807716563ce4287835301263aa401986db1cde373472d8cb91c2e00046c782d3199621942ac82db164e00c403980150aaa35045be8b17183a24247a381d71dce01dc79c83531656143c6cb813d15f23dd44c48ccf15b626345318c9916fe06bc03a8b2b041200040e98b7f04e215041f481fb05c6012c10580d9140224940cb808e80eb01d474186cd084a27a44f18c6b073606d474b8eb11e9212a443685d115fa0dcc5988f6d10423d0417d8d2d00fe390a03ac033013a01d2049cd531be2011c74b8eb11e9212a443685d115fa0dcc5988f6d10423d0417d8d2d1b460072024cb2d1e9a0abc4c486cd199e3b9c2cd8049165a26341db8a63055e1b344398c99158236ec04480c513b22be4077854480932cac79c80491eea15546a0800516fa3a5c58b8eb1183a24240e182d70409023e14e847a80ef022405c8076802b075c0e981d1029e22fc12f857f081e0d6420982370752162c1ef85d301122cac2648401135a028c260817703e21d4c29180151401022656d8ac102e613a44e940739972385c0008d8f05b6074c0e88ea91b9a00cc7a78089165601cc4848c1d162e2df44898d410ee61552039cf4f01122cac79c8dcd1b1e00c40398cb9006615546a08f751d521b6c7378e5b1c2e0b4c66588650ab2143c5938ee7011e03a402e8eb1199e02460028e96811f32e45be8d97006621cc4d186db1cde396c70b82d3199621942ac8b27019a033c2cd8b7903863ac474b843080a32cac20081d103a622fc0eb860100a20a4450083d7050616bc46740899972385c0008d8f05b62dfc7548dcd00662c9c0eb80891212307458b8b7d122635042c085bd0cc2180452586f310e6034408b8769078d02260188b270002075c6dd8af91dce260c51d8ac10066298c4398c991d521b6c7378dcd1cb632e470b8d8f05a6332c43285591e8e01cc7ba80770aaa188c2fd8513120a1c2c66789d30afe001456a87ff1d2e10bc6038eb106f622e47a48f65134e09da03aca5910e60ffc4d983ba80bb298c43988a7136501461388601012500c6019830d07d215dc75e8ea90db639bc6e68e5b1972385c0298d4116fa0bb40968ccb10ca15644348b23164e363c58b8d97183a24244dc80510aee3af40198ea91b9a32e470b80531a822df417680011b1e2c5c60e89091372365c1f4809d05be074c0e88b7f14c62c9c64c830d0562072c36d8e6f1cb604b466588650ab221a459181d71582370451d89831dce029c2b983cb117e3dd4032862315f21c2c20782270ffe368c6d5803116aa0174044809d061a0fa415881cb083e01d42a083710546117c2358025023a06f407383a511c619e4266827f035a0be2044cf4d0122148474b8005173233ac667405196563ce4268805100e7000402ac1d303a201261f4804880a33dd477380a7095201541358ec51d623a5c0288f4d028a368c7b18f651b560d6a028c09d083e0dc422f84670676014200ecccf04f6354c6a08b23197200741d784ac80bb3af45968f4f083e0244151852111a63a5c46d8200806312a41cc8f3700622c04067852116f2031a02ac4a903062caa029c00103a2074c1f48555009322fc20940359dce12a2019cb2900920e740008053164e075456181d7165200d447c89d300aa2b6c596854711f2074c0e88a0d16fe075c2a7821b0886283c4cd8b2b04561f4c027803305e6079424e40558002014c5938365006b00040eb8b2700a6074c0e88b29141a0cb459483e503a607445068b7f061a00d41de898d067e2d8414c8a010ae6059418b4035965a015401a40599722013a029c0010092087c72f8a7b16520004024821b1702340472f8b2703ae014c6dd8b2b027a2cb40e98d870456013c2ab821505420c341f28541077a0f0c04e8d37025e0e3c08f8e6103da07e437340539cbe29ec6e68e5b1972385c029891305da04b46658d53009200046808e5f1d522c9c58b8c1d1c46156402c86f70de635046f8805d063a3d345948ee717023af42bb88691b1e365c0e981d11a023dd475485570abe0c341f28a0d1b4636ac0cc8e631c4e121c1de84a907860e641998f39037231542498589113207f40e4815080bb397c0248d0108e20166024800100b2015459440598092084a02acb2d054215040e981d10436155c18683e517fe08ac5068be115c20f8402781c080a701240008b811a02397c5938053027a00040248b811a022c9c0eb81ab00a701246808e5f164e13740008049011e373472d8cb91c2e363c1698ccb03a607445c08d010436083c10a8e5f1eea3aa402c86f716523b9c37987030aae157c1498a0d061a)) (q (ReplayFast.packedGroup 6 0x2b340b1805a800b00040298b2b165a2c9c00a8a6300922c8c002899b080a101c007809910ee0b0c1628b0f049a1c243818269012e0ec4274825905be30cc427892f1199001600280491646298c0298b2716560054596800110e6003c009805f057e0b0c6fe82690075017e04c800080770bdc67b889f0a89004e0008b2b09a60a2c1e485690582286c12f803b029e0824207857f135a13043ff82ad0a4607c2002c001165a00540298b2b164e368c6e68cb91c2e01246a08b7d05da2c8c6c78b17183a0bfc531850f1e723aa47a78873001e39bc75585591dce00141e485690582097c01d80cb029e082420789ad03d63652002cf750dea0fc42f28ccf113e00144ff8e8d0e96076c00e8efc801f0fb43e9800f1bfa004c040404994c6014c5958b2d0de6012420088731a1501265968053002a017c4cb80178de62c9c3fb8a6300022cac14583c910e6155423280490582131c01b8359069604946728265002e09c43008c0d0bf1017e3798001058a026202ec3e90b0a0a041d5405b857215a408881610419015e609810e80a72c9c00a80511b761e544c1832880a309f400040158002005468080339652081a00ac01507d22ca200acb2d002a009438b8a7b00022ca42a0809d06fe0a8c5958a6310e60b7c4698ca905863b84134889f19ed0096000827d1651005671b800080171bfc25340018002002c10f8025019a0054593800b0fd200cc00081d700a221cc64c8aff059a2f9c02e870714c6183418a82e5088a17ec48285df146a1f7c3278189013e200c55c802a80a32ca400081d1016501262de8a4301a10096012800b1bd60124028800b004a0322028c025002a002c59382cd0002075c028802f09d206a2028c2cd014a2cac26481d708022cac56d8a6b15fe2634383836d07e61b3c0d3402580020754012404983aa0002012c03310e60054593800b0fd200040eb8aff059a298c0288015001600cc00080251646002c000821f164e002c0008aff002a2cb40d28b2b08020dbc383803314c6037c0244051862a0b9431885fb120a177c0a38107013e27fc130864280932cac2008a6316521fa410e81d103a622fc1ac84c100a2190a012c1d715fe298c1668b291b0602ec2228269120a087c0e88107117e0d643214015802a2ca4593800b1a96027400081d303a2087c10b83e90096009200acb2d1652002c6f5800103a6074410f805e801700040ea8b27002a0124594800b1a0215a409e400b8066000402480151a022c9c0eb8b2910e6326410a805312ba181c56188f918fe36545e389d315b22b542178057164e326401985130c4a0bdc2d984d50015015e531805593fe174c025405380661b6c7378dcd1cb632e470b80011b1e0b4c665886505b6012400a8d01164e075c59485691b763ce45958f751d5215640298ccf0aaa3b9c6a08b7d162e307448480571d620242029c0330271012600a8d0100022c9c0eb80551586073401986db1cde373472d8cb91c2e00046c782d31996219416d81d303a2015400a8d01164e075c59680531eea2ca40ae8ee701f23ce42aa8b231a822df458b8d97183a310c095804900a63dd400081d7164e00cc00a8055165205746808b2d1dce03e479c86db1cde373472d8cb91c2e363c1698ccb10ca0b6c2aa8d4116fa2c5c60e8c430256365c561860712ba016c30b8997133202741f486251622137c5458da3107636ac2944049999e012202acebd002a34040008dcd00661b6c7378b271cb632e470b8ea90aee014c7ba887303a2074c6c782db05a6332c43285590aaa01945318b231a822cac79c8b7d162e365c60e890900e62ca477385570abe01d40198ee716523aa4484887300ca3ce45958a631eea15dc75e86db1cde2c9c72d8da31b5601ac7a6850f00ee01540794077861a15dc75e80330db639bc5938e5b0a82143c0798b9907d2147c1378cea80d73af42bb89b9095221a426888731eea025462a8f631eca226411e849b1e8213ac0354075999e03b404a80f300923d32039c0331972385c16d85551a822df458b8c1d121221cc68080651e722cac36d8e6f1cb60b4c66588650ab23dd477380c28093011c02482ea80ab313c5cc405399fe00560198b270002075c00a86071586014c47c8b7f165232644398a6313a62b6456a842f13fe174c2e7804a80a72c9c00a8ac30c0e257400081d710e604ec01988730002075c59380151652373436d8e6f1cb632e470b80531eea15546a08b7d05da04b4665886500aa333c1f48b7f03a2074c16b841b1b1e064458b8b2b1e7230746218d0700e63b9c0028075013a0fa4012c0ff004a15ca03acf4d04ce081418680a7067e367c4d4407380661b6c7378dcd1cb632e470b80530aaa35045be82ed025a332c43280011b1e2c5c60e8c431a0e075c593801516fe2ca402a81911e722cac6cb81d303a2333c7ba8b2d1e9e143c0248d531be2011c773826680ab00cc36d8e6f1b9a396c65c8e1700a615546a08b7d05da04b466588651eea21cc5938c990002075c00a8b291dce2dfc0e881d31b1e2c5c6cb8c1d1886341c0c88b2b1e7201546d18dab013a0fa403983e9013a00cc03d86170b9e298c4398b271586181c4ae800103ae03fc36481890f5212f42dc8c510c36243c3e086b10cd219ac1cf83b880e73d3403987ff0fe61604364857f1aa628043858df103fe) (ReplayFast.packedGroup 6 0x2a003c2a7165200240038b2d11fe298c680856911fa319c4398b8b133633dc52288f90aaa2c8c51785a90c2e146a006c3e9040600c2004c0090e160034596854116520a9c2b48555164634045318a2f1656080c03882f1165a150459482a70ad215545918d0114c628bc59582350abe155c0c2830d04a202742d380b10b7500261538d0100122ca42b28bc70ad204cc4cb800d165a298c517855516462cac06f88731a1616a428d830d0a221504561860712ba185c312807918ce264404f84c3049619cc44883d2801b2ca4153856500122b0c2b48d0114c628bc59588730aaa2cb42af855718fe00343858709181a2ab449a80ab0026038c105400d80122ca41538873003615a46808a63145e2cac2aa8b23165a342c28880df0216082c07185a90019002e0aa8c6680132ca415385690aaa2c8c5968d0114c628bc59582030abe155c1e680090e161504186807114ca004c15a82f1000f006c59482a71a0215942b4855514c628bc5958b23046a002438583cd061a29942ab855f165a004c15a8ebd0aee01c42a087071b9a3aa41018d41167a21cc36d8e6f1aa6001c01182fd183a21941ca800f1a02298c5178f391656155459184d31212121c268800a801f01b40088043001d004e2a08b2304160034128809d0042044c08f80b1169607b426680e480132ca41e682a70ad234045318a2f165615545918873165a342c06f85a900120c34532800d00262ca415382528027004401f825d052e0fa46c440119d7a2ca459682a70ad234042b2801b14c628bc59583cd061a299400685770a82396c75485551646354c1ea8d41167a08d479c86db1cde3b9c6a58dcd199621941ca835305ba12a44dc8909183a008c003c0070535003e5918235053e00b2006c54105ae02741f48012801700d416e400994c628bc2aa8b2b07d2050a003cd531bde02145a440059402164a000c0010049000e154800680032c9c0018b2907d200144c6870700022bfc18d8caa800700140008b291c6e2964186898d000621cc2b88b230282002c2b683330dea0f3c5cd8b2b0e121d2c44f88d307d202da001c0030de600141d64003964600140008b29001a08644c680030572154c16a856d03662f72001c005165208644c68a5b0002000c2b68bdd1206241435886d50592003a001cb290432001400080030a9609340eb81d1016a099404480091655003e01787931b2a015c1f9400d9dce2ca46a98cb91a8237c45918dcd1c2e244c1888c1d07aa368c00280011d7a15dc4c68e37061a39bc0a98219001615b40078b29001a002c2b680011c6e18ac3168014801f333c16b809d07d2026405a82c5003e0234384870318663d346c7800f1622007449f8ea90b1a00441ca848d002d00560028a5b0002079a006cb29000a00340058302801b2ca40028a5b0002263471b800d001615942b6801500560054000800b165215b471b800505e900ae04c8873013a0fa405a84f1171a0b7c04688511e9a234c6c68032802b0004006800b02ce0a2c594830d1c6e00144c683c904d21e5400a8b29001615943ca85fb04d200340b3856d000238dc1868005131a2c8c52d887309e200ac7708f4d00660c0200ac2d70132094404e83e9016a0b0c025801f00c20054031808b009900ce0008d5307aa32e470b89130622373460e8e3702a615dc75e8ea9072a39bc7738d411be22c8c6d1800518863a0424384a9073205b4248828680570f24161889f053e2e8200bc4871d8a055c248839902d900360008b291c6e00144c6800b0aca15b408480fd000a26340848ac3061a30cc0d18bc717f60f642a385d90daa075c5c68709010e21443cd8915001a00144288ac30c0e296c2e78c810dd225a463d80170151003600683e90445005e30380050891004636d8e728007004400140159a021022009c35f025d003e6c78cb91a822df46cb8b23008e2c9a002c005027e0002002cb271652014453d80510002005400281a516560a2c269800f17ce266c22289971332005400281a50f222cb416684e91bba004a007cb2d002a00140d28001001d004e3f487910e0e2bfc3ef880314c618346a58b2b1932040443984c50bf60ecc4ff84510c9e027c39e8485081a00aa005c00100650016594800500023404103400994c60f241a5814d058e00f443989ff11c6040a002cb29164e2cb40058005002a23e401d800901822e0c4cd8017164500260098a6300762c8c3798005002a094447c8bc7165a002c59580010bb2012402a8015000a23e45e3803b1646004c02985d9009209445618569001200dc2b4800104ca0d8a004c2f71b2a075c25a800880ab1b5417b82650b6215141b0854102f60a041058a010b0e08ec18480670f990126055884f0091014e002801500762c8c47c8bc7165a002c595800112ea0174029401380762cb4005801280a71bcc28981e10da9004e59183ed1656000400985548077014c5318015000a23e402d82511586181c64c88731e2200ec3ca89d315b22b5400a842f00a900ee00082f7007609942b48037033d00ee4398a630075016e002801511f22f1c5618d951706032c2ec8c7f1715014e0008b2d0016003e0078b2a8017001400a805311f2230400583a71819002e59187f70015014e00a800511f2260c460879501960ca2002c0051651012628980d28027100415c8569098e))) (q (q (ReplayFast.packedGroup 4 0x21946c48d9f072a0a5c4d483531e9a1b8c005400d879a0d52005c48f1b4612a40e74009808616b2003c00916462ca400383e5165a0a9c2b48d01079a0c3471c806516561f4c006800b14e2020c4cd800e801700240068007165a2ca41538d010ad20f341f2830d1c72019459587d305960024591800d00322ca41538d010ad20f3400383e5061a38e4032800b165500360098b29054e34042b483cd000e0f941868e3900ca2cac006800916462cb400a899b080e11845d3801105dd00560098b29054e34042b483cd000e0f941868e3900ca2cac0048b23001f2cb45ff800e80272ca41538d010ad20f3400383e5061a38e40328b2b165a004c4cd840700220c3a009cb29054e34042b483cd000e09e2008c00716520a9c2b28d01050a0036594800707ca078c59482a7000e00246808569079a0f941868e3900ca2cac0088b2313362e9c006401196520c341e682a71a0215a400383e51c7201945958a650012002c591400f965a1f4c150854100e237f42398d87172204c402782e6801b2cb43e983cd164608d4150854100e237f47308d8717222d1c0278f0e80172cb43e98541040601c46fe8295141a0162004cb29054e052a003c2a71a022ca42b480090016155459180070072298c5178b2b165a01c4006400b94c624ac4818905124e) (ReplayFast.packedGroup 3 0x1c119400396520c3459482a70aca001c4c68a5b0ad23404280813d1bd61bdc591870b0e121c0c11a800307ca02fc0c08109031e2c446338c4103ae10641368a15174e08b42a382a306fa026c0f487af141a091c01c804f01f5000e0038b29054e15942b48d010dee1c244c68a5b00d22ca41538007131a15a468083331656296c5cd8501164608d437b870b000600a402283e9013a0944070400396520a9c2b28569000e1404591801b1a021bdc385823506660f3c52d898d173601bc439813d16560f3403880091cb629942bb8ea91dce3ce436d8e6f1bd6373475e8d5315c6097421e8d8f0552000c0068ccb0762)) (q (ReplayFast.packedGroup 2 0x2c9c0008b29061a2ca41538565000e26342b48d0101ae2ca41538569000e296c4c68d01173600242808b23046a1bdc38580030abe155c0208007054e34045948569131a1bdc2808b231bd6296c0048003001602845cd82350e16003401c8004801b0f340368f0f02f9002e594800c80132ca415385691a02) (ReplayFast.packedGroup 0 0x3))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 19, ReplayFast.get4 done.1 0] = [0x808000400a00000408000200000000000000000a000000890000044000000, 0x808000400a00000408000200000000000000000a000000890000084000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x808000400a00000408000200000000000000000a000000890000044000000, 0x808000400a00000408000200000000000000000a000000890000084000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 19
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a00000408000200000000000000000a000000890000044000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808000400a00000408000200000000000000000a000000890000044000000 (by simp)
  refine peel_all [26, 30, 52, 55, 59, 85, 87, 157, 175, 182, 205, 207, 218, 235, 243] 0x808000400a00000408000200000000000000000a000000890000044000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a00000408000200000000000000000a000000890000084000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x808000400a00000408000200000000000000000a000000890000084000000 (by simp)
  refine peel_all [26, 31, 52, 55, 59, 85, 87, 157, 175, 182, 205, 207, 218, 235, 243] 0x808000400a00000408000200000000000000000a000000890000084000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
