import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c23817) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22644a889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d63346588b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10e1ed)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xe21b43282d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa33462845)) (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c460881)) (.fork (leaf 0x1422744c821) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0xee1d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1181c7)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23646a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1a432825) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a899) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bd)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d432855) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2b44682d) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf617c2d81b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b43582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219431845) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b21642b819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc33857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4d897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678c7)) (.fork (leaf 0xce19431843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc59833) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21b43584d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10d197) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc4c839) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b5)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b633c6588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1151c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021e42c839) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21642b849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x13a26c4681d) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842c851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1e62d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a232462889)) (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1ca1a432825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da39471865)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b899) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1b434865) (leaf 0x124818))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca31461845)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239464869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446788f)) (.fork (leaf 0xd619431843) (leaf 0x122814))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1101df)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b634c6589b)) (.fork (leaf 0xda1ac3282d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c234466851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18ff1862e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee15c23817) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22e44c889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c658c3)) (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b45588d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf61742d84b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e434859) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61bc3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5)) (.fork (leaf 0x1c629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x105603262))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a631461883)) (.fork (leaf 0xc21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e859) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744680d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232463889)) (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1021f43a83d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646a859)) (.fork (leaf 0xf61ac2582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219422825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x133836))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d42a835) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xb614c2581b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0xca18c22825) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a31461845)) (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23a472869)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc78881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c619c32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d633c668cb)) (.fork (leaf 0xc21742681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfa1b435865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12222408809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x114197) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea39462865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d44c839) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b9)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d893) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d633c6584b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf617c2d84b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde19c27847)) (.fork (leaf 0x16e29c4b837) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xf21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10614b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c32863) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1941a825)) (.fork (leaf 0x1762dc59893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc54839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf21642b855) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0xfe17c2b81f) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778ed)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x73066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1a432825) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d639c71863)) (.fork (leaf 0xf61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xb215c2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21e434865) (leaf 0x129822))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e478881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xe619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021c428831) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62b45588b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5589b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18c7112ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1101d1)) (.fork (leaf 0xde1a433863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b633c658c3)) (.fork (leaf 0x10815d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1161ed)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1b61742d853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021e43a839) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61bc3686b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61d439853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x20230440841)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19231c62889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235464859)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bf)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c23827) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762744d81b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45682d) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e31c61847)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0xda19431845) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21642a849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6388f)) (.fork (leaf 0xce19431823) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c437869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b43582d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x111197) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d454839) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b7)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d633c6588b)) (.fork (leaf 0xc217c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x420740c815)) (.fork (leaf 0x17a2c45688d) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b617c2d853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61b43582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x87)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1c61cc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e18d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xb215c2a849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374668c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1161ef)) (.fork (leaf 0x19a2744688b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b616c2981b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1a432845) (leaf 0x124898))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023f478881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3446784f)) (.fork (leaf 0xd619431823) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x116a2b)) (.fork (leaf 0x1021c434831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234466891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12681c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5989b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2b3)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ae15c23817) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c678cb)) (.fork (leaf 0xc217c2d81f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0x1b61742d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021e434839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de37c678c7)) (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11718f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631461883)) (.fork (leaf 0x1b21842c857) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x110a1f)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842e851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744680d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43685d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1111a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1942a835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1101ef)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b616c2984b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61bc3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca19431845) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4d897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0xe61ac32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e638c69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021c436869) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19e3346588b)) (.fork (leaf 0xba1542681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2bb)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c63867)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba1540e815)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61b43584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61dc39833) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239c72869)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be344678c7)) (.fork (leaf 0xe619c32863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e2444788b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b899) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xb215c2a819) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3346284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744888d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x107151) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1111c7)) (.fork (leaf 0x1b616c2581b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021f43d86d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61ec35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x79072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ca1b434865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0xf61742d853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3446784f)) (.fork (leaf 0xe619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c63867)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762cc5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6e47488e3058d0e6625785f8872f18b42f6439392aa0e4a1cac98b130a2daa1c9c959058d0e465a9862d014a095a1c7c6df0db62d3407c838d824a049c16243898bda0e061df83bd05750df61d783ab05750dee1d983b105750de6802901486370c6c72f4377863639721bac31b1cb50dce18d8e5886df0c6c72b42fb85f635d21b6c2fb1ae50dae17d8d7086d30bec6b7436785f635b20bec17d1acd0d960be8d6486c705f46b1436182fa35821afc17d1abd0bfe17f8d4886b70bfc6a3435785fe35121aac2ff1a850d4e17f8d4086a3002c69c434f8626338a1a6c31319c10d2e1898cde86930c4c66e4347860a3302185c30b19610d161858cae861b0c346514317861a3282180cc93062e0c046424343862e32021a0cb4710890cfe5a58764867b2d2c35d433b968e1aa2178cb4905e10ce642c8a18866f2d3c0558499022d0cd61dc82ba866720f4515886e80fb01f415d433182362d3a197ce711ce6216a18dce530002395218ac1e116a100ce5a7811700660472187c08700fd0c264f189e5057d0c1e58b8a54860732e465d80978dba025c5ad40af8dda02bc5a942ff9a7a0b4469f417d9ab635740bdcb5102f605f45a9876316b90bf66a58bab1a990bee6b482d51ad50be63898b54821734a46938cfb174633f207fcd1101fe344a005c00b1a46344468981a500160c441898d230216334c6718cf300160c4c1828d23021634946848d0b19f633f46778ce1063633420d2cba119cd042e6898d1119922e64665400b865e042c1898ce50622335c1878cc7061632dc0d282fb05fa0bfc18182f90016404c8088c468017002c62a42f985f2318a181c30718d90bfe1818c7a85fb0bfc64542fb85f6326a0d2c3091951042e1898311060a0c2c1868cf719f2339c6718cd319aa33246658cc31962328c085830105fa320c6428c7f18e60694638410b99263234647810b06290cbe1898311060a34346878cfb19fa0c646798ce319aa0c6e6608cb9172232ea18cccfd19f62e7c6734317862e31bc1658c70862f0bf463943158e6a2d3a189ccd905a6336a188c305061e3312182c31106260c1418082fd192a325c6478c83190a31fc639819118e10c4e1868ca486230c2c659430f861e0c341848ca6861f0c2c65a430d993a000c64f430b99560b34656430985f60c1464c42fb85fe0bec64442ff86060bfc63c4303860e0c0c6354307860e0c24808900f18890c260058c52860f0be4630430585f60c0464342fb85fe0bec63b42ff86060bfc634430386060c14807900d18850c160058c5086070be462f430185f60bf463a42fb85fe0bec63342ff85fe0c04806900b18810c060058c4e85ff0be462e42fd85f6319417e82ff2012401c61e42ff8016312a17ec2f918b10bee17d82fd2016402461f42fd8016313217dcc5b05f32d2462b400b968a3122004c00917e6002a17bc00917e2002a17ac00917de002a176c00917da002a16cc00917c6002a003c0091786002a002c00516f6001a16ac00516f2001a169c00516ee001a001c00516ea001a000c00116e6000a168c00116e2000a166c00116de000a165c00116da000a163cb4b168e2d9a162cb49168a2d9215fcb4716962d8a15dcb4516922d8215cc00b1682002215bc00b167a002215ac00b16760022159c00b16720022157c00b166a0022156cb2f00150aae594800a85532c1c00542a7960a002a14fcaa500150a2654e800a84d727040054265937e002a12ac9bd001509464368006849721ac003423f9052000a11ec76f000d08ee3b6800684731dac00342378ed2001a11ac745000508ce3828006845f1c0c003422b8e02001a113c6ff000d088e37e8006843f1bec003421d8df2001a102c6f7000d07463698002839f1b4400341bd8d9e001a0ddc6c9000d06de34c800283531a5c00141a58d2a000a0c8c6930005063e003868f00090636003868b0009062e00186850001062600186830001061e001868100010616001867f0001060e001867d000106060048677001505fe337800882d719b400441698cc600220aac6610011054e3248008829b191c004414b8c8a00220a4c6410011051e31f8008828b16e400441438b6a00220a0c4a9001104fe2538008827b1294004413789460022098c3070009048e1828004822b0c0c002411386020012087c2ff0009043617e8004820f0bec00240ed85f20012073c2f50009038e15d800081c30ae400040c3856e0002060c2b5000102fe1598000817b0aa400440bb8322001205cc18f000902de0c68004816b062c00240b383120012058c187000902560c28004811f060c002408983020012041c17f000901f60a6800080f7051c00040798282000203bc13f000101d6061800480e703040024071817e0012036c0bd000901ae05d800480d302e40024067816e0012032c0b50009018e059800480c302c4002405f80f2000202ec0730001016e036800480b301ac002404180d2001201ec067000900ee03280048073018c002403580c20012019c05d000900ae02d8004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc3237cc0cd19cd1bde18f832505751bce06a80d305751bb65a881a102e60c52375cb5102da07bc0f546df969e0a740278116888312ec15d405b80b600d4220411d823a2d3a36ecb4d019604ac07946d394ba308c52a46938d2632421a5c34b1a35182e3058fd88da3182c7eb46cf86963472181c303197907960f28ccc8d9b2d4c055829d04ad1b2e4528b5688e32d6c2388b57107e24e2364cfb3151a3ed2363c2d30db2259c38346c59bf61f946fe46bb9e2e256c78c46b991521a9c01f8b4c8d6f38e41528e368d6b38247058dfb1bfa37bc5e08de68d673b1c4758ec88d5725845b546a98fa22d4a34dcb4d01e22e74077469985d6147a34bc1790a391a565a9825f04ae1474032865a80af015c3598b4e8cf729b4338466d873619ec16341e983d22d4228cc17516a110de5698acd16d50d464ab895316d50d362d081990ad90d1e34e88a286331dd43be82be86272c9435542a596aa0c4c1528b50862720745a7431182ca1862182c43712b62d6a17fc77f0f020afa17ec51916b90bee2d3866c82fb2d5c43a8a6b115504865a9875f0fbe1f5207fc911121a0afa07ecb4f06622e5c09040d7883a10645b4400b85fa1a5417d817d0616356417f834d068e002c1828311062634e46938d3b19ce0c6407e8ce71a52349c65c8cbb01ae1c9c5a640fd9982335407f8ce71a52349c6648ccb01fa1cc45a740ff99c633446708cf51a1203fc68f4347868e33bc1a8810b1a090d361a8810b069a3424690800b1a751a563428d8285fb36546c9869505fa361234ac30b1aaa0d941b6835b8d0a3602185c35b0d2a0d2c690830b069a342a34acd370696346c6888d131a6a34a45d28d2686970c2c6838d0506320c361808cea86170c041a38cf086030d2c34a869706160c3434983008d2f0c0c65f469583ca333a349c693169e32343598c8e8d27323402b8c8e8d2339140038e468d1f39fc0028e808d1b3a344498e8e8d171a2c5a78f49093e3d1a345cf47136a3d22344cfa90c0a3eaa305cfd50c163f4a343cff505ee3fda1a7cffd00123ffa1a6c34719ea0d3c0f2831119a50d1e1a6868706060d1a343c1e519a10c0e65c8303169a024c65d46859aee2d543c18d78865f39cc1978b5d05de39c212bc25716a51a0e5a8859b0cfe0f34340c16f03de07a233fcb5103e601241e142879bf60a1c6fe41e5999202b466541e196a2078404481e48cfb0b9418f82bc8cf720ec45546799332265c5b546778fc21f7c1cd4673961629c452b467194ba309452b464590ea29ac52d427391d62d5a137c27304de2da2051cb530c8a028c162466f9e2e3c642b8896516b50cd61da833484c309845a940ed881603b4208466d85d61452335c9cf13a20afa333c20904160aea332c19902ba07bc0e34663841601fa330c88511160afa02bc05716a1197e2bc84b909ed197625884f90cb7149c29482c4899f133c26682ba8ae715cc2be8b688cb323d447f82c68cab2d6c41f8989121e2b54324c93116b5191e30384b70bf1191612b825d011e09a613482c48c87024407846419f1a28bc7c7463f92c6259c1634639980e260a319c4af14aa27745ae462394d621ec52b4619848a2e34124460594ea2d5a2edc15f08a91756294815f09f917365ae82e30a4e172e28f8bb10a3112d61d284b48b8726944d68b6a894718bc25143ff92460ffa2e0caf715f62d741fa8b528b7b1eb43d58879057d16ee7ed863b1fb916e65ab839b058e20b4454459d8b3216722dbc87b13c6295a2dac8350c2e0f422d9cbaf03cd16be3f78b6a8b5b276c4ec82be8b5336c46e345a39bf609b46fe459d85d60dc22cbcb5d0ec2161a2cac831126d047e08f8b4e8b1724e45ad44f1895e13c21f4caeb07d108be5a6822f044e1cba2c4cb5103d62ec41e1458796ba2be41d58585943a307c510457f8ee615ee3a787468aef3ef41768fbe8ae33c5c2108f188ad72d3c2b1c29d024115860908b4e8abf20ec49c455d874a17c208dcaeb15ea119a057cb4f172a046a056c0ad015e2d3a2adceeb1dfd15467a982d91ea914367ef850c898b13145ab454f898217b229bc7db16a514d625b85ee8a270e6c45445118e222d5217ac2f51fd1143617a8fe687af0f5c5ad45099452289c5b5450390fa228a278c6070bed13be2fb8bbd0bd913a650f8b5c89af2d4c4eb8af90ebe1f4c11e8a2489a32be43af8a18898b230445e88a4896b181c2f844a98c1a08342f944a78c1a17ca219c62d08650f5e1ea8bc907ad12967c6852b1f1d128e10685f889372d5c4518c2111410bd67f182f51fc9123e53988750ef2296223fc7b90f6e0afa23ccb13166511de5ab88e714ee2292153cb5308da1f4415383e995ea2daa127c17b049e0fa223ac873080d07ae0f58b5088db2d4c3ed8c150fa5119e47288e716d5116e42d8b5c87d30fa45a94459909e235a22ac4fb179213f2219c20d086511361848a60888305e42cd81ec887f236461088d6886b2d5458c8779100110ce30485f48813146c5e7851c880f24644d3898288032d4c3d78af90fa10ffe49082be87fb21d452c43fb964221f452c43e98f5e0fa21fbc4f709fe02d429382c487eb2d440bc859b06290fa65a98afb0fa10f7e0bc8514879b107c20d82c4878707945a843c180122c545488af116650eee409881516d50ebe46d8c1f11bd0eae4ef89e1057d) (ReplayFast.packedGroup 6 0x213c3a34841932a2d5a41cc84116ad20d67918f250ae23c2c7768ef6905f2d6c4c4864890572d3407c8b8f01e520a604680f4904f3db47bf436b9ec63cfc1b548259e363cb240acef31e191e8e7798f068f1b3b3477147899d423ada348cea11d791a36348868c8f0f380470b47839c0238723bec6ab1bd51d9e6ea8dea8d6f37546f846858d0a371a1a9c3531b451a3e6c48da286df0d4c6ce43559b1236721a1c32f0d6e3b3a197c32f0d1e3ae2197c32f06860d541b78e68865f0cbc75143438ece0d0c3c68e2e8ecf1b0c3c48e188d871afc3c38e028d7f1aac3c18dec8d571aac3be8dd68d571a143558dc88d13000442888e1112a20aa342c3670d0a36ca1b3c35306ce367a187c2cd00260dec187435386be0d4c6c54597830e060c2cb457f85a227543db857e849f02b4152824e85ef205417b899914fa2b94596468795321b0a31ecb030ecd182e59386be8b632c94423439f8b620e7a179c63d05e50c0618087a286070c0468b83030d1234ba1afc30106be1a1c68c45778aee182a3c7c78f0c151e4e2bb879290471e3c3c948219f163e6a40fcf891f3520767c58f98901f3e247cc48019ed23de23ffcf691eed1fee79b83748fb73c5479447d99e263ca23ebcf151e4d1f567898f268fa73bac78047d19d863b623e4cec51db11f1e7618eda8f8b3b1476d47bf86d23ab218dce2306351ef6712831a8f7737e470647b59bee38323d9cdf91c1d1ea66e78de08017002c6df47a7801636f23d1cd1706bd0c063d1830119d91e8e6748d02869f3fb41a7436d9fd60d3a1b2cfed1fe10d6e7f58ff0834b06946d34317834a3692005c1a5001636a2185c3171b1906963d1835b06da0d940d2830b1aad1e8e18b8d908f2b0c5c6c7434f9fde0d3a17acfe105e9182e7e8860a8f273f3c30546d19f9a1b423c8cfcb0da115de7d385768f1f3e942bb46939f461a4a345cfa10d250dde7cf837686eb3d141ba43739e860dca2a8cf410aa21a2c7a645518aa23d6235bceb50d1f0cbc74f43699cde0da21b1ce6d06c50d8673583608d1b399c1aa432f86de1a343478e65065e39d2347c68f1d051a363468e90863738d418d43499c660d221a2ce3106891a46716834286df1e341b786911c561adc71d46918d2239223c6ce150f1337fc3c3cde90f07374c3becdc50d5736bc342cd9b06cf0d4c6c3435f9a5a0c0a1a9c6890d0a0d9c1af8d4f1a560d4a342c6851af51a2668a868799d233fa0f2cc7f03c90de663e81e4869f0de41a786871ff50d3e1a7900286f30de434486871ff11a261a790008aef15dc7dd86891f6115de2bb8fc48d271a4c7dc86891f5d1a4e2bb8fc286ef0ddc7db86891f590dde2bb8fc086eb0dd43458f5086eb15447ae437386e61a2c7a743738aa23d6a1b5c36b0d163d2a1b5c5511ead0da61b4836b065e39f21b5c68f1d150da63468e9886c70d8c1b4832f1cf50da63478e8886c71a3474b436186c20d8c1978e7886c71a3c74343618d1a3a521aac35506c20cbc73b43618d1e3a121aac68d1d250c6e18d83550d6e390a1aac6911ca10d261bb83490d6e39021a4c6911c9d0d161ba83450d6e38fa1a2c6911c990d0e1b983430d6e38f21a1c6911c950c5e18b836b034a354c1b143178d0a35fa181c30306d20d841aa8d5086071a146be41e5869207941818345062e0d0c34946a58d4a00fc5a6449f936a127c5a743898c560e22331c2cd014a198a0a7c2d1034205cc0a7466f9e2e3c6433786aa8ef700044418851105511c623584708eeb0bdc5858b2c80ff0b34042807e8d3329cc1fe467d96ba18ac34c45db800219f22dfc2d1096605640a74591859a031c052807e8af70b442bd452d859a198a23cc5290bb50026004847886670014199437f8b220bb4296837f0b7d1dc62088bcf08251dbe0318073081d1db620a8b97081d1dae602898283270b54294816f03de057c0c9476983862e9c0e247658bea2f842f840af815e047a062c2d30189145628a8b5c8ec71f645a947578faa2d4a3a9c7d716a51d3e3e98b52800f001c41043d187a22d6a3a3c00110551d161768aa68e87286c5ae473b94462d7239cca1d16b91cce002886e8e6328645ae472f94422d72334c2f70cd103d607a8b4c8e531cbc5a6470785a61c1a393c93716b50f064d683c0867f05ec19f42bd80020af2377c0ad16961bba389c93516b51c164558b568e0722a45ab44ab85a2053a1e7c3cf16b50f4e1e98b5a87ab0f545ad43d987b22d6a16cc2d909551c06166807e81df03bc5a640f981f22d32078c0f1169903ce0798b4c81ef03dc5a6402d859600b20f3c1e716a1145e28b8b5c8a3f147c5ae451d8a3a2d7228dc51b16b91bfe16a81928dfb0bb42df41e383c62d42037c00300dd1bee168874684b7096c5a9425d84ba2d4a12cc25916a50ac600382b084bf097c5a946f991462d5a367c2f7165919d64538b568a6320045aa411982322d3a08bc117169d0d5e0048674869714b42988b68861b2d4c3ef846c834b0d5c0d28d311a6634a4693810b06960694698810b1a4e34a4699873f1a26345c680830d05f2339a1a5cb4d025a2d3c6888d171a020c3438f8ce6834b1b3c1a58d131a2206941a58d110df61b3c37c830d1a0633a41a481e506060d1418b8693068631f45c08c7e8df70d2c68886cf169a33f468086f90619069667d8d01034a))) (q (q (ReplayFast.packedGroup 6 0x7943be46bf8d92079435f434383ca1b244a983431dc50dbe0f286c906dd2a360f286c90d86385a342c6c903ca1a121b3c6c903ca0d9a1afc6c903ca0d7a085c6c903ca042a355c6c903ca1aac6f847a980161ea2411c379104515de1bc85768f270de43c9469386f21a4a345c3790d15200649c88008fff24e43ff437392aa0dca1bac9551e720dd2544c9391ec92a1649c8f6685af20e416b8b5a95072d34093803701f12a06386870f061105de0bb84aa94ff0ba420547f5858a196c16784f88077070401d81c68fe7168c704445b8fea1fcc16342ef85de116a53bc0f716fa03d253ac85112d929c62cd8175062926365a780cb02391096212810f058919264c6864894df37ec1428dfc885b1ebc21a4425884a10b45b44a638f5e2d4a39fcd290e7e349a181cb5b1dde15c41814a5d96a618d40bc825894a307943648d990d09293e5a680f3171a03da4d5c6171355293675d8e9b1d4928061bc8f87140220843c9868b14970bd43c8850d148d29263a78c0f0d5127c65ae8a8b0e6221444f8430190321eb418049f190ee268617f8a5490ef21c443b82be863329cc18c495d8e3e1c2c41547a794d6297a005c6c90f4e002c0fb8d9680170c5c00549399ebe132c7b046c99a9605946a643798d922d7449c8b5083cb2d5c0f289f1169a1a9c1bc495392a625745ad49559e7a3cec4d0895516ad26864d08b4c948f3fcc1a74a458b321452521c0310af228f60b181c0808f011c017802c85f70bec5ae4a398c5613c251aca3b14720b1a2d5c5ab0b362962516c47308f62da2242c48508c523ce4ee88f3058928ae57c89d7158d28a62d5859b14bd212e171841b0ed920b6416884b0e8d289e694812d1a4d28965a685290a4e196c1c6802f1055288e23584628e370bac24684148e2f1c5c38d82be924b24945a9405180a21b6a510cb17139a2b1a36dc0310059192636d8648808b00bc022802c929f123424f839b129e22aa50fc59b0ad926e653589b88eeb29bc3ba4a1d8592286e17382bc934326845ab4a198cb6102204ec09d0101284e05c82c4929b2d5c1cd894c907b2d5c1cd82c7107a1c124a5c94b0e09283631685f88137026c0404a098ade2da2502c17b0a390026579800887cb0f941f1852c926f3e1c410893714033e547cb84a51ef63e024d5c091135527f67c08f90840736ac1018dac93f32d740b78529081127ce6fd87ed1bf9184630886688dcf24cc29643039dee3c2c78f43018dce1aa2085c30102160c0a4f8c379007e07924f6c2d3073527ae7528eba8f2f36ac3cb8dac93cf03d401c80f093bb2d6c046841f07ad07de6d581f71b59270e78b84311e312706162885f006e23d24dfcb5d05fa2f3428e49bd9ede3e024ddc89511b926e6302897a936f02b435449b59ba237624d9c03111e926ae0b18242933f18242fc492b91d224aa4cec11f01da0e324cbc127169d088e1118536932b278c4b649819bf61fc46fe463f9e2e18fc78c422384460814389497f8b021bf24bdc16309f908de3a982370d510026547800892eb29cc52b422b8b1608ac324497385d214524b6c8310e8d25a62d58b5092cb0c8c18e82ba92c3027c06248db91b6307446e495f8092078a4aece6105ae398a4abc2c90575255679d885b1e79254e73088391cc524ce2928932929f127c24883af0d622d3a3f1c7dd0fc525264a48b5c929b0b1c336883b12972fdc381455f92c6157a47ccb530fbe23e20becb57107e05f24a4c2e90a5925062d283568fc71f8c5b5493f9e1e3c8a040c0810e012216029888486330c6452b493d90b22a2c4704305860a0b1249ccfb30b563ed249bc8230d160bd43c8835b0a1a0db249aca6f16d524ce2918b689263213c41989cf0e8d24be3f082c6924f249c5ae492d9bb237ba495cb570d4229cc494c6cb183219d2493c5230b261472492c7e10dca1d4a48fcb5714d6242e41f81cf8df2073c38249038c1a17ba480c579069923fe5ab86a314f61be22c6c58d0ad923f636688fb02f61cc247dcb530c6a05e4366425d819e034415d425b84b62ebc12e48f98ebe1d8a236c515081605ec056846c91ef2a1c5328a5e91eb070c5d481c891e72d6c167841b07b11fae31784ee8fcf0e6c3f587e691e3084c108885684c32d4c133816d04c123660ce82ba8b6b16d45ad48d58922032c23145858b0a2d723bbc7770ee60afa467c4b309620aea462c0310c85132e26589dd16b923060ab8175095502a61dc80cf01511b565ad86d515ce23022bdc7730af523065ad883f105d22ae163839b109a2382454c98713221422453c9c913960afa452c8330e8d19b63368b56914714dc6048752914320c43bd488d93922232020c03b008203da44fc1f903fe0f3244cca2b145a0b1a04bc097169909865a9825f173609822d9cb510b660f0a44bc77914da2982446c8370ef5110625c84408c872d34147864291172d6c433885f011a0f5a442c03101a2065c016486f85d20af2436c217042a0aea435c609042217ba434c2c90579219e0f781f3079921960b984aa90c7132426382ba90c306fc5da81c090bf07bc0f982c490bb02441e845cb8ef229cc338452d8b962d72054c0a9010a14b233dc7790cf5216e23e899d16b5215e1938329057521265fa8b4d007e21044c480f1108f02445ad484593a6275415f47e788ce1f9c1cd484393a6) (ReplayFast.packedGroup 6 0x2236486888c86830b5c1a0468f8d861a3a414c82916992e265a7809f02392e1e16882ba949329245a948919122223c15f4b838d3e1c0a5c0c83f16ad2dfe79983729437218c50d4b7b8b02148c27f4b7992122de23a8c7510df52b9657286ce96f30c245bbcad916eb1e7c2ca4b73897a12fc15d42f98926118a066c0cd05f22d3247fc83f11fd2dc65a7811d170a047a5b7c7950ffd2db643e8b5696cf03240cb86da96cb19045ae4b63969e04745c3856096c30184032824696bf2714545889696b33c7c5a5ca891e5e154212dc25b16a501b60368075048d01a60348071048d2d263d687ab057d2b8657086ce968f19ac0bfc8370e8d05ae0bf816b02392d163598b56904b3b1c5ed8ec886d720941b54b43969e126402a811e9683244c1d28b5a967f223c17f4b3d8bde2f7c2fa4b3b8e461c842d64b2396462d5259cc77f13b6295259bc8750c0a297a59acb5517fe14c2599cb5d0a5205c44df433995160ce253bca77169904d649981350276196a598c24300d60922597cb531bca1b146f78e04965b2d742cd851b179e2bc2126c6170122093254bcb4d19fa2a5a340c68116a12cae01b81f303952ca660089828c932b643244b278612223c3a34961871a2582134c26704d12c9630685f896371454083851c962b2d342358b4d01a22312585c62d041a1d9248dc91712360afa1a5c12902560d2c1c64a098aea282235ace0b0d6a37946f74b09874a18bc3234b07898621ba582c9f313020b1a22dcdfb08b637f255ec3ab15792c0e576882a8e03029c3804aed818e032415d4a318a5614fc5ae82c514622bb257eca851ee51466175876c8a0b202c53c86ce80832d5439082d10e460afc38e8b4f0bc617442e280410a0a2a942a5815b16aa177c2f28518908f2624423885295e72d742cd851495e32d742cd851c95871c8c39082be95472d6c16783d88a33067425587230e420eac28c8b5c92b70244049882e8233045c5ce811890a721044c483d490731c8c5aa472583fe24ca2cacafb158d155e177876c8a97220c3a3884f10a61db2282c72305a21c8415f8711169a0b5c1ec807889bb10445e5840e87b32d6c1ec8b8f07a5025e05584108097012c05740938126025a09ec7a515b22b1a05ecac316a102263d78af9158d01de001842b058901060448b5b121e0b445aa87230e420afc02083ab00ed01ee1c680fc80f320c45ab407791422d5a020c0770112192c32885c50bbe17442f285e316ba01042a5807902ea2d4203cc51d09ba12aa020cb5d16aa1c8c1688721057e0104422855702ea2d42020cb5d16aa1c445a6807b012601040ba8b5080832d5438e8b5d169e14740a5865b0a4602f403c8b51159a01040ff813c817b12ac0d08b5080f72d745aa872305a21c8415f871d0e222d343928b5b121e056c27e84f70296148c41c895b0a5201ec28a850515b2186405e859516ad256e55184aa8aaf2d6c41b890f0a2a0bbc4418746827b04f45b4454382ea145205ec95b084e0fac1f18b69017a1c7a282c82f16ad01de5aa8711169a022432586510b8a177c2f285e30aae150c03b80930a0a19545ab45058a0a1c8c39083ab05a20afc5ad890f10a22bc2282cb5d02b6141203bcb550e461c8438e8b4f16b6243c03b8b568b2b2d6c4c4859495e32d5c43c896c95df012416245058956141427e4aed80060b1a55ac8550e8d01de16882bf10f22d442c7859b16ba21441d589d314ea1b2427f83d109ee04c40a5813d00ee02d45b482c503fe2d44024829b03d502262bc8ab516aa2c8c32586510b8a177c2f2808893a7274c1034ae9905a0b1a566cb5103ce2e140f44aa782ae20361478242852f056c27b420790f22292044cb5515d201dc04487af16a6053c5a8408980ee01ec5aa8711169a2a9c5ae829701122d5439182d10e420afc44789e30ef22d5c5458ade81132df414681c501ae022410383cc852f2d543888b4d052e1c745a78725083620345668435079a0e341528add15912ba657481a116a12ba60ad84aa95bf29cc5304add805603f2406c07b00ee2b7214bc07b00ee2d5414b8807101a2b7601d81c701120f3214bc29704852b6e420898907a12b3e15f83ab10aa21e43a340418e221c940204acd82ce2d42564c7110e4a265c07c4ac590121c944cb8aba95870124560c29d06292afe38e8b4e957b2bdc56349978e221c744cb8b4c95772d34406803701e52ad6288809116992ab60b281c48387201c40681c295530cc40318116954f003c0098aa310c612aa552c72307fd1c7e550803301da0b12066c0cd0e3e2d3a551c17516a1092e38281cf04960b1a550cb4f024a028408e458d8ade163254fc0ab081502ce12180b3048d2a76094812b16d12a6e09882c48a6b181c29a4a9980e201a4120447d88d611f431c887316ad2a5e085835f144e344254ac60914190f3e5ad83cf17ba0f42549c60d07a12556420849f087a260a49ccb5102de07bc0f3493785aa0b1a3fdcc070a611b2616b88770e8d0de61bc893686171b246cc8b511b0a07dc1858da11b691e3e1bc878e8f2b25543fd436b927225541b5437786f20dda2a8c9550aa11b0e36487948d1b254c346436192a60d820f2c6c903ca1b0c70e436392a60d8a3dfc9530f7d0c5e364831695231b24185435383ca1b241a941a58d920692197c6c912a60794197477d8d92)) (q (ReplayFast.packedGroup 6 0x109c78c4a5196ba31cc15f4a478e222d522fdc5fb0c3a17da3c8c5711dd9176e1c085da8c832d747bd8f810c8118863c8850c8beb17ec31085f4940317ec3008b688b7716ec52343798b760de23f9c5bb14011e363f98c4114a10ea61d4878c83cb31043f981e48fa70ea43e9455b8752156a1a9cc4106a51df662087f30ef91afe62087f30d7d0dbe620836e951b31043f98a8c8d0b31043f986848217310408545a98fe616a2355c7f318821aaa3d4c7f30f51002e3f9800b1b9e378a17ac5bb05e914362dd850c98ff0ea47734c7d8fe6373263dc7f31b9531e61d48ee898ef0bfc53046618cc229d263ac1630c121402639c5ad0ec21cc2638c5fb0c3e17da5dfc5f7177e17ba497c7df125d13ee0ac84aa8687058c30484f6829313dc0a484fa865f1fcc1d48c41065e1e3444f8342949716ec3c98a4a98df168c6f24c6d89de08441c04c6b9c0e37443b3402b80560dc2634ca6b16ad319e30281c098cb18d45e4496992d2166c1834c638fe631041b781f70b5109f613e8b688f071e0c1a24c61935e2f4a62fc60514ad317653589cd14ad316e174840e98b32f4c5ab4c57826202ec1624497892e0d5a62ac83f1861227e75888248b7716ec44f8b5d1fb62c047ee45bb8b762d4a44fcfdb0c6e3f7235acdf50d6907ee44f81fb01ad09de3f2827716a50a1614282810589314e0cd8b5090cb056443247f39b82083c6e147b196a6379c6f987f2841f2d543d8820f16a52f9e1db862f0bdb2f9c2f64c5190b62d5a608cf1f1821313e3178c34989b2bf47c248899106222415f4c4b896e18bc25a48d9879a0f4a0cfc19f11b131263c3868c87b70f341d283da849318241244c47896e18244bd436798822d3c6898a2706cd311615f891b0e8d310e31786cc952f056c0a7435f98820d7c54b4c41819a339a5eacddb1bde2f5261fc0ff0ed530f65448ebe92f715e44bd4c3b90f6220415f4b9f82c62e7a254c62f074a18342f88beb095130d625b8657076e267a5f3cbe70be51cfe25b880086bf0d7c085873f1a2530c65ad89890b1530be23f8b548a872d7443182eb0a8530b63bf86fa8863028421849378856258c49b4c2b807e1c0a613c2c5059e0fda612cb4d024e2fe254fc635153d308e02c8bf89843107c0508770983b0d147028e1a886310c43b84c1987460aea60bc3a5181d30465a58f6e981f0f34425841101420b12324c64916b52eae0ac84f6868b2eac1a2468d97561a321a4cbab06911ef65d587bc86372eac18d432f97560cba1a1cbab06852f9630b816309ea2f9427b4937926e0b1216dc2db0579302e4eb86039516297a06ac0d5009e00b22fec5fd0c062e62602cb5d05d619f404a85149803180c3344bff870217c25fccb4d006e20aa2dec87f0b79165648c859497ef1d840bd8af316a12fd620a806708152fce3a68aac97e327443a84bef84260efc053807e97db058429484fc948f3bdc78887db16de203c41182f5148e14343c8868b1f2a3e1457e8b7f1e4620d435d8f02936b382435a86c513692f8e4e8867a97bb0edc2fb4bdb969e015407e4bd996ae0e6c33686a112512f5e30289e9099613da3cccdab0f3236b2477cec711de3b225eac5a31c092f4e4c488730c7119067c88f930c823dac41349b19f1a3e3c51989b097a31edc5614bcf900a20445b54bcd93122d5a002c005058d29165ae8a450b322f2e04a851e948b29145ae4089963a02225e4cb5d02f22bca5e3cba515161c625b1c09f16c52f161498530978705ec37d4bc18ec21bea5d9c60516da295a515c72105fd1e7e3cf8a2a975f2ebc5ae4bb1962e221c2034baf8b4e1c625d6c0ab0922102a5d5ce290526389a0d2c1a51b3236821d4cedf1dba0ea44898b5a93633e344d88f8e974b25a45d1ca8b16b92e861e68412973f02441478243177609025cec03f051e0722424cb570cea2124382446388c611bc2328b68973726244208853021e0f4216ec2dd05791c665ae862d07bd01460cf8050861f2bb418747158e2a1c6415f4b9983ea07c45b44b9380d201b45b080c49723297c6058a5480672d3c2488032971b2d7417d85a705d62f9428b4b779e1e3e147918b7f15f92d9e6c2868f1b6a36dc0fb8d9706a91c4e5ad898f0e252d1e41880ff0e8d1b065a98af90f3e23e449787628c7b3c7c79086bb1e061e8a19fc6c10c7a0cfa542c3a9121e2d6a100cf910d2507ee0fd82010799254e6fd82811bf920063048b3c8f772d7431584cb05f51ece3dd87b31bf637f46f98de7178237923ffc011002e0cd4172848d08151a5634a8b5c8f2b1e54400437586ea20021b0c3750ffd0d161a28360862f0c5c6dc41a5834a36ea400ca85100115465428f7486d3154478d8f3086c70d8c4a983691d5d2aee1b18eaa95130d8c75445518aa22a221b9cf3506e5286e00a8a1a94eb06245a3496180422582538c4990e162d3a484c90916ed0ce619c8b5c90bb2d6c30b885c8ff71fec5aa480990122aea216c42d16a90146064805090e321c453a4a1d834229c24cac4b1143924c643d8994923b21ec49845b5906216d2421c91d108523060ca88c091432434450486989620ba4434469796ba18b434b46b98d722d5a187c00d061d28c60278b6693a724844e949b18a8228c225cc4b907460b242ed430186022d4a004c9b1001124a64948b5697171e843a687730df5) (ReplayFast.packedGroup 6 0x374435f8c4918de2a32143c217050d1c9e4c48c3117f61c9a1c8c28d12650a1e5a9829d072109f66fd8dfd050e09f263ccafb14412d1e2a88f85094a3e544108ca8964f0b1c1c987068a87004c0078542861f004c00a830e93b721e40c58b468f7b06140c48b268e93276c3d0874886c71ef41b1431b86360d8a3dfc7bd0f7d0d9618d87be85eb0bd41b2435b85ea0d6a3e9cc790fa531f663c8efc98f731e477d4317862e31f20d2c1a518f90d2671083488c7736dc63d46378c6e2d74580863b16a5088e1118b52993f083464f47158e2a2d52695c71516a930366068b5699af335c5aa40d381a62d3a694c71d16a9325e5458c96906f272441b4c4398862d4a632cc6516b9313e1068c4e94eb061453a4961803e2582364c18903161b22680c4ad033215e450f432b91260caa635c70916a91ab625f86ac93971934680475193961d425f7c0c717dd10262048b5c943b28745a84931922a24c22bdc7ab13961d842bd4869874621a21a2c34518d51e463c8830298af01d462b4787806e049c0f9804900dd1a363c3868c9a4f14e429d838c98cf00c40cb8c668ebb2d3c54e875d16d134965a78a9d1319012e5a781270095348e04285909a430a941984d1f8c1217ba68ec197032a0aea546ca8d0d19091e1238f8c99eb2c7c4438a5484bf095c032825e97ab38143c1434599ea2f520f2c1e50689028e31780a29a37181c59e4d198b521ada3c3c77d0b461e1a68bcb171a2b262443e89829a232bf47b78f851f023e547c8850d8d1614320e0c03f0381343e61283cc89c3339461944d989b213845bec1c716fa0712185c30b18f52d9e5b38c7a98ff3b4c63f4ce594d61dfc3c08c3b19c9343615285309a170e345b846618f02198417f47a792661e9a67accf51c0908ce119893a865f2d446cc81f7065d3426171876c8f4f280468246d1939a1e9a286c57706ee0bd436883650a1a0d3a683c49919a1341627f8ba909f126164c289a51305340e5a780ab192a015c205871f05de0b541cd88dc9a03160c300846f053219a267fc12703e601ba67dc08d058933e641d88e30e0525b63bf82ff187625b267bcb0115f20edc2f64337866e2d3a67ac6c51bcd33ce043870099e304645a74c95992a2d3a356c1950d590466055829d023114fe29f84fe80bb01740784cef96fe2bf43f94ced963e221c6194c118aa23e1219ec057067928ce2dd8ef7106a3e347c78f0b16fe15045198afd00ee30443f9479d82460b123a8c79d0ea1337630f85f0998f36145a88d9903ee331a666cebb199d32e65ab8ba516aa32e458c8ccd0da627944f18ac2999b33345ab8b5519722c642578ba50efe21d466e89e3158532360c98c8c99d331ac2d18e0499cf17942e2824299bf2c645d289cd0f4e21d265ccb5516ae33345d284af197233345ab84af174a339c6298cde99cf33345ab8b55095e2e940668ce89973321458f898910fa339c3b586390e22033424f8b4d02c618241478cb909f2314c294852719962d42675c031057533a6304816319ce262443e87110e3a13e46618b4d0a52149c5a8828f1995339e535887d0e421c8c672c66b14b532062488c80885f109c2178b68990b18ac6424139827204d2671c2810dfd338601b81c899bf2c8c43e83fb193b30cc64e4cdd8f4e327452f4cdb9c3e0d2266cc2ff19af2d2440c8b348493058c1244a7f8c560aec1c08a7e99ab36d463d4c3394b230cc52a4cd3895e0d0a668c3bf19011576306855c94370e0450d82ba999f3b4463f4337853a0cda666cb55163e2d745aa8b57174a21d459c8adf1585332e5a789c1071a3262664cb4f0c3e101454e8b70998f0d542d44cc58422084c15d4cc3893e114c31c4cc193121daa652c2110bc2329265fc03f0df13206053840a981b266c6404a5b94b6303452f464590ea191265ecb5304122e9e0b986cc848f326c7c74245848a2e9c1234cbb8b52376a178c2ef05e132e63698bd797ae29623b3c5a90ecd32de3028a58926f3c5c78c89c3126d1d7e3af8a330b0932d61bb8cb38da2143264fc62f193d24de4b3893699633b4463f8ef698d7376c6354caf868a376c70d8c6b9bca2cbc6f78c6a995b3c2c5ac4cab9c360d1254dc41517ea2a6a654c68b1495329e05586de994b084c2ee82bb05cb0b9415e4ca38c3e052c20a4ca1938a1e9a64fcb73133d034e06980a7022d32763028342993714fc2a082c499030e6c640469f8d3e1b2a322c9c50c8a2a2c60687a68c8b2a2c32245538aa6166c5a84b07877a2c1a3c8cef91e1618f43c88f1e8aa7154c2a28b5d16aa2d5c56f8b1f174a0d0c4e2863f0efe2b0a3a8c7610ea132660508b70992f275c58c886495bf276443848658ef22b7a3aec29b06611d263a4875d18591ab610a88648c17182c35645db8bb60aea3cfcad90f3d32560558118852f182414b4c9388de19a2111c7e104450ea63c483a8992320c455a4a5182322d3a130c18314a1028e13080a28957056c2554adf90ea2b7a641cc8316b908064078afd0401323e3498a4a8d4f1a9c4cd883f0df132364e182c519173c5c2158f188c7f29ac43a8a6084033e147b78f951f02080452540779e2e3c644e180770c7d322608a840c906f20dc4288746990f37ec1428dfc82af055c2554c85876e13ba641caff0671240e1d68902990324a434f866c98e70b4c1634c419e2e)))) (q (q (ReplayFast.packedGroup 6 0x15d4302858d0e3a2d3c065849300aa061417c80e501aa1a9407486cb0662051c15182eb19922d7464b84ee81cb12dc18e84650c122d3c06584930cae015469c8cc502b60392686c71d169e12dc0c281a3034234e2536c9e10df5276e5a780551a1a0cc21a3c347139e2744561434794da1c743888b4d16ae0d1a2edc2a51ae10d1e41f8989068e2d3c2d087ff19a622d45a982eb13b62d742bd8ac2805b032401643b596ba2d3c02a85a1093219f460285430bb60d2c1b6431d876a0c726c9c20d1bc934ce4878d329b23156c3ea4d8f85460d5a669c0550932334a6c6c1991b17217c0f64d8980a20aea43fc81110fd361e54588649a3f205c1a846ed853a1bb2485c90b16ad300e6628d1e91ff2d5c4cd88ff16ad1d1e4188c030e8d360e3b08b8a914f2d5c4c48a7b068e229a5c9c26917260b1254bc209152d360604580c49aff0aec3338a969afb266c351849a936f0a944db45c195f617046bdc29d16a52c365ae817915e107f60fe82c490ff26645868ad10d9d0d1e5ab887f068d35e605a8240978b0a945e24d7782de0e326bacd0d022d35ce141824087eb0a741fa4c03956a0bbc5d749fd96ba3df425289fc830b1c4406684b7030a35cc6018567100135ce5a68b5710fa16845ab871d169e2fbc16b8055093226246b980bf03fe29cc1758b5d05de1be4352802d05760b4459d8d3e83ff068c0ff4d7396ae0dc443988eb129502e604a80b91599252e4a58b569ae305ec18a4d6f969a2d3c3ae8a9d027e293a6b6c2a511f10a0e141827f058935ae4c4887d0c71095e5a9829d04ad230610888c09a8307dc66a4c0596ba18ac6024d3f8e461c8456180ff11221d1a3ffcb4f00aa0a743ff4cd399a62d5a688c8170a610b6609582d899bb05bc5784c138af60afa3a7c74f0eae304c5a94b5f963e2d7a669c37110e623ac3824cb9811603e25c9c08b17252d7e4438b5e98ef189c5b4413b827601ba635c20d0c5e17c224bc627092d300e10882130ded095e5a9862d02f2095a051c0a316a52ffe1068609152e18bc5ff4185830a2d5a5dbc1610c3202ec27e4b89834208440ba84aa8a872d743158542830b06144c4890f05ae2f4c43988bb14e61c125b1cb4f024a2d8a5a1cb4f17de0aec020812501422d0a59bcb5d02de14a44df47ff969e126464a438b9e061e4441a8b4b06e63442121cb4f00aa18bc19b80ab0ffe1bca0ffc1a1057506165ab83b7096e262419082d70b4229cc43e81ff163a1de443e8a7313120b5c38288bf030a279453041ff891a1c1464b8b5d13f219f4175862b153601341c58370828f015424988eb06e103965a785f90c32051c3ae82a3066203ac072824283f307e40ff82c491471e9440388a2960b21d4523ca6b138a31da0c2cac3030a213c4f189da945f277c4384979969e04945c448ef969e032c5a7829d0156124438f48a3980614c20e0cbb712f207023e3ceb10fa21f1c7638ec911de3afc4768a89160a15667028348847f064c16241c196ae2e945aa8bb70382156459188a30c0a2cdc11f8a4691472e945aa8bb7038215644518ba516aa2edc0e08559145e0d0a614c4cb14a93036085835f1a2631ac67e45ff8bfe3372604c73b181213a25dbcd3f038114065448d40838314040e04b0184f21bfa280c87d16ad07060e08cb90a0218145d28b5514b608fc5ab8a4792220bfc6aa4a2f921a244458f82ff0c65154e59882c48a0314040e08553174a2d544868911163e0bfc4bc8c329147243448882ff19d91cbe4518b528a8b205c3b1450199a62d5c5ae855303822e945aa890d12222c7c43e82ff167230320e0c54516ae154c5d28b5516a62d442cd8609096e058c27b8b5d0a0228bc489890f0bee2c045db8a47107e30a44868b5d16a6070439787611585291e5238b4c83a7074c1984367969a33f41b34d698036006400e89c09acf3b543e94d659dda1e8a368c8750da1358e62486c517f53586257862b0be1356e5fd877d1ab5357e3598e9c9abb006404683da9ab71b146244c9d907e0d0a5ebcbd714a9303658f889114b218cc64e4b8197021be2456c83f11590c7618e82e4916b2d5c43988b50e090ea675886b307511b7623286dc947b2d5c43a8c0c93d30a3c51e41c1851e27a40b181c1093535662bc81630c2e14026abcb050006321a649c0a70ee1184e586880b0a610d3e3098c9285eb0bd41a74d5590fa2c7c52c4d538142047a6a8c3ab011112162328484812f0edc04b4d4f85de21645d640978922025a125c22b0496162a6a6c39b11561ac41d74d4b9e3e0dca17cc0cb05f1164655d8ebe842f085c2c84d4985262a0a600c29918012ff65fe85369a8f1c8433548a7914e081c15f4d3395aa271a636c60d074a128a04bc62f012d154e2a98cb8974f2d4c3178215174d2cbe30f80ec86db2d3c0638d3286b70d6c1b643898c5631b41c44903965e32aa253c90317d2129a6a2c1a70b11350e08583549a833afc616ced518f5129e1d684a68e9727443d5874b0eb630b222dcccf18fe23bc3c4845b189134fe2ac8cb89a7b3dc47c08f970d1615dc17a834f19660ddc2528f909a773a6c6544d3997de176a69bc3a501ae10424e3c9c7011134d64d38bd29a67029c08f4ce98c3e2a7235bcdd11bb21adc6744d319e223c8a697c0490cb534b60558b7099531a4466786b2961712bc3048b0a97f7) (q (ReplayFast.packedGroup 6 0x2545ad824901221c445a64427932611d4385876d169d092604a8b5b0bc617142f28b5504920b245ad424984920f4a1e5cb4d051e00dc34d4249819a1c4438e8b4d169e0a3c0598d0e812b178c04a80bf170617445aa8beb0ca2192c0008b571312243c38e8b4f0eda0b5c1e582490e4e109c56c8711169a2b0c06688731986102c0558b5316a21fc45ae88a712911fc64f08088849302542f180bf170617445aa865716462fac328864b0bca17140008b571312243c5e8871d169e1db40878711169a2b0c06682d7051e01b44398bd3198626b420580ad01562d4c5fb8b9316a62d5c439828f1312243c4f08af9158e2d443ab8ad1148609243f887e712952e4e5a88b5d169e2d344a4820310be328c0b782c5071a00dc024806f028a35ba5c1cb550cae2d5c29c4b4793c202245a8816d969e2d4c055829d02da1c7a04ac09516ad113614782691726057430c40958b8a2d0c56a8657121e00042f185d10bca2d54591898917a220fc29c871118c221cc5618b4d169e330c4ea80cd051e256c5638a83012a34cc2268b5304d202ac12d8b50812b178c2e88beb16ba2c1c17485550a2a147c04a8a9a9687058c32f450d9ef63dc47c086411f2e143259ecb57107e140e5ab8a6b0a050c7e23d831e87f72c8c1fd8b2f986e295a579cb5710e62f62031c07300c61042570c891187d2ae63618b511b3236846a04a8d9bb21ec46fa89b480cf007c00c80a1079a1042030c06100ce0f4a531c9a7110e216446b406b80ea01ac1e943a387460ba43b64a4b883e028409280c4948715e40b1885f03322df2504c71d16a9262e31a84169227181453981c6916b12341758bf48c1f183c6b948a78e7a04ba441ca9b0a590d161af86c31b4233546ed86ab068a0612261cb5d05d2130c632483785d22a7a406cf950b531a2c2d442f988d60be23dccb5103d22c6c42f478383e600dc47a474791d22e0a39ecb4f024a32620eacde71519074e0ea81d28dab021408a46cd892a121c5cc40d58576215c06a46b7809e0aea352c2cf10bd18a65a78d13144e0dba308c4ad0cb625ea2ffc4411afd17d63f487e68b7b3a6c1d445a98f26292c3108b2306b516365a0890f0c5617da29dcb5b12221b52274c40f05de2a2c274420389822bca0fecdab1b5a2d4410181fc895702b439e811682db2d4c0b686cc892f020c0588acc889b2be431b8b53015603b2202cb4f00aa276c0578a62870b2a1420d83d8869f0f341ec4347851e290a19acb5d119e14b218fc5830c2104be5a7865b1266012414d812f06610b964c1888315850a5e67e8b4d169e344c5138bfa852b3df45a38b5c83cb262c570418586be1b0c6d08cd506aa16a435b8dd10d7e0794637878280f32d5c53d8b80808f01e40238711169a1c745a7832517de133a03cc0470e3a2d3c3888b4d0e461c841928185052a243c14b83ab1a720b4456180790ef50a5e023871d169e1c445a68325030a0b9214ac0470e3a2d3c3888b4d0e460c7c1928893030a331414a8335100234e42a482d1052e2b0c41b4335808e0614192871d169e1c445a682e58b42150c69c42df8c5a17c214ac0ff05a234e2121c65b03430b8428f4053891a01340298335153505860b0852909f1052e1848864828f15d43278295069d04560b1880c808f011c3888b4c81cb244c4878c6a808f1c7402387ff16a5011e5ab80470f56039458f89890b7a04544898983158620c44a588ba822b011c10787af0c1235845ae871d096e17bc32885f114e61eb43d58b4f0932262402a81850b4203343918ac301fe20c466988b5114e0b7c202814a81cb182438e8b4f00aa0394023820f096e168432b80cb092616342b6857516ae045432b84b70c12011c10787af167904565a98a97048602bc482812902561c8c08a87650bea18a45b441158f6e1ee455c8c2f18761d1a072c1a1034612dc0c2871d1a722d3a023c0470e222d32023cb5701ca16840a384b714e60454023871d169e01540c283f906e221cc47582e5131216841688ac31062334a172cd39005a1a9449440e5822a011c38e8b4f0c12039402a8347096e06142d08a51054603340a5853917be0b7c6448370822b1c7424c8b4e808f2d5c0a3871d169e18240728347096e061424b83850ca214e408a80ad0142033443989890b4212dc5398b4f0c1201541728047005a1a9436588eb06e20b7c16281610a9a13da172c4b705ca1ffc32586510c122d3c02a8d39194a2d0c2268297095617fc31b856f02f62a7469086a8822b2d3c02a85a1019a052c16f8413022a0dc2226c2e5168632942f8414b969e29445b8829b0256049c1c6816109ee13e40a58a08870b125c4c485a1028e12dc53980e50e3a2d3c02a8347163e06143bc858d0ada21f42ba853b019a0b941c2890f1ad61c8439188d308990e165a78055180613bc638802d0c4e10143ae86a506e20e14365453b969e182425b8a51054603345b88127153a052c27c8161071a2cbc29cc9051a69125e38e8499169d0ed61068b52829714ec0a6814b0a720e346c082c4828f1c745a784b7030a068c0d08d3881d30eac5e040e58e3a2d3c02a8b1f0ef2124c06580e5100e276c0cc8d7502020edc25b86570b4215b45ab85750b1a2d3c09480cb092601540c282f901d200b424b8463076a31c464b40e5876e195c2d08d0d096e15b45ab887d1312) (ReplayFast.packedGroup 6 0x103a08ecb4f0256122408e41a1871a0d2c0d044818ee629b2121cb5d04860b121c5cf03106a2dfc7be8b5d1ed62bf47c28821094a0e2a1a2c345195511665ae82c50cb63372213c9a708b110867908b4a88032d4c055825a873b0a745b14385805e2b220b6c3eb16e1045615d8107859213da075c2c901d6010204ac90f16b60b3c1c24041969e2bb415d804f01f9009e01385c50bca2d5408380270082311c5f585790686044c04a85c50bca04543888b54822b2d345db808b058a02140cf8b55022a058c2bc828f16562d4208ac7111699041e08a8711169902065a882c510be023c566404196ae009c2e285e516aa1c445a680410bca009c5aa8711169a0a3c4d540418caa024c08a402782da041c01385e30ba22d54388871d169a2d3c5a881990b3601040938125073e043c1ce40418bca2d5432b871d169e2d443888b4d019a02542f185c50082020439e849f0802127c4878bd316ad10065ad841f011a0f5423e8aa505a20aec018828f105501065aa87110e3a2d3c5a68095008210045aa8711169a2d4438e8b4f0ace28c2200cbef05750e7e5a8885f058a05bc566430f82f20a74131416d8cae009c16b839f061e2d345ad8ad9121e2d740838b550bc617442f28723019a1c743908d5116a205b424f8bd316ad0e7e5aa839f0e3a2d3a1fbc05711ad0f8e391872107c50e7e5aa87230bca0e7c01380950bc60b5c5aa872116ba0f8c5a68b5105a2159c0a243e387560afc1ff877a873f1c445aa439d81ce1db2083c02705ae2d543d280950bc6179432b8b2312321c8c5a881990e3a2d3c38880cd0e422d345ab8d3508ea2d6c4208579059e0e7c013865712322d5459185e5012a1c8c5a8871d169e1c440668b571a6a2d6c16b819910e6041c23a8841169a0a3c1ce439f96ba0e7c55e83ab05a20f6c1f182d10aaa05121f1cacd07ee05ec027804917160aec5be808107c50fde5ae8af7159a0f0c2d9817b054a1f043b143e3892e0b121edcb4d03de217c1c68253811a29da083c711169a1c845a889190f4a094c42185c1020e2b0c0278b86873b2d342e28beb0af20b3c2ea838d10520e721cfc919159d0e761c6809500820b145768bf886671bdc6c4430f96b6243c324408181320202186c5791755094e56b8845158d09264ce8b4e84472d3c0928d52820f029c1874089810e29da013cb550492243c3888b4d004e2d445e6871d169e28c40668095110e330c39e804117de0aea013c0cd0cae09244878b5511261c743888b4d16a2178c2e885e5044609244878b5515b2009c04489e113be2b0a013c6570492243c5aa8027093e2f4c5ab402796ba009c5918249121e2d5438e8b4f0aaa15243888b4d15b22d440cc80950bc617142e88beb0e7a0104129872316ea1c84422810707ed094e5ae8b5116aa0404566816f020e094a111cb57131234d4661816c820f2d3401b8997149d04065ae81ef03e60f8c42f402784462c8c32b8249121e2d54449871d169e15543888b4d16a2066404a85e30b8a17442f28beb057a0c3442083c9019a2554203816d0e7a104420a804105760094013810103de07cc42f8c0f020d04061e18101051e20aa186c5e50cae2d54124890f0e222d34449871d169e2d4404a85e30b8a1744325865117d60c340f781f303f60f6c046804110be2bb45ab89891a6a330c3b6884b020e05b2186cb4f0aaa2d345a881990b8a2b34186804102ce3572186c5e5169a2d3c15e809515da0aec012864284472c8c32b8249121e2d54449871d130a15542a48711169a2b645a88199012a178c2e285d10bca192c5f58841019a2554203816d0e7a1c8c3908041044607bc0f9885f1aa21082111cb510e7a2d3c56c890f159a109c5a78acd02f6224c48788410c7226b456c8b510f4a000c00e8997006e19fc024806f015e2dc41528359027e088c0568537061a10045ab84810cb219b45ae8483073e0e74176833316f5109e129849702de13dc4e38b5c84a72b340bd8b51058a03b405680a704a60aec01383c3054a1004210cb5d07c70b8c441433394f21f8a083c10716ba34cc68242bd814e0c3a124c567049214445a6424996b62d445aa80950bc617142f283d9083e01040a2871d169d05165768a3119e60aea04ac961028a2d74583814516462fac32b86510c9617442e285e3012a25845ad80e10aaa15945ab82490a3e2d745a88419126628245a7829b0d0509261ec8427169905165f586510c9617442e285e3012a09244b08b550f4a2d6c15e80e10a9215542b28b51028a127c4d789a717ea102c20a8b4f015a02ac20d81fb16a62b3457c817b0d520a9433f82c5092e197c56b8971138d05165ab8b5b00021c445a683d907c62adc5a881fb0842106c5a687a5019a1c745618b4f159a05ec5c58b7d02ca020c37d83cd1a1e0e343fe8003006e19fc024828d053a01bc06b86c111d60514426833309fd0f8e3888b4d16b611f404883d0857b2fac5aa85c50bc6025412489610bca17442cb83d9057a0f8c2a08ab3156e2e0c17482ef00022d44066871d158605b43b08a8b0e61165e5aa8711169915065aa82bd17060ba416d8001019a1c4438e8ac3169a2d3c5a883d907c60fac5a3816d16e22b5c2cb838d0a8234125c1c3ed07b21c445a64961812a0b245ad48a792c209c413a8b688783206c1e047f196a62064524424996aa))) (q (q (ReplayFast.packedGroup 6 0xdd414a434b869614bc2998a9c8f870a0c3e1828304f213ea3e1c4fb04f60b123bac607193614fc22a815f058914fe167853e8eb32d6c30388f28b33306c365454f90fa3172238c97316b90b661ec848908e60b641ea810d19f505ce5a981731885116e75d83df999e116c76443bb9f0a207440641a396a2068c02783f487331c745aa42f788f22824156c02104a5005e0ad8017198a182459842ab8b9a0b12154cc2b0e0a1814430429f96ba1664260867c84d70e941e6841684cb18ac1cc425195162d745a882e907bd08f6315854e843f1d8c10f86a8846712bc49984fc80e701cc3d28b5480e72d5c43e8b5713122b5c4878b5711fe0334156883f0eb227344fb891f1702252c1288073047a0b1c36c823280e720fc56b890f169a00fc039826b053e099413584711a2d0a7e321858a80e720fc56b8759139a27dc128890f05521b641638a37146a2264155829f16d6204c5aa84351632225c40b8ba516a601cc5a842ad939a2c4c56382ad112e2d52155c2f705561dd2154c29f12761f0c154826b07752a7e6be8b568d3b1a7403c432593b20c9254bc87d152d2546372895912a12a5e3bc8b1f0b89223e4ec888f14bd2a563298bdc94fb1e5c63981fc94f3125454e4a6d98122d72529cd271539292e15f884f1889290633588969477269c517c9051a29236605988d8943318ac1d2884a8c7f19ac31f4a1388d6094a4ddc329064e26ec42b4a0988f20ed24e4cb5d095a166c4fc8b4f0b9a11641c689c7809203f24ddc175088126ae1948a3080b707cc0248127006e016c03744fb8b1e167c5b4422f845e16e21a6c6f70699110615d844109f5072e0f7815f0395197e5a7804105761bac1c6430f8592197a134c269061d262e5ab898917011bae5a88197053a013c375491596ba12b450c49078c0e12bc16f48ed96ba18b42578b329147275c5458a54910b275c54589a088b7333c22d88ed1d8d21fe5d288d68fd715c478f47bd8baa2d423b6c4af07690f465948983019a210412943b5858a196c3b640dd82f605e435440d981b203741e840a3876a028a3dbc2d719391d5658c83090aa90be61d682f889eb043c09884f48e8f130432b8c848e6315e423c4253969a0e3412982c48d0b2d6c34283a48e2f0a3c4d546858ef22d4462985790cce2d6c34283cd1482294c30388f307b2210416b8cbf13d11bb630f8c768d0b1de45a88019003a290a333c15f03de2df2319c199143d184e2d1898116a517d63aa8a3b13ed14360138646862f0c5c6d581a5152236145dc8dac86772d3401f833a872314a41c84071967e01c20a5cb190295060e1068a9481d3060c07440d583fe03521a2c6850689142e48c8c7885670acc2fa44d189a22d72240c7b709010fd61fa8b50873b0e745a7420384062d7224bc9c9092d12ee3a38b568957228c5aa445f8dda2d42217c71116a910263888b5487ff13245c443b388f63002196c61316a90cae69e850c864b241c648432398aa2d6a10bc3b3042d0c7e0468a4a85e70a6418f42f196a62ff43b142cd854a12aa131ca7d10fd096e25d8a9684170c8c442417f922a28ba09cc20b1a450146192805081c704e478b40e1803a00640fe40a98046007c0fe407396ba12bc34b40718f020bfc3bf80ff02fd00ce5ab862f11262d44054807301c22d3c22f8033089e0cd414e80ab022e0154333845d16aa015c4ce845704b601c417882cd01c602a40708b4f16a2117c227829d0156045c02a8057133a115c5458a63081603b4195850b04c50b365ae81790cb6233c16682f3174a145c171826885e7132c58b863314be1dfc3c082ff07fe10bc4dd87bc85e32d3c0198335053a02ac08b805500ae0bc45458a6301da09a2178c07100aa015c5ae81790cb614b420482ef174a25dc46b426385e20bcc196425b969e0a74055825b04c60c3c0bd8b5d1516353c4eb8cf70e61199e039845d17cd038638e8b5480e72d44227845f00e6267438e8b5480e7117422b866701c61fac333898b0cce02a45a880e101c60f7c0008015089e115c22f8893060e279438b8072933b329c5a7498b96aa00043bf8ac280e72d3c0198335015601ca1efcba515162d7431a83de866b34b45a7407393ae2d7431a898b066a01cc32d4975807e03c24b8c85f16f902a60548b5480672d3c14e803292c32a2c31f490196ba18d42e640a986520c9c5a880a9002617fa441c29d157d1c9e5458b048153215c0548711169910be1778851109e2a7c5ae41c781ae10bc03ec72716b500ee27e803b038d00a6071802900f900ce5a780ab0065213669d8b56908b18f41b948298c2e0b245a146c185ae34121c8cb4d0a4e0e34360829907211bf625b89008ae715cc5cc86fc8c833dec7b886411f023e5c647476d859e3412133c26703250c1625682c50cb60b3c6ac41399e32270c182403b8076284a09ac04d078504ce09a81390266196a360cbf91052196a334c4ad12661152327c64f0cd11a0e09288288cb30b5c4a542dd85820b7232ac2c909f119263848b5485c30b845ae45e395162cec67a45d5851e058c4f48bb5037d17165978a588b83176c0f1cbb503c5165e5358b56842f021c10b456596ba218c170c2e1175d15563bc89748a933c443ed8b6f101e208c17a86210d163e547c28afd16fe15062b88f2289ff2f2c28a449790662ad2241c2ef10b2) (ReplayFast.packedGroup 6 0x325c0cc89610c0508ee2208b57093203345ad87110e3a2d4411681730f5e2c74390872307561834048849f10e62b0c3b083a50d52087c3b1823b0f8219dc6a88595075e25ac37786f10dea16c4343833d031a06ec381859f18360d0211dcb1d0efe2d6c5ab8873012218341d286fb0a62059411d829307360904140863d0526343a31ec84707b20b5c154460390520d1c15d42a992960aa22fcc29b05462c122cfcb570cea1b2c16b8ada88d3167c1ab444196ae262464b872116a211040b98b5702fe1ebc11687110e46243c6a883c110e62b0c5a68ad115961d840b1857917060a3c23482a8899b02bc01d447f902a18f2220c44113be27845614441921e11040b987af045a186c58c8ac6888312dc106862f004e03342fc83bd076e0efc38e8b5113ee17fa0b9c17316a10cde0cf8440806711ac0194173866e2d4c055822d019a1c7439087110e460eac5a6860302e611fc26683370c062d4c31783a50a1913365ad890f17de0aec36f849113ed11fe5a9862f0e462c740138015000200441de84cd08fe17e430d8ac7121e01645ad4603841a2d4a2b5c0ab071a15ac024834e880301242b5433796a22a2c58c89d716a618bc1168721110e2214428820d11f908b61168711169908c65a78055066d08b64cf871d169e2be45a98aaf187218dc1068bef13f62b0c000864716a2100465e8a0b045a08c415d8c670c05191e4cf8ac316ae191c1d28b5b02fd191e013899f15862be45a9820d156630e431b88710c8e2d6a505caf916a608344cf8ac316ae2be45a98ab3155e30e42e588710d4e2d6a4ffc3b711dd27ee4cf8b5715f22d4c106871716b605fc561499f8efe178c0668af916a61c7455982d1004e12dc4fd899f076e0e044fb8b50933f2be45a98637133d27ee25b802715f22d4c6368b5a815f044c27b4043969e0b141c68043015d27de4ce89f6933f08344cf49f7893e31624b1c46b0eb1257e5e38b5088bf1de458c84aa83c72d442d3817908be0a7402a81e292b32d4414e895e929f20fc5ab46658c0a1992494cb4d0042007c1c68b02869f2d6c1d2834e90773c0c18147eb876e09923c4cc070a611cce7778b5b102a1faa044cb4d04ba0222383c9f711ad1b6636c87e112b21c1a358c1f716a11a9e0138b08838b2d5c5be86a70389128e1db86570bed016601384cf0c1a128a01ac03500b202ba357cb4f0142018c5b8464f96a22e640cc8acc807300e456e42df8c1212bc10682de8c2b278c33845f38c1a17cc01384c10bf115166678c7f113e1e2222fcb5100aa169c56043b9805e0aea1c9cb5d05ce2eba1bec6091ac107460e8889306422d5c1cd845f169e0ee422f8b4f06fa0744449832116ae0e6c2a283af183e0e4c0dd8a3f12510ee647082ef10b20ee4640862a87270b1c41d87330726258c1dc84911925117e449832116ae2a2c6a6437d96a206640e8801306522d6c1be889306422d5c5a8859b07360ebc02b845f058e000c3588b4f12722a2c49e88e105de029c4a78ba088bf224c1908b57031a2a2c45541d191260c845ab839b075e07443578a8b11550746545889306422d5c1cd83af00ae215c50e82a516a2166c168861511c235344288a17169e2d5415f845f16a61eb40e886a88c2b282c50a88e08a8b27fc4fd88e088d32d4c159854508cd0a4630a829108d2193a5eec1990046007c00d859b073d2f663888b5495ef2d740b8852905f91fb61e682c515ee1052136c7ed04da2d4a51ac3a514692f465d2859b18650c560f18314979b130452b4bcb8af22e0a5dccafd07752ede3048c6a8c07221c30142a185420d5a5d1c127172700dc07d4b8b951a336a353c6a7169917ce2f98beb0be1149e5a785270a520e3424880fd154234ba1cbc86d072d2e265a982f11036347a5c3c03106f52e0e25b87b696f7127c4d78a508b0f1bec0b284550cb6326c2c34b7585fe0c1a5b3ca9b0a3d215642a8c449183127c4aa8b2914ed132626488c08f9307bc0ae8ce28f8b1f143e4889f1d7d2d1e4b282f8960f18ac60b49f39c12364c6f949939326344c0858b67198e2c1a4c9c99319fa0d7c5b38cc7160d264e3848b5485832d6c16086b886ab0d7c1aa498185ae13da3f3ccf916ad16be326865316d10ace47388e5056616bc3f3469f96ae264c4398b5713e6260434f4b4380aa124c5284b3f876e2eb241ec38d06960b8c296469f87361a7c41e44f1875a13c2560cb5102f22b0235cc023003a0d3c5ad45998b321ae2599c0e7021e1052597cda119a92c9607f8bd29627384466d4b07841a38446574b0596b6035c1ec4033806623523ddca570b8a1eea57bc2e317451d0e0108023003a181c3b6470b969e0d2c5b840d19a261c2c67e40cf96a2033c06884c30bfd162e5ad89050b151ce65ae8739186e1d0a2a1cb5d0b4e150a567cdf31c112af675886b3199928e61d28a388823019403a841094fb1e6453e41859b322d446c28184952f2a2c4438a5a948f21f46504a3790fa291a51ac62b164907b602681f303d927de0de88e092e72c6462e45478996151c62f493b9f92152248fc87d14d617123a8c77f0ea106160fb818491332a2c67a4813910e228a364c9df10a21b22406ca73152d1a563038264826b2d440f98134863b0b2418e42db85860b6a299c86f09b625220bbcb5302f21a520adc15b02ed14be5bf8b4b052b)) (q (ReplayFast.packedGroup 6 0xf4015407d85ae01f211ec90f168208f23b9cba516a20a740bc80490629176e3a985db0e9d1d7e2d88a088e7f083439f4643969a11ac321474d969e049c4e34741918622fc382463b96a602ac47d8bbb14b90d7e1af863b1b320d5209dc85f02760b122ddceed16b63df42dd4315862a2d4239bcc4903fa1d9a39acd19183a1704394c5a30d851c0e235885c8e0307dc66a442983ee1d9a211c85f1a12217c211842917311bee5138d5a8deb2d4c43682568d3b1a745ab46f186f62652377c62b05d6341a36cc3a50db11b8e1d2862b198a17ca2aec62b0ab91b7e2df87b08db318b410685f28543127415046d587fe0e041be46cf90220aca364c83f13121c120f4cb5103d20f0c0b7804907991b0e6f287668d7f21dc45246b98b36363235bc05916a90fbe1f083ef0be11ac65a98de70b461a9e6f78558888311045ae46a5921e3452072ccc50e7d017e30480e480bb017c02e410b821618ec6cc8d428d2b1ac465d464989a213a4689864919f913d63d484f48a1316f42df87b3030e142232fc65f16a106860d08b5c82ef05dc5ae435389a20d4a347ced718f51a1e76b8c7c8d073b5c3e946659daa31f2323cabb0f8918f655d8ec08c672a243e245d395123b021a4ce07069117067038caa862f0c5c6ee400b862e002a0d2c1a51bb916fe0d28dde8b7b069400545b98f1a376a1afc35f0d1d13a61af86c28217042c347446791b22d6a1abc4e916b90ae658f8a36856b06644dd42af856a0abc15c8b5708ce21cc4a54015802a0d5a044c015011116d64448a4a82ff12740bf45b18af22eca2ccc6a71895161e2cc8b568b0b2d0c5a745758e222d52019c3a1006508263af8b5c82b708240ad4573874a1a52282c68316991206571850488bf27144b04183895e060a1a0c1950681106e22f8b5487c71b9436c401797ba2d42007c00f002d0c9643d8324863738441af86c3034a2ae420d831b19b60f8c240456f969e344c51386aa892f21e448b84968ad7132c2aa453f8ef229cc2e243e39b322d445a78d13144e318a1d7ce111b320c5c5a98de5075e303418d8ab907c50466248811889eb1ecc27a450999b60c6a27acb8b0635135e53984d687c70f8c66d44d7962e21f452b44d182161b0a240cddf1bb61ad2234c4c10c6511060bc8b8c830f2d4c6f286c5159d03a63cd81870ee61d34074441b8016377c3d943e39bbe37cc4da43df969e344c513835287830c5c6e8800b1bba1eca1d7cde516a6002c3da87b30d8a37446ee403b822600ea1d5c195032e075c23882ba86af218c437434182ea16fa199cb5d0c5627220eac6bf03a90c462de8b56861f3ac475d83df1d350c365a8825307b60a7461280491a890b965a68c5101e90b6624f8b7085172d44152817b0b810a0616784f507a508ee1878332845f1c845618891156908b61868332844f02443068211154d087e449855516ad07566b181d4801b00540068cc50da90876162838d1725016602c871d169d059e0b383cc840b1cdc39a88d682ff0a8c313865306ad05ce0ac819517561a945be41158c0e199c0cb8b730229050e05d861881af16c45ad405981ae2d6c02c817f16ad016602c89d715161c844438b7481af016458c80d7158601645ab86071632033444388a313ae2a2c5c88c5316a2302c30280d7074a05cc3d7822d02fe050c1028b5700b22c644438c0b01ae22741f14205874a08bc2ef8059151621440b989d716ae12bc26884bf0ba617a40bf8b19110e228c5c88c5316a2302c30287fd0ff208b41028003043a199c4b1421d8e222d32102c0cd092225bc00088870f5e16e41028033169a1c244ce833505761d041138700840b063c102821f015a1b8c372821d16e203b40868728843f1d4c10f892f0e2d050e38e8711154a0f8c5a686c91136199c35c810d07b215ac172834f1a1e219c24f8049075e00dc14c833102f601bc2fc81431599089e0498728840b08141138752845f1c740b9805913ae2a2c58c80cd110e302c3028b9116ae191442880eb0922228c6298b51045e1cf4333828f138108be3888b4c843f214454584d7045e1d4a086c667071903ae30387430a7e29b206bca8b110e2ce202cc0590e222d3202ccb5102e603342208b5b06822b0c3b0823b17de1834390872307561c7458e83a50f5e08b402c810d1b0615ec25b877709020ebc2d8816516b62fbc02c873d05a2024430683a5004e161c16285750ade0a0418882410bb20a4c1458531054a11a406b8b0501d60f52086c0cd08822d6c013871d17de08ec02c873d02e60f041a08ac305a2024430687210e460eac3888b1d16ae0e943d7822d051e06641798c250c06087c5ad828f184a21cc0488bef0c1a0e9401182c108361ae45cd811305760b640868b150062101c07c8b330252187c31386ed09f615ca10fc199051e2d5c439876110be0b1416a815d043e29ec332421f973a167c1cd88e5043e1ff43fb88170df62f742c289ef0a1222a436745b188362a8a1d7c71d019a265c0248b71136e03f2140c28101761d8c3ab86550d6e0b3202cc3a5133a01621a0c44116ae2d6c490860d074a1b2435c83d9083e2d4464b8a42847711045ad80910e421c8c1d58b1d16ae0e94439823b12421dec4aa85b48477009c2208b5b047612dc636423b88822d445ab87210e460eac561823b0ffa2d6c1688bef163a) (ReplayFast.packedGroup 6 0x15c47778cfd09d20f7c6a085bf169e289c6898d850b721ad42de87b306ce07dc6cc86ab0d620d8c7958f031ed62d747be84a50ae6264c323855b0faa2dbc4078e9b1d4a27ec7878f2316fe2bf47c28f950d1615dc1ad8cb306ee27f47b78b4b107621342758cf1053a122424e89550516162206cc3cf01b2036c47a44eb96a6379436281b689bb2c643528ac312622322262cb4f16321e945a683bd074a2f7c5ad84c5074a2d6c58c877f16ae1a9456189311191131626283a516b617ac5d383410f3e2d72262c38115da0b2c0188b570d4a1c8402c849f06122d7443c873d0b62217c27144818d0a117c5ab4439985a357c4fd433b9d4a3a6a166c6c916ad001600281fc82431cec166812086270c443d142dd969e1de406689f9071a03f415cc2a50f110a2e5ad8b990bfa217c046843907a906ee4c88480836f1df47088c4883230a942c4405d8322017458f8a8b169a2d5c523868508bd064638e8190813b16fc4f98b1280e70e941e684dc80bb34a45ab887d1d360ae47778b5d00e633f427485bd169a2d3c1ef87010b7e1ecc02e8b531bce1b7c0bc829d16261efc319855b013a38445a7829d16ba05e45a68a271a263a6c5ab8b1f03ee33f402b81b70ef21dfc0cd8d9907ea0c546c289930d1a3e7466f8ea513f621347e481bb11b1027658f805717a20c5202ecb4f16ae21f453582b916b62c7c5ae8073041e2d3402b809d17a203340d487210cd6285431f81990982233416e83ad08d625f44b78207098a2b0c01f82d117e20a2c526878907b60a4c02e42dd80e60ae40d4809d163e2d5c390863f169e083c43e8a1516ba015c5ad88d1117a005c16e850b074a2ef425442dd819a2d3c5a68a1905ba0e3415287890526309441583d1007e25ac2c342dd969e286407e8125071a05bc35c405d969a11ac02e80d510ae0b7204ecb5710fa29ac0db87790efe1c84515866b1066027419e86bd06260cec37c867512d622cc35f44e380ae070c3c482a50b110ae638e819196ae21f4535883f13121c1445e819113a2273c561419196ae21f4535898b032220fc4c48b1f112e182a0f2cb1f101629a40f2407380e62d5a0e2ccbb1b320dba04dc09b10bd01ce0398b5d0c8a01cc5ae81c5111a138c2cc853b0571138e0398b5d038a2234271853b05732a2c15c44e380e607145a98b5d1a660e9429a42b5911a1d4456142659312162a0e2c4b716b60e940398b5d0d6e071211ecb530f361b943f085da838b2d6c30685ee80e701cc11e81c503521c8443e8b1f14d6262441f8a150ef21dfc570860a847b0714039898916da29ac11e8bd3119222e446888ad03222c7c53a8721145618fa0e2c57316b506f64398b1f0ef21c8450a417590e61f040ba89d5158506ee0db877f1236247456141758f362b5c58e8594813b06f40dd407394d62d3431583b710ea12bc13285ed09c62c644e68a2912160edc31585ed139a29ac58c8a290ae62d6c487826509c612bc3cf851f05de14ec4b68671095e0edc13284e30c56252428e817504ba21e42b98b5b09e613ac2f68d0103320ad4039809d0389242e5a987c50d2d071642f81c48c17242c37c833d0c160cea12fc25f1b15046608c8b4e949b015c0bd81e69497151477b48f99b421c0239dcb5315fe23e219cc7e305e108e65ae885915161cec11c8338947f07dc65d47a18f421dfc3fd46b18d621b142ac46b199761ac237ec3210cae1bf2098c1311a0925ce43a8972946f333c3434a1d951616b45304a178ef229cc58c8a58942b29ac3358a5683732cdc12141ab837206ac2c4450b95ae142a505c625092a363a4b1c59112c527ee752877a93ef32ec68c444196ba18d4220431d897a0c723cfcb19121e1e7a2fbc62b095e17da4f7c9491a391dee31e877a93c32a1c5338a58930326044a549d78af212dc07280c10685271e5458b38895318ac26085f685fb0834254428185022d6a0b8cb5d0a5212bc0b8862d05f926ee5a7809f024a15824dbcb5d0c56218c28f49b5908211ac4c14401803a006c5a7838d019610021fec60507fa2d5a4cfc2bb033e0d1a4cac90f158d258e526868e92c3168c60e45bb9efa19942dd8f0f0ae21f5c7918b6f16fe2ee239acdd10e6924565e280fc91fb269c23e48fb8c4a18745b448d9969e3c0c0558c951e1e2dec24887db106a3cac592883b0a5d235e181852e88ff205423f8f2511530dcc1b08bb8852b3c9478f836906e60a52452cf6b08fe20545a58f251ede33ba451c49f09222f4a44ecb4d024a32e244dc6bb1e063c2a448c0911525010e5a780c9008522262bc8666910b2d742cd891490f72a2c531487996ba12bc2e64877969a03e4172803f170121c63bf8a5690df061c6e88a8c8ba73a942e948678c0e2efa42ecd1d11e9129e66284a690a30a3c0b1857908270664595440d881a2f7c2094843857e0bfc5e0450d874a12dc28684b4907b20f45ae48118a622cd46a447eb8c121faa3fbcb4f0922342a3f5c7c516ba009c3f588f116ba2d440138d008fa7215c68047038e062d6a348cea70d2106ee0dd86748f8b01645aa451b8af20d0a23fc47f0e65145e5ae851717d2146a1d3c3a7183102ee05d8d788f8320cc42147b18ea60a2c3ab478d9ace158c34145498d2232a43478ef71efa15242dd477b985a1a3c2b1c89f1d7500f65a780a500aa0e3406385628057))))) (q (q (q (ReplayFast.packedGroup 6 0xcac1b587a3062236646ad407196ae2d4c5a6807104da034e5a780cb09221cf45ae862b095e034c2e6804904a909b656c88750f4a2c6435287230e4226944d68309132a23dc0cd8aeb030624d43384071969a2d3c03880cb09221cf45a98289100e076c3a6826c85132d5c5a68071038f2d3c06584910e7a2d7404a862b095e17340e3865b058a14b44fc82ef174a25dc21f41c7921e2d3c06587a51ad21d34149828d054a0a8c3c481c680e33ac45a986c51bca33f427485bd0f6a2d341ef8d130e0216fc0c38e9b0f7e2d5c35987d110ea2d3c5138b191f3a3c0c79587230e421d546cc8d8503ee16e43be8def06922f5461e8ea51ace3aec66786871e1e1f6441a8b7f06ea01c41c583111c223122038c7210e460c2458c86a50a9e1b44463807084ab077412a426d8ef22d7444388390e4218ac25783090b9a25a412ac9f9058905560aa89948307200c68841559632201c3bc867313c210b440b83e8828b3ac478187c7187a156c7528109999a16ea04ac71d012a1ada06dcc25073e337c5ab4095812a25f406d40958f4a036c3888109100e05142658b4d00ae243c5ad8155174a0b7430b809482ab221c50b8b56828b036c49089230e2204244438b1906322d5a08bc7d91e46235a084c117169e2d3406d890f16b6248449182ff16ba221c58c8ab70bbe179450c8a570c0a042406d892112460bfc4438b1918ba2d5a084c47906820e340848aed05922f92084cb5d1242248c17f8b4f110e2adc4b485df156618ac5a6890f16b62a1402b87a5021203f4111831f13ba09dc152829d05460a6c24481550ec624cc502411781b6243c5428f9d030504265a6892112460bfc4878b5b16ba2d3c02b87a516322adc30384af0ebe00dc3a68cff178a308a06dc0590e222d3406d805716ba221c3d28779100e18ac145896913ca278c56140db8a22045c5ad8b4f169a2d7408483a101b6117443485e50682051209ecb5d0cce18142a385ab13f1042608b8b5b16ba2d3c5a680db1632221c084813d12aa127424480cd072218ac25785e512920af468e413d819a045c5ad8b4f169a042458c8197032a0e9c5ae8c210336221c06d87230e420c24315860712d2295c2cb84af0bca1d7c15e83ab0e99042608b8b5b00ae04f45a78b5d14322d3c5a68b1916ba221c066895507b616240848091118104f60668057022e2d3c5ad8b5d14322d6c2b88f031dde344c2688d85021616fc5a78b4d144e33f42dc86b519e237946f78b530d8a15642de87b306c607dc6cc877d17aa191c2ad87d504463cac5ae8e1118920cec3bd8f0f1e462dfc3ca8b571d362134257862b027a0a3c4e04117969a045c5a7849100ae032c11180d316ba18ac25785cd0572131209ecb5d16323e7459b89390752337c1c54117822e127c68b8b56822f015c09e80cd022d04f65a68057027a0334111413d969a2d7431584af0b9a13143bf8b571a2e2b0c49888c8822f2d346788b5316ba18ac2578b4f044604f4152874d022e196c05389ee827b2ed40cd8b5d110e1e9456c862b095e17345a68b190a620cb439187210526200c184813d12d2295c1838aeb15ea27e41448395071a0b145b58983006e2b140378c2304aa0e3c38940db8a22036a0d4cdfd04da37ea06dc059169a036c5a780cb00ae1244111811916a6137440381db0e9a2d7458c84af0c56173416289f9174a221c0d48b910e420c2226ec057169a036c0698cfd169a13a41ef8d411b0a0d9c0fb805701b604646f28b530d8a16fc5678b4f144e344c2dc8def0d623e7402e84e316ba2d3406d8b4f0196015c248822316321e94257862b0b9a13745a680db0571137626e89c1071a2452271cb4f169a2d6c2b88eef00ae04646f28cfd09d20f7c6a085bf159e16f43d98363144e344c6c285b91bde07dc5ae84a51efa2d4c7818f6b1b321df45ea86470ab61f5474d8ea513f63c3c7918361101e38446ad884d10760dcc57e8f851f2a1a2c2bb835b19660ddc4fe8f6f06d21e8c18885430dde2d1a0edc2a50859034e5ae8b4f019612bc31585cd01a634744a4852703b6075c23840d3969e124406580a701a61fdc0ed89f889bb199c4fc8ba507f9131642f8b4f0f4a015c4438589054a1e2414981a90e4235a41848969073d0ae65ab8b4f00ae032c248822316ba18ac25785cd10be1624151829b038f2d7431584af145624c441889cb076e0bbc2ab852d0a46071a06dc71d0d6e036a145cb5d095e21e416e40db80ba2c6406d8b4d05162d6c5a7819b16ba221c3d280cd03521c8418485b114aa181c468847d095e0bdc4cb874d10120ae2145c0db0336221c58c8b570d4a06a4390830914aa234206dc71d169a036c3bc8b190516204a06dcf9d098a13cc06d84c516321e945a68ad916ae137435280cd13ca016424f89950b622d7439e86370cce12bc08082ab006e138a279c05903050a2e3d288070ef2015c5ae88870c5612bc43c82dd12d227944f18ac283072d6c6c28b5d0306264c2b941839b3201745ae84a51efa3dac7958b5b0ae23c0c7778cfd09d22d341ef8d410b7e2d3c5138d130b721ad458985bd0f660d8c323855b0faa2dbc40781f71d363a944fd8f0f1e462dfc57e8f851f2a1a2c2bb835b19660ddc4fe8f6f169620ec426818309d5036e2628b191f3a017402b877f16ae21f426e8059169a2d6c30380d705e6) (q (ReplayFast.packedGroup 6 0x3a6c35987c7187a156c6168f0f0fb2036c7b5871d028b2d742528b570d663a6c67e835f06aa32ec6f78b4d1efa3ac47e48b4f1a26289c3be8bd51d4a3aec6678ef708fe06dc188413d8436064a06dcb5714d621d45ad87810efe03fc29d82cd01b622c467241399d62164421c411796ae29ac3c0877f110e03fc5618b25059a273c4578206818f3c3c08b4071963e3cac6c28a9103ee014c5ae862b16a61b147588fc91f3a3c0c25780710ae212d44c984091a522d3467e8b4f1a26289c18d835f0676027431e8ebb0c8e1a0c3ea8b570d66333c3328f0f1e46366429784eb06221e42038c4091b0a2a4438e8d13021616fc0c3807116ba12940298de516a61b142de87b51f920d9c51f8def0ab20d8c5ab8e9b018e384448140c78d663bb43628559110e2c7c7958f9d028a3dac29d8723142901c67588d8515220c2c2df818700a62d7431584af00e212d458989930b222c7c1d786471c2215c46cc8f2b03ee2d4c3628de51f923e74781871d169e344c3888b4d19fa09b419d8a27036e1e3475d87d50d0e3c3c791852f0f220c42038cd8515220c2c2df81871b321e043bf8b5d094a2c7c7958de516a61b142de87b503ee014c7e48f9d16b63bb438e80ff169e344c3888d43169a33f465d856f144e1df42ac8bd506c62d5c74d86b3158626240a281891ed6036c67288b102f9014e02980710e3a03341184095969e032c3fb407180b21c74038407f919e11c2038c0710ef22c645ab8a730b9618544f28ac280e31c440aa8923110e2d345a78b5d00a62c6403880c70192233c55b86ad038e2bb2038c1551242248c17f805316ba18d403f8b4f150a212c5a6829d012a2c6403884b1096604e432f4071910e2d7431a8b4f10962d340bc892700e204f4069cb4f053a2d343a680ab058a1c7c069831f04e209d424e8a2c82ab2d3403f805316ba18d40aa83a104ce23ba0aacb57163221d4128807f00a6025413780cd169a2d3c055829d120201c40aa813d827a07744fc425196ae2d340298b4f01560a7403f8b5d0c6a066c12883a1092210040658bad11de25e43b8868104aa10742d285930a0e11e42c18d2484a32d5c43a807f0336014c58c826f019a2d3c14e80ab169a04745ae863502f2240449381550cce1a04128819284df2d7425742518b0616941374155969a2d3c1c680d316e22e3c46040d3969a2d3c3a6825280ff1c445ad890f00fe1de458c84ab169a2d3c02980ab00fe2d74257890101a603343fb89f9174a05544f289e3158505563bc8cf481a72d3c03f8b5b16ba12bc5a68ad900a602543d28b1904a203344438071009e1c8439180d306120552128c887130901fe38e807e838f000412889a080ff014c5a7829d16ba01fc31d40d3910e02ac390872306121bd4000825116e901fe5ad8511019a2d340298b5d095e221c5a7809500e2013c03f80d3038e2d5a03fc2bd0d5a221c4878b4f01562b643d28b19130a1c843918309132a1f2c03f87210e460c24401880b0ff20fa45438cf480ff14c45158001057621b403f42bd8d5a0e02038cb4f053a1d3448080ab16ba18d44dd8b7b058a2bdc4fc82ef10fd014e35b871d00a601c45a9880703b60af45a78055093229440508b5d0b4e03343a6865b05710af65ec8b4c80a71c4402c805285732d74257867c82ff2d741758c810196015424685a70a8605fc43189b712ca13fc6518a9b06e21d341c18387053616bc231405380a634a45a7405380e22d340298289893201545ae82eb0b4e150c1d284af0c5630146838c21048600dc67f8359146221a415d4053969a01c45ad8289091a2b645ae82eb0b4e2d4c58c8543076e243c257862b180a19f445a871b0816040454d82fb00a602b40018b5702f621d415e80370c56272c1db820b05d6169c640817f19fe25941c18a1b1266136c27282b8857b2d3c40c87f108da2ac45758af50fba24bc47b86790abd0ae614681be85132d5c48788871a2e1c8439188cb11a60c244988b7480e301c402c426d99fa0d7c1aa8cbb12062d346f28b4f1a26289c19d877d061d01c62048d2900e1036e3bf866080e32d4c3628de519fa13a42de87b5169a3df45ae8eb116323e747818b4f1a260f7c51387010b7e061c5ab8e9b0d661efc3e8807116b63bbc2b8855b0faa036c5ab8b190ef229cc2e585b713ca2b0a06dcd8501b607dc0cd85b91c2225cc66d89031ed630f47528439094a3aec7878ccf1e460c0c1b08373101e2bf47c28f950d1615dc17a8cb306ee27f47b783690f460c446cc8d5a81b701c45ad85711e063ac45a986c51bca33f427485bd0f6a2d341ef8d130e0216fc0c38e9b0f7e2d5c35987d11dde156c3ea8b4f144e36142dc8def0ab230f46168f0f1e4638444818ea51d76333c181837306ea07dc7be8b5d16323e74252880f01b63dac57e8f851f2a1a2c2bb82f519660ddc4fe8f6f06d21e8c1888d991ab5095658c8cdf0da218ac34087ec81b701c45ad8b4d169e095406584910e7a0e845ae862b10960a3c06d425580e22d6c2b88f031d622d4c3628de519fa13a42de87b5169a0f7c68987010b7e061c74d87bf16ae1acc3e88eef0ab61f545a78a271b0a16e46f78559187a30b47878f231e562dfc1ba81f71efa2d74252880f16b615c47778b570d663a6c7588de516a62c647ce8f031c22240c7528ebb199e0c0c5a585511f0a) (ReplayFast.packedGroup 6 0x272c4ff8491012e00cc0af898d083a194c0e3811480cf028c2b88f0316ae1acc7588e111d36361454885bd19fa0d7c2df87b306ca1f445a68b4f144e344c2dc86b519b630f46b387d500a601c410b80ab053a21d40a289c70c8a3dac1d286ad03ee18bc7e48f9d1e5607745b78ea51d76333c3438f0f106a2dfc57e81091ede2d2c1818153093e2dec06d806700923dec12383ba838f160454e41538e462c920a2c05301460e9403882df16b9028e3888b1f038e05145ad871d16ae2a2c5a68053076e21d4038862f169e04644ff829d0156353c24880970196015c024804f003e008c0af898d1a06047446e812d025223ac05181ef012e18bc59f8491076e12bc2948193106e143c0a9839712fe16ba051c0a316ae21d44e3864515161f8436387cf0f9a1b844f887390996276464d82ff07fa182427e41c780a601c40a28b0b16b905163888eed1d622d5c3598e111d36361454885bd16b61c74689810b0b7e1ecc1b287d10ab62d3c58f8f2b10ea07dc0298fc91f3a2d3467e8a270b721ad466d8c3d185a071c32289c71ed607747528ebb199e05147bd820716820792103c07100a60b7a0f2cadf158507767088d990689071e0388b5b0e3a2d3c055829d16ae1ab45ae84af00be2fbc0dbc0db17a5059e5a58f6b0aa23dbc08440db893e2dec0278a7e80e301c406d81578ef2178a06dc40901b61c745a74155998a2d341db80cb17de2dcc15d8b5b032a2d34048828f02ae0f544f3816682131fcc591837881b72d3402980711b0a07dc08480db08d60a3c0488b1516ae19141db8fc90196289c5f783cb0a0a2dcc123813d1ef615c47818b570d663ac47088de516a61b1454885bd0f6a3a6c1b287d119fa0d7c2df818719b630f46b387d50c8a3dac7ce871d1b32344c1368d5b0cca0c4478787911e4622a209ec1630c0e0df409e87f482131c4408441459e063c3c3ec8b6f1dda28cc5ad41098e3a2c7c7818eed1b0a2a4467e835f1c2214242df818719b63a6c319855b1d6230f45ab86b3185a3c3c3ec80710c8a3dac0fb83671976240c7528ebb199e20d41b08ef7169a036c5a780cb09221cf45138d1316b6014c1db8b531bca3f247ce8d991ab60c443c887a306e62bf43f98f6f06d23c5c78c89670c120a3c4d8847f1ef60df42fb8229043611244f38c8c81b701c406d87790bc5036e6c28a9103ee01c47958eb100a63f247ce8f031c22366406d830b075e15c42df818719b62d5c74d86450d6618cc61e8f6b1ace1f545b78409152216fc0c38cdb1d623a6c61e8b570d662c7c7958de516a63c0c5a68cfd06aa32ec4818ea51d76333c3328f0f1e462dfc57e87f31ede2d2c3c8871d038d036e5a980711b3238446c28a9103ee2c7c7958de500a63f247ce8f031dda1c745a78d13021616fc284818719b6350c65d89030c8e04e42ad8f0f0fb210245a68cfd144e356c3be8ea7061e3bdc41a8b7f06ea2d5c1888645114901c638e8b5316ae04240388a730ef2201c3cd8409169e12445ae84af0c5621e45ab8875169a033439e8b1f0a6216ac15289f901b504267588e111bca2d4c36286490b7a1ed474d836516ae1acc3e8807116ba014c7e48f9d1e063cac58f871d081204145a68cfd1b323dac1ef8d410c5212942df8a3f030e240c66d85911d4a0422082cb1f1072351c33d40718aea01c206dc74d058901c658f8b4d00e2014c5ae862b095e036c27884b51a5211745a78a3110d2331206dceb11bca2d4c3628d85152216f43da8cfd06be16fc0c38e9b0f7e2d5c35987d11dda156c06d8f6b00a63e747818e1119b630f46168f0f0fb234a40fb8d851b32051206dcb5701b629ac33889cf13a206dc5a6807116ae1acc7588de516a61b146c28a910b7a1ed467e835f0b7e061c74d87bf0fa207dc43a80db1b320d5465d8def0ab230f46b38f0302aa15c43ea8a6b0ce227444e780cd00a63f247ce8e110e2a09b43328f0f020a3bbc41f8989197e190a0dbcd2b169d05565ab80db14d619c44e889cf02aa2d5c6c28cfd03ee21d406d8c331b3229ac33889d1139e2a1c5478b4d00a63f247ce8a271e062d5c3598eb11bca2d4c3628a910b7a1ed41af85bf030e3a6c3df87d106aa32ec6f78559187a359c7768c2d1e1e1f645ad879b1c22060c38a89031a263a943be8d5b08b60c4477b87a31e160a540f2866e82ab34ac5a740db9b0a2a4467e835f0b7e061c5a6805300e20edc6f28b530d8a16f43da81f71efa2d747588fc91f3a3c0c6cc8355197637bc2ac836301b615c45ab8e9b0d661f1c61e8d670faa07747ce805316a637943628d8500e2036c5ab85711e062a4467e835f0b7e061c0fb8d9906aa32ec6f785591d623a6c61e85bd0f6a0d8c3e386b31ace1f540aa8eef185a3c3c0db871d169d07767b584a50c0e358470889931d4a3aec66786871e1e3c8c1b0880f0b523e547c28afd06e61e4438e81c786222d3c68986fa836f36647e48e11020b2d3451380cb09222d5c359846b0ae233f41af81f706aa32ec6f78b5d1d623c0c60e833b1d76333c77b8f0b052a1e8c1888d5b1a26132458a809117de29dc0828a7e82ab055403880db16ae20fc5358b57169a032c43a8989197e190a0aac71d169d04266b3810881b736145488cfd06be16fc0c38de516a61b142de87b503ee36641aa8cbb1bde15641b180531d623e747818eed16ae))) (q (q (ReplayFast.packedGroup 6 0xec403815104360c7c22c804905b9036e5ab8a7b00660e645a7864b0ca21304315859b020220fc4fc883d153e21cc1be82290442033443b40a981c212945918b5300760ebc70880330732344c2688d991b421c042df818719b63a6c3198b5702a22d3c513879b0cae20e47958651100e3f247818f6b01523dac07084a5164600ec1d78e1100660e6468984d11b32368438085bf030e336c74d863316ae054432b88391e563f2478180471d621acc61e87111ace33f43148a3f12063a9406d8abd16de031c5bf81e5169618240e2862b0a1a181c5a7821b063e07720e2ceed1dee3c2c78f89c303b902a65ad8eef0ae2156c3ea8b6f03d23ac435980a9187a30b47878f2316fe07945a58303157a3a9448181c50e2233f20f4c64b0ca218ac2cd86ef0a3212e40fd81ff03d20a943bc87fa83cb08040a78f7c83bb214430841c78eee1e220ddccfd0c5106de58f8839029d0606314842881c32c7c01d8b5d16ae20e40a740a996b60e9430380d701c202a40c0847b0eb106065ab887316b60e946d580e1015229f40fe81fb069e238c04688530cb1055e7528abc829f21cc3908156820315ec4468ac281db344c6cc8d42807700ec0a78a3916b62d5c4c480330af221d40a880ed14d620fc65f85d481db00ec0a78033033205440768d00814f17345a78199111215e4065844f012a1cf40538101030103665a7829d01b105fe1df8b41036d053e019871d02a22d3c01d814f02fe159c518414f829e2d6c0dd8b57006615e44c48151167a00fc2ea41bb82a200cc38e8b4f019a06642bc803b0c961944315816316fa07d40f884230d5e1224500823282ff17841a08380829f1c740198151169e00ec0cc8889019a1c44315828f068e1b8c68783a282932c440dd41178afa0eca06fc99915c900ee694803a81b32d6c1d28b4f033215e4444860701ae043402082c9069e35a40f9874d01be036201dc03300762d4c39f815100762d4c5a780330ace28c425b8bfe812f2d5c58f811708bd00ee01d803302a22d5c5ae8b1f0d0a117c019815100762d6c25b80971a3606645a78bef0422180a01dcb5702a2301c0198b5d15162db44c487230e421e6c59d82b511422b0c51588430e9229840b28579096e2d5c0cc828f179600ec4f682a881ff127c19a40ed868e275a04bcb5701da2d6c2b88f030066054404b8e1103ee2d3c5138d851a26042c0bf871119fa16e40a78eef1d622a442df86b519b6164421c8f0f1e461acc591831b0fa2156c3ea8f2b16fe0dd41d28beb1ef63f2474d8ea5157a0c0c5a585511f0a2084320836b0f460c446cc80fe812f15e45a7819916b60e9430380d7021a192c328805500a2126425c836d057605645be888b03ea07c442f847316d2028404b40ff9ab62edc6f240ed96ae05445a780330ace28c45ae80ed16820e0416881e481db05445a780ed10fa26240198199111215e4325865117d61e6c5ae8489172e330c59d87210e46243407f82b510861d840b28b7d03e607d40f88b9914021bb40a484fd084a14f41ab40ed819a05445a780330ace28c42bc864b0ca22fac3cd8b5d03321cf459d87210e46228415f884305a205945be81f510be0b6c15d80a716e233a4076418196fa056442b417f806605445ae8b1f02fe06644448579096e2d3c06584910e7a195c1db8b5b090211ac511860702e61d6442b812700920db20bfc033169e05445ab89890196124439e81990af221f40bf8a6b107e32fc2ea417f96ae26242bc84b710fa27a401d8bcb197d059e6bd863a82af1de45398a1c82a31c445a6414f85fa240a029c2bb099e05440a740338066055c0b3805308822d4a0b3c4091699014e02980330f362d7431585a7100e34a45a78055051500163cb87990009055e029880d16ad055658f891e80a7055401980530e3a1ffa0aac1550e122d320aac0530066033411840c79e06031a09dc383027505164e7862280a71c74029410989aa134c4b840c7906a031c78740db9e061f643ea8f0f0ae23bb44fd40c78cca158c34340a38042007c00c8b4d0196284a04bc1810c3e34da029cb1f0812014a038c0011a39019e32686010bed014e5a78033169a01c45ad8053041611ac303831d02a9014e0388b5b0ae23c0c6c28a911a26042c2df81871c22336c6f281f706ce32ec4818b53169e0cec777877b1e1e3c8c28486470ab61f545a68887144e33f40338a8b00a63f247ce8f2b16fe36641ba8d5b16ae2134650830302cd00ee304828f02c626e401d834280e3019c5ab8875138e178c3c080ff15be1c8417f4067881200cc4128d851522344c0858e110a1216fc0c38cdb169e37945a981f700a63f247ce8f03169a33f41b38a27147e240c3238e9b1d4a18f46b380711e56025c0338d9916b63bbc6ad857108722134063409780a600cc5a680711e5620946c28a911a26042c2df81871c22336c2848b4f144e33f41b38a3f1206191c74d8ea50c7a359c5ab8b5d16a637940fb8fc91f3a3dac14484a51dda15246cc8d5a80e32d743158b4f076e082c0bf406796ae29ac41f811713121d0467640338e2200cc038805316ba18bc43c82df169a1c745a78071053a019c5ae80cd0e9a02ac31785e104d100ce0ab803280cf00cc0ab8b5d00e2014c257843280671c4458f871d16ae05143228b4d014601c4356862f169e0a74055821700ce) (ReplayFast.packedGroup 6 0x253c5ab8a6b16ae032c4c48cbf0e22190a02ec00b16b60174082871d169d041619082f880bb00cc082805d16ae21644d38a8b087d0416082871d169d0416082800b16b60eb423588d4820b002c193832916b62d4c0198b5d0f36142c253405d8e220172067c817038d014e5a9879b0671002e005871d169d002e58f8b570066014c5ab8033019e00cc0058b57092e2c7c3908726819f2d6c29c40538e42014c3bf80bd8f020472029c87d0e462852005c19900160a7458f8b5700662d740bc81e30346166c00b83f5017a015c4d3853910e618b4260871916361ee406783d105a6027c1cd89171682014c3a58ac280a7014c12c80bf0c0e01aa005c00b0e3a2d3a005c033163e2d5c390800b092e1c9a005cb5700662c7c388853910e61c84005810509c229ac45f813516b60a3c048860d0d3600fc1d2859e826b14e45ad88730e42269c4da89170e4628ac50a410596ba005c01981990016169c5ab853916b61c8408285670a9a053c09a81f3006e0a940e187a102a1053e02a8b5d053e126431582eb04d61674050879c820b2d5c019800b16a605d45ae84c100a213241c4400b81b62d5c0198b1f0e42002c24b87268017289c5ab8033163e1c440fb8d9916a605d47e485390d663cac0058b5d029e2d5c01985390e4206642cd80170ace153451881050cfe07cc01b82a5038605fa082cb5b0c1a1b8c164834e80173e740828d850e3a384400540a580622272005ccfd09d2368466a85bf030e0d5465d80d31dde37946f78b530d8a344c3be8bd502723ac400587b506c61f442ad8b5b04da02940caccfd1ab60c420bfc7a102a31c8c08e414f80661c4402e887b1c2207dc6cc8b5700662c7c3888cfd09d2368466a814f02a236141aa8cbb1f3a289c2df818716a605d47e485391dde2d6c3598eb11bca3cac2848cdb0fa2156c74d80e112063a9455e8ef71e2215043ed852f0e660ea46ad871d1a25054639181bc829f2d5c019853916a605d45ae8b5b074a1834254411d9236247415f411183ce0f0c0bd82a5149103ae02a8b53053a2d7407580ff96a605e414340eb8aca2d4c5ae80eb02f218b42d38195042a097a075cb5d10c60e4c15d40a59dee1ccc78885410fb614ba029cb53053a18b40bc81990b361bd4436809f014a097c0298aee81d31c8c48d822e81b71c745a740d996ba21645458b5315fe320c11c80eb14da05ec1cd82d3124a217c3ba82a5009207aa004c81b0011034e5a98de50d8a1a9a067c8db11be0bbc4af40c7875a219a053cb5d184e181a04dc2d709f1025630280c680772d5c53980c6806700cc06d84ad0066036c2cd80cf014e18d438e8b4f054203a40bc8b1b1792220c0a889f9124e0e340698033014e025401d81510e3a2d3c07480db02f2166c31a8b1b13f20e34487809b16ad034e06680ab96b62d3c05589c9023a0cd420f808d07e60f5c23d88a6819f00ec019802681372f4c24f80cd0669025601980db098203a405380db006618d4586809500760544067841b01b102565ab871d01fe00cc05380db01a600ec04a80e9014e036c0bc80330c6a080c17789d30b36130458d8b0d004e05445a780ab053a130c4878ac317a60334168849f133a05fc04d40d396b60e9431a8b4f10960a740cc81790b362b0400b867f159a303c0fa81110e22034a07fc03302a2029c06d80e90c6a12b438e80cf01b22c3204ac03b1632025204dc4ad033205e44368a0d066e026c26c40d9969e0a7429340958e3a2d5c07480a701b618d401984ad0b9a05442cd89f9169e02ac04a81990af2043401d80ff0066029c0a880d9169d03fe5ad86a5019a03fa074c03b0f89036e5ae803b00b103660cc834704b602444148603074e2bb433140a9969e1ab410b80d8814f00ec053841b01b618ac0a880a9014e2d3c5ad80e90066036c0a7857300762d4c40380cd03b6272410d831e829f016401d40e9806600ec01340e19d362d5c75886b30a0102a6053803b083600ec58c80db0c5605445a980a7007603840198b57121e2f4c24f80cd0e7a02a440381db1391038606d8033169e12440a880cb0e7a029c01d880716a618ac02c81db1391029e01d8b190e3a036c0538b5b169e286401980e9033213042cd8151146a0a3c112821b063e217c670839e814f00cc05380db095a05445ab80e100761a94066862b093e1cf42e68a4282030b141718b66814f34a401980db02a203840748d01095a18ac1db80a681d300cc01d802681c3016401d40db80762d7402c40a98f4a2be456c899513be03a4561403b8e3a2d3c01d803301c2068c2608bfe807702a41d28b5716b62d4c1db8b4117a626bc24f879b01c218ac01d880702a200cc3bc8b1f019a1e2441c873d054a053c4e440a980660384054862b098213ba063cb5713122bca054cf0301520e947768e11006600ec1cc8d1309a22c8c6cc8da10e0216fc0c38cdb075e05445ad80470e2233f43148a3f1206191c2ad81391e1e1f6475885910cae2d0441c8f2b0c96194407084c10c56166c7e48b571d3621cc4c48bd31d4a1294066872119862af40638ef716fe3c2c1ba80db1e3e2d2c0f28f6b14f60b3445b8a4081b71cf45a78f171882322c1ee83e1025e2dc46bb852081532d4c01d83990f3603840a880a901b6040401d8b2310722d5c0a74101806603843158b5b0a1a2d3c50c84c10b36)) (q (ReplayFast.packedGroup 6 0x169c04f40e3969e1e1c1c3838300aa2d745ad849905d603345a7812716ba2fe4198828d05320a8c063c8fb0dcd027e5ae82b90c56301424c82eb04d6028432d403596ba169c5a782b909321cf432d401396b62d74009820f0f362d4c0b4890680272d5c439800b0082004c0cc8b5b16ba1d0c5a78579021a2c7c08b8033134e36145488d13021616fc51381f71dde38440768cbb0d6a336c38880351e561c8402d8b8f08e626d40708b41122e033417f809f03e601240c88810813f2d742bc8b1f0e62166c01986071a262d3c0fb8f6b1412038c06381790d2e027c5df852502d6193a063cf7d16ba1294548810b0b7e32ec35a81e319b60d8c103855b0fae2dbc4078b531bca240c19d8abd1dee34c45bf8c4d1f2a071c17a81c50d2627f47b78b59102a36640ca405b808206642bc871100b600dc0f9876880b7002c5ad85790c0e033417b40358e6215e40cc87430c0e195c0a48a1e80272d5c0098f2b1dde01046c28a911a26042c2df81f7163e03b465d86b503c6384466d8363040e156c7ce800b16ba12947be8b5b1ed600cc02d80c71682241c4c981391d363a9401a40c7969e085c356829d0e22269c5ae847d019a1d343a18607029e094a02dc903067604e401acabd1dee24ea009cb5716b62c7c00587110026031c3298034802725bc5a78b5b0146002c065846b00262e940a58997006e293a009c96f0082002c5ad8b5d0e86032c23583db075a221c30381b500b6265c3c38037002623ac0a082d705921c1468e86050ed1052e3918b53110e2c7c5ae87430c0e2d3c01982c505ee196c16a81930c0a068c68287e50efe28ac3fe82d7084e0bc40e7833f067905065ad8d0507b205041c8405b96b60eb4235860702950106020841b00b506de390830880b72d5c02d414b93f223ca02dc04100b201040a58b4f16b606dc5ae80331232269c066871108fa002c25b86070af2016c17b414b80822c74019821b08ea261c5a98b1d0ef200240c1814a843706dc3f5804082971c8439187a5163a0c240a58595150e10da0dbc041163a1de453984d70b6e279456140418e3a01045ab40ab83ee2cba020c041036d010e0e282f480832d6c1d2804316ba2d3c0208b5b096e181c5df80cd0b361c643168179124e0a7434b852916360e3432880aa8087010c1d28b5a80872d4c3cd80cd163e2d3c5ad8033110e269c02182d316ae29cc3888221108226d448b8ac304360b5c382867707361d6c4a3822484372d6c00f80190c0e0d3a021c887169e01045ad821b10822d5c539804305ae0b3c38288eb043e1e1c162404380662d6c066860700860f62112c9450ead0886092808d14ed087e5ae859b096e27e210dc80700822d742cd8b530f36087a020c71d008220345ab42158ef2033410d856082d32d6c1d2404196b60e940208b5680872d742578b4f0c560fb41f883e70a5a2dc4093865a80832d742578b4f163e1de45ad860714e621f438885ab008208540bc890711da0a745df82e10d2e036c43680cd16c6196c512804312b205a4250848b0e4908565a78b5d0ef229cc58f887d008201542d5880716a61e6c060413583ee04d2060cb5d0c560a2a020cb1f0ef22d7443e8a730b5612bc5a78b5b008200cc5a78b1f16ba269c539877910fa295c2d584af16b6181c40389f901ae18ac6b0820f051620e410f804f009211f41a782c5128a246c4a380c1063e08d443682770e9d010611081790c5a241c10b8215053a1a5c58d8529071a21a4020422180662c7c5ae8b5b134e29cc3bc887d14ae16ac4038b530f3618ac10f828b107211f402b89451236250c4a388df046a19dc3a7421f96ba12bc5a789f90c561d64024828a82a312bc303874302a1086e152817e8417207c0fe84a51ef507ee7b781fa840f3ac43e88d5f0c65080e4138f92840315447c341fd95fa20720fdcafd1f0d07d67888f2483d73c3c3ec41e99e1e3c920f3c5bd0f6907963d487b483c716f43d941dd8f521eca0edcfc91045071e7e48792838b3f24310410182022d720e1c855057d06f62d68842822316cc08841b98dee087a0c1c79b030506d63298a0a834715e41fe41a191222d6a00ac3bd0029022615b82ae8027004c04441178c96045a0bfc78916a905d62be829082b712cc0ad415f86be16e206fca73100e2c3c06f40fd969e049c02480fc827b14fc47a81bf18a632da07ac28f17c2002c25780cb08d6024407a8ba3027903d6048800b0e8611ac3048163051e12bc065803312121794540824d184a094c17b80f5050609e42c0812b0b5d055e5ae85a7037104865a98aff024104261678108826304c45514151873e06d450441378592347201acb5d0d5a1d0c4e584af0c0e11ac5a780cb042e00d41ed829d033616240a7804904a500d65a782170d5a1d0c2578607029e094c18687730f0e30941fe8035026e0a34119414f82be1bac2948655057505262bc846b01460e340b9808910ad04d61a98cd4820b2d741a585a7034205bc4df40bd8ab61f5a005c00b13a2273c561400b8066002c5ab8721110e2c7c5358871017a19c206dcb5d098e0e4a02ecb571d36055a005c00b189e017202dc199053a016a02ec00b0cae036c02e8105129e2d5c43a8a6b16ae2b9c5a9879b006624144c4872102920994166824b0e46239c33b8b890eb60472082c10510e62d5a082c05d0016) (ReplayFast.packedGroup 6 0x161419880ad024e04a409581050c6e187447d87b1173216043f2837f047d002e68984d10076361408585bf030e078c74d87bf169e289c01980090e2233f40af80d30c6637946f78b530e422c7c5ab872316f21acc29c86c500162d7425784a51efa07dc7ce86bb1ed63ac461e8d671b321df45ea8ea5157a3aec34387d71c22356c1888ef91a620d8440781db05ea07143458f95189a352c40a8eed01ea321201dc807169e00ec02a8b5d095e027c2d380c0807700ec01989a7110e2d7425780cd002500ee5ae8b5716a62d3c0048b1f110e1de44f0800b095e29cc06f86990b562a3c01d804902a2196c027403b80122c7c01989a7145e2d3c3bc888714e616ac0da800b1396037c4038b530f360104390872316f224140668711095e0c540d5817b00a200ec2258453087a040c2fd86cd078606bc0d980f280770cc4093812d026605441f1803b0fbe18245c4807d09f101460048b1f0066269c5178b4f0ef2221c53985ab036a002c4e58721100e1e6c3918b79019a12bc10a8d75025204ac22584530bf629e42c086090465013e01989050c12058c0c184f906a201f2025c009163e00cc4d38491145d0106152853080272d3c14e89010e9a0b140b889f905de100c5d283f719e1002602584b70e3a00240258041169e004c25e84bf15da01541118009169e12640094041809612f425f8b4f15da2d6c020821716e6347402786db11261ffc019800900962dcc1658b1f0996269c54589c7152e2d5c48d8689158501065ad83a516b6181c06b800900662d4c0208b4f16b6012c0098b5709960144084872310fa015457f879b0c0e2c7c029877f0ffa28ac48d873b124a20b41638003058a199c302858114be2e942c185f903c1014e390872300a20104004804b0066004c5ab887d169e01545a98aff097a12fc5768b1f099616c43698667010e2e9411e40518012012c265819b1131004e009803280971c74025404d858a013409d404b80a21ffc02540518e3a01040258b4f0016016c2bc805100c22d6c303802100a605cc1bd406180160104025805b0dfa2d6c5ab81990b4215e443e80330e2200245a98aff169e015411e81171112181c3cd838d0e461c840668b3b010e0064071806116ae06642bc887d163e1c4400c80e308e6023425088c1122e246c0de82d102ca08ec22a8b7d09ee02645cc83c7029a0312030c11f00c202641d883c50459021e004803316a62bfc3cd8041058a217c0018037155a06f448b882d01fa35b4163405b80162d6c3038041169e2d5c004803310fa021c390805b01460074167834e81472d6c1d28b4f0066002c020800916b6181c0258b5710fa021c390805b071a0154051849900c1028e5a78033001601040048b5b0c0e012c5ab887d010e1c8402d838d16a62c7c59d80cd0e46015457f879b058a2704001829309320cc409089db054a1dfc51589250145018659d80cd16a62bfc198811f054a02b40308a4905ae1d8407440a392362ba202dcb1f0cce18142e287810b5a016a043c0090336178a02dcb1f0cce181452f8871174a070c05c86c080a72d6c167813080971c74020800900662d6c02580a90025012e0258b4f001200cc42c8887134e2a2c4708b5b00162d4c3cd8013033215e459d80d916ad004e00985e280971c745a78009006621ec02b80530b3606645608b570066166c004887b00ae06645a98aff047a269c42c888715161c1c5ad88ab00b61d24025847c80a7002401980130bc5012e391891a80272c7c443872115162ce44d3878105fe246c2d6888f0d122d5a004c71d16ba12bc28880cd16b600245a780530f0e2d742d3801318460a4c24c8b4f024e07cc02a8b1d0066012c5b8840516a602b46298afb0221014e38880cd16b62d3c0098b1d006624640058b5d0012028c2bc8731014e2d5c43e8053093e049402a808715522dc423d847305360a8c12780990cd224cc57885d102b20d32051c711019a2d6c5ab887d002600cc48c8b1d010e11ec23989b512aa1c8c39089a313520c240198013163a002c3d28b5b169e002402a8b5716ba169c3a180ed10fa1e9458e80330336065c52b80eb14ca060c05140ed873e04941ce8aa916e22d4c14d82a3015a093c57d859512661ec428e8ad30fc60bb447d40a3886e1652043c009169e2d745ad800b01c6181c04380a281c7007c15640a380aa2d742d389390769021e17b8ba9035a06c4282869b0cb6021c32a8d1c80a7007c01080a307a1002601989a716b6004c48c847d169e2d7402d8033134e004c0718b4f110e1e1c1398009174a238442787230e42041a004c511169e038c024812703e600dc01980131232269c58e80cd00162d6c303847d16ba2fe407b808700122d6c019801312322d3c4d38887019a11f40718037024e03dc043878704e607cc00586070f4a2d741d681b502820b5c16487230e4225bc68e83090e0a16d456686050efe2fcc5e1400997621c8c0db80ed158219fc5668b53054a05ec0048b57110e261c4c888f700a5041e1848b7481db34740d681a7020d038e3888b5d0066002c5a7801301c62e9448c89a7163a221c0668b5b0c0e11f417b8605034628a43c081b681c724644d380cd16b62d743a1847d13f21c44129409f96ba169c107879b04ae2d4c0758b9502f218b40cb81ed02ed004e009871101c62d3c5ad801316ba)))) (q (q (ReplayFast.packedGroup 6 0x12bc5aa8af515d618dc014899f051e067c00781a680b7172c1478b511a3a13242e6873d10be05aa015c02b1ba23bb43598eb11e06172c5a88d99030a36140fb81d50b2204e474d831100b6048403e87a31e162dbc5bf8421020d01a65a78af900ee2bec5f78b550e422abc5ae8c150c6e2b241c2803f00720aec53f82a500020ba4561877717ee14c423b80ad100a0a9a015c28f179630c44ad843115061842014c07710ca1de45a88a8703222f3c020402595f22d7401285a716a1009631b8af916ba0bac03b8009016a00ac0128aaf15562ac45598069005212bc5ae402996ae01dc0918077006e0a3c014406995f201a431b80850485048e147809112b62d6c3db85b101a7314c6b48b5080532b245aa402580ee0a3c5ae84ff02ba048c2e385e90c32218c01480b7004a0722042caf9095e2d72015cb550056126438e8b4e80572be45ae82eb01a600ac03b80b5051e2aac5598b5103e62d5c0a1808512b60b5c00a885c82872d5403b828f1591034e5a880d316a9048e1098077010a13fc2e380b281a718dc57c8afb00d2034c38e8b4e81a7150c03b8b5d17de28c4431838101a502d65578ab116aa05a45aa8af900ee305455780fd169e2fbc5588b510a8606e424c80b516ba0bac02a837100d218dc14f84c1148a011c3bc812316b60b14048802b02860a94066874c82d3172c5ab414396aa05fc1498ac8816b2be45ae85a716a101b605a814280d32be45ae8afb05d62abc55980770c6e0024045828f02d20ef42f583bf0b9201b45538069057600c406680f882d3022c1758bf5116a1dbc0668b6d118101b62e4806d16c229c42064113988e044c28d4149989a05244de8168836b05240b4c169036904a65ae8f7d094a04a20dbc0d100f906d60e281b386b62c8c17a407d93d601f20d8c0cd0e2229da004c00916a105ae67588f4820700fc3f3409396b62d5c4c4890f105e111c115851301261cb40814129937a05240b4816a82333c2c7b5811903ea2dbc09441719e561f444b18119127e05c20d7cf031dda3cac4b189eb023201f40b8cb6f02e101f67818eed03d201f20d6c6a1115906ae32d86c0834f15e40b184cd12f5068e4d38873131224144c141979e0615c465641959a62226c0fa40078f0a001a0c9c90f198106463b589831392127c550418787460aea0c1c98908e903561dc80d480a301447b5415f8ae23c0c4f5896302bd05e64fb89610d86170209ac93f01721aec09a403396fe00ca0bbcde716a6168c0f3403386ea00ca0b9cd5f13d5057e0688cb102bd05c64078b7f189a04c40a0816b838a0d6c59082f482bf2dfc785837516b200ce0af803282cb1a4452540339ed600ca094cb7f006707ec105813105ea07140a08033094a3dec4de4107989a26f47c8881f006604a2082c1051abe041a021ca371962059405c8042826b3bbc658410d8ae20432094c13502520bd20b4cf91029505962b880bc80872dbc5bf804282b32d446cc815882bf304440f813105ea0714028814082b307dc5fd4043989a07f40a48141008505461d284a880170a8c318800a815713a40558b50829f2d4426888f8829b3e5c0e340339f2e00ca0a5cf970d2505267ca81c682833e54019413b9ee23e0209bcea70c7904d67ce8cb482633e740ed41299f3a1e3a090cd6703d504662ad81ea822f359c3ea41118d061f52086c6830fad04262a28686820f151477c4105999e3be2081c9751699026e30d89f5013503fe66c8b5481db0aa403b40c781da031a074cb3b01d1038e00c80e281fb1c745aa40f788522d4207ac5a503690056008801481db036c34a40df81b636641b7869501be2d42075ccdb09ea081a06fc1f71a31036e09a8b5081b3007c00d8b5d02de2212069cc05020103467818571127d031e0fb8734818b274443840c1899627344e2855d16b902e62b88d30800b29bc00240a99516296c5018a07060216b2053c32505fe1712051cb4f09221abc5fa82e90de5027e45f86ca813304dc5f2408d8b0208ca043c2eb0c56148203fc16105890016309800480fb3c2c5a28cb080ef2d343888b5480c337444e18c8b0e6e06a44a9807680bb1564394834880b7017477b405796ae20fc53d8a9e80a73dc41004051894a2d92027c2bb074e316a026cb5d00fe0aea004c00916a9012e77680e0807b13a406884d080772d3c248873c806b05bc294852080673e74345401396ae21d4495400b893a2502004c71d00162c7c019800914762d5a005c00b002600cc01a86fd10f6015c08c4013802600cc0048b1f14762d5a009c03500662d4c57f80090e421e6c5a7800b120a032c2bc86fd10f6269c42c8a8b00ae2544009865708d2113c09081d080272d5c1928261002500d60048033134e241401a8bd316ad00d65ae8b4f001615e401a800b135615e40048033095e2c7c390865708d21c8c193845716f2300a01acb530d5a195c07f885708d1002e38e8b57169e002c066804b0e79002e0058033163e002444389c716ae004e1928ac280172d3c5ae84af00160a740bc862d0026169c06d88ed05c2090c01e8d1d03d9004e019800b134e221c5ae84af019a004a005cb5716a61e6c004803316ba12bc5a78539019a272c00585a7036a00ec14d80350036007401b8787070e01341ae80c6806b033401a800a80772d745a785a7036a124c02a89cb16a6) (q (ReplayFast.packedGroup 6 0x1e2c543874482032d545a8801116a6007c388805d17de243c3d78007096e1c745ab81a3114601640668b5d01b21cf4315859b07fe0ccc08082a5170a049c1248a4f015a00bc06e804c823701a41ff800d0fa5045e5ae806902de01b4578400f8c1212dc007819d01c900ae5ac86bb005500460088b5d00b22d52087c0690c12083425b8077051e15e4089816308261132072c077051e069a004c00900ed00465a8802701ca043c00883bd193d043e01384c1041a28d45ad80e516aa1c445a6890f03fe1c740ad85ff169e2bb45ab88a3133903965aa8711169a2fbc38e8b4e81132054422401f96aa2d4400f80890cae0ca419380e4811301a403b800d003e0edc32b81170236133c277861f00ee11942378627173221040448077021e253c00f874716ba06645af850302c62e7208dc07713561c745a741178cae01dc1db88d50e3a2d3a087c657076e01a403b8b5b08d6089c38e8b4f17de215c46a4089803e195c1db807700d20a3c0cc8c4702c615e430484b7001a31c420984a310d6044c42b86270ada34a42c78147169e032c2488a53090a1d7423181d30f862e14158401f803e2d4c627401f80ee045c5ad83b701fa2d3c065803b0c2e01a41478b5b012211ac0658ba302ea066404483d5021e107420c83cd02ba02ec041801f048213ec0404117822e01dc147871d169e2fbc5ab84cf13122db408d890f016d046e0898163179603b44758787019600ec52186090c22325c5ae411780ee26ac38e8b4e815f15e40b180af12f5041e2658bcc816f2b5400380b682072d3c6898a2701b5012e5ab86b31d623a6c7818c3d022e04842b8804a81e319b44a682c70c0a040c2ea40eb985226e2071c98910e6260a06ac03f1315033e4e78ac2816f1ebc51040b5940e284452d40b1985a1a3c44f8172811f2a340754083811e020c1204099958600046624069801201da011c0b100d1007e011801f03f22c02049cb5d096214ca044cb5b08d60f3a042cb5b05921c0a03fcb29136a03c203ec03700620f340c34069816e0902030c12b08e603ea02ecb1d16a9016e41e8076807b06a4309894c805329ec47481ac804b10840cb8d64800b37442ac800500b9005e0f381e30d8a37440d2400b8af227a2003c88716ae03340128aaf000e005c0cc8b50800f2be403b800715662bec147802516aa2d74005871116a9002e01483a51432309401e847d093e30840058b06807b038c005825280531c745a7401798a63172005c39f002e337a003c02514d62d545598b5b15f61c745a788a315f201dc55580250646262441f8007051e2abc31b8163197e002c2bc886116a1002e03b883f131232fc38e8b4f16ba153c66f8b5103361cf43c188f5073e07bc171842b0556179c20a4007804a001c5ad883f15f22d745aa8ab1155e19ec2608a7b15562acc03b863701fa26245a788a3059a01e412588eb007e0b545a885f50b9a1cf4596838d139211640ef81cd00dd001e60a8aaf16aa2ac4012807701fa2d3c1d28a7b15662bd4575863716a2001c42089b5134a1c84005883f04c60b341e480890236152c5e780ce80172be403b8aaf16aa2ac4012867b16ba130401380fd169e2d44559800708f626d44aa8841001618341d28637005222dc432402992960b5c41983d9158615fc0bd8bf7165a0fac385400795f22d7457d8b5515620094557867b01fa2d3c50c860d0c6e001c03b8091074a2d7426081a107aa2d3c03b84e701b20f94296838d02d9001e47f898916aa098c41f8a7b00ee2bd45758c1500f20b34044803f11ca046c1598bcf149e205c0bf812d000d00965aa8aaf15622acc57d8af900ee2d7457a8aeb182a18dc0128b5b074a181c06b8b51007a15542f980d901fa2d3c1c6805b16b601dc2aa8841136a11ac4d2802880b706843ac82c9198a00bc3888a4e804b2d440128af900ee02445588c1515662abc3038afb074a2d742578b550c6e00f42aa82630db203641ff89890e3a2d3c4518c21160e2724152805b052610d202dcb550e222abc559807713ce01a42358984809f20a44cf403d96ba12bc2e68077001202441d28227051e058c006803d0482104420f8a9900ca127c027847d006203ea01eca4302c601dc1478b5d10be00f43028099122500f603b8b5d14ae28a40cd89f91381009657c8b5d095e2d545578aab15622acc03b863700b6172c5a880090b9a18241478163004a17946738b3116ba12bc03b895b02460b5c03f4025955e2d54558805b0b962be403b8b5100122bec5ae84c91566182400684af0c6e173401289cb15560edc38e803d09920a3c257871d089e2d3c051806105ae1edc0b085b10336332a030c447051e256c04982d5043900f65a780a311aa12440058a3108ca00f415d400d8c12003202dcb5515f22d74013802500ee18dc57d8c3511e208441098147076e12bc38e8b4f09222354232805b00322d4406a800b0079016e61a821116ba12bc5a88b5d0b9a028c22c403d825e2522015cf0316b210840308312804b2be45ae84a51ed638445aa8025155e2aac5588ab315f601dc7be8f2b007a064c3888bd300122d3c6898cfd093e37445138609034a036c54680eb19b600ac57c8077155e064c5a78bef15662d545e9849f16ba12bc5588637077a016c1de8ab1155e30545598af900ee00243048193169e2fbc4c4898516ba) (ReplayFast.packedGroup 6 0xd943e88d9102be336c030886e80e70914059809908ce03041e684c7020e0b5c514884718a61c7465f8b4f1432020457687111139018656780ab0d3e33f2013ce11001201dc07e842f169e344c67e8a270c52031a011c07716b6002401380230c1a0d3c019c227001a255a013c02300c206240c5807700620b2c58f8b5b0012183414780911ba22d5c77780cd0e221c7407c8cfd169e344c74d8125071a13a451380db168a069454681e30f7e009c3bc8b511b3206146c28e1103ee0a5c66d813702ca1a4431989fb017204340198a190eda0472019c0851e562d6c5ab8eef16ba3dec0198247032e000c24b8f6a804f1c745a7807701220a3c38880cd01f20e340928b1f0c1a21f40a2802680c301dc01882cb00462c7c5ad860d051e02445ab887d14560334388871d0e4203e45a78a15024a0e34013c76d02c60b3c5eb8b5d186e20342d887bc8047009c5ab807716b60184018800900ee0a3c30680910046057405d8b1f10fa018c0758ba500e606fc30285470b8a19f2030cb5b16ae018400480770122183414780b30426057404180bb044e0aec5158b1f0c1a21f40758ba5010e17140aa8b510c0a203408a8076810f2d74173851680e70024306807701220a3c05d8b1f10fa008c0ae806301d62e94041880d0aaa2d74265808680c301dc00480910c1a0a3c059815d0176008c58f822710fa0004662803100c605146948b4f05e62bb4030807300ee0a3c041802302ba02ec37f827f04f218142c085470b8a2da40a5862516b901ce0df856b08a9018e62987790391009e58f8b5b0012183403b828f01222d5c43e8723004e00040318023016605740b98cc518a61de405b40638e46009c0008b5b0c1a01dc147806316b6002403b85cf0e2d018e0c885e1198a00c403180770062062c5ad828f01221c4438e891b169e1a6c47e406380e60d3c0c38b33058a0284031895d169d064600480770e2e2d6a0c3c499157d05ce05985dd0b9e052a013c0cd163e2d6c004860d00ee0a3c048822716ae21f4388871d14561c845a78a15001a1c5c0b185dd0b9e1784120814b02e2009c1e94171851e0b2416782bb014a0b120a5c0bb010626e42e289be82772ddc098408596b60eb403b8069044e003404282bb17b22c52075c0eb14b101ae62b8c7480a304ec0b8806b00a2080c0a5414d98262d4a058ca37016227ac77780471d61004603b8011169d046e03b8657023501ae0b9814c808701ac03b40038006010a069c77901a501ee034807a826b12dc0018bfe809f013c03b40c7818e2d42068c13501a1019e1db800300cd060e3138003152905de4e58076802f005c0bb41418e1a1c3c15f409f9186027a098c80f026205040b9c173036505fe6cc8069078105d66cc80691ba20c5a0b9c0030389052600181488253000c0944171800606d208cc003023105b6001817082d7000c0d74033800600ca0afc00302bd0536001814c8263000c0984151800605420b4c00305f9059e00185f682b7000c5db414780060fba0a1c0030da904e6001855c825b000c39f412b80060df2091c0031ac1048600183888203000c58540f180063212073c0031001036600184ee8137000c3b24099800617c2046c2c30cb901f65ae862a80e3272c066871516e22d3c24a8487011a2da2035c52d1a0a02fc0738d1d138101761478b5d0a5205840f7852d017e01ec68e89b280b32d743158878804f315c682400794be31a2001cb55001201dc0068b5700ba00240018077004e2d6c0488609162e01c4107820d0bd217ac2ec821116a6001c06c80cd0e420164391871106122d741478163184a090403580cd0e221c843918c2506122c5c03b8aa5123221c43028a6b09ee11e450482c900fa24a2035cac7013600c404c82bb10e20b24535806b0cb9026e03b828f184a058c5ae80910c86227403f865b1372026c4248a5b116d036638e8b4e816f00c40e44071801201dc013871716b5017643e8b56804f01745ae862b004e2d3c001807717de2d54390872306120334257890f0c122c5c4438b5102ce173405b80d9071a01c44438b1700ee022c01d88c10e7901c6162828f01e21de451580711ad103c603b8b510612295c30280dd0eaa2d5a06ec0370ba903665ae89f917da1814514407b801a132415d405d80b22d52013c71d16a9000e0018b4f0e3a2d52001cb510332000a008c47109fe075c0ec807a800701dc0018b5b0c1a0e9406e82c1004e017400f80d9098218ac51a8b5710e60a3c078838d042200440488bef019a0b94415840700f9037603b80dd051e03c206ec003002201dc06c8b5b004e130451a8b5700ba007c43980dd10b6101c1088aed14321b8c1c6828f006220aa078c0d916a205bc2cd800316b601dc03480910c1a008c56640dd81b2000c5ad86e3004e130451a821100ee2bb400888c481b32d5402c8b5c80231c445aa400396aa03c45a88003076e01742eb85e7121e00445a98b550f5e001c4438b570e3a01644c488a316ba036443c80cd0b360e340c88b71054a02b41fc80dd0a2903c63888b4c80072d4425b8101131e243c0088b5316aa1ebc0038b571146017400f887301c61c74066818300b226b439e872116ba0364199862b054a2e1443c84590492290c00180ad04c61d4c11b80dd056603c4596894b0fde1fa429588310b8629cc3bb84770082))) (q (q (ReplayFast.packedGroup 6 0x12629c8b54802f18cc2e989eb0212044400b4043819a1c44527402189920004034800d16ae165c010819900160d1c4cf86f700321bc45ad402196aa00845918b570002000c41f81630b2e169c147887d018a035443084df0cfa27146508a0f1a7d00865ab8001000620fc2cb80f110fa26242c687050c7222ea00cc87d01a900065aa8b1f00fa04045a984af0c12021403b8b5700220084041805d00020b540b7852902c21f2416b80708003021403e806916aa017403b8b57133612bc304802101060064006828f02c6012403b806900fa04040f8808516ae01744cd84af0c120084041801916a600345aa828f02c621d402181c900c63474000870f1692335c0668b35054a18ac2938948809321d4021886100f616045ab810116a61c344cd860902c6000417f81410e1e1eac07f80cd166a0a940438b4f01ea2d5c43a8177095e01dc0248787024e0cc447584870e0a0b5c3d34087811a0b1203dcd1d00b22702038cb57133621d451e84bb0936063c36b86e50e562c9a02ecd8519fa0d7c03484af00ee2d5c30480210106021400886bb00323df403e81011bca046c7088b55094a3dac0fb8dd110fa262438e8b4f1a260d9c07a81790ece010c0658a2700d23a6c6e88d85152206940f1836519fa0d7c5468cdb0c6605dc147816310c2190c36e85811dda09f44fd8c49017a05940ca8361026231341978088808701dc01b81ab197d00860348077051e058c304808b0482019403a807d09922d5431583b702ce008412e845105d2105a010c0770e3a00ea008c0690c1201f403b828f02c618ac1db81670022022c54c824100ea0194208840f08a210ec17480fb006201ea008c07700d22d5c03e80190c5600341db88750256083c257860900ba01640c1816702022d4c0bb8b55051e020c4e082c50086066c68e80dd006e04cc06685ab05d2024c008844510322cd4527401980fa040403b84c9095e18240428b5516ae025c03e8069023618240428b5500ee2d5c1478163064a021c00c802101162a64120860f04f6019443a89c700e201da043c08500fa2d5c257860916aa020c43a811b02022d4c0438aff0b8a02d405386e90ffa1aa204bc62b076e04ac1078097010621d425784c900ee18ac1db860902ee04040c1812b041e025c545811b051e058c2e2878101a6196c68282d701522d3c211813d131232fa04bcb5300d20a3c0b180190042022c05188b504822064142807500ca1cbc43a8a8b09060812043c32516921eb444080a6810b01f4001811a80fb2d5403b806916ae0a3c0b18609095e13240068b1f10fa01f40458a991662090403a8065010a2d0402789050b1a173c694840f0e222d3c17480cd014a0aea042c28f0e22021c42d8989108e03bc5c38b5a80fb2d5c304887d16aa2c7c257808300fe000c4c480850c721c8404b807700d22d5c006860910fa2d54257807f000626240428639093e2c7c066876b0e22020c1478163167601f40668b4f0c1201dc5ab84af010621f45aa8b1f051e03746b4803701a6265c02487870b02160c2d580f3066204fc151829b03ae23ec097851c80fb196c68282d7109232fc03e80631aaa22da04bca5f14ae25b4463404f96b6013c00140878ed618e406682d8810b01dc0348b570c1212bc03f80030106003443e8b55163e0a3c48689110b1a0bfc1fd862b0b56016402e89c11a52347417480cd002101f60f78077051e2cec021807c810701dc30289b901ba196a03fc19901c901164288076804b3c0c18881051e160092002c00516aa2a2c59d8864800b12bc09c8b5b02562d0407189af093e03340028b51095e04ac1de83bf01ce18ac3048077028607fc39e8059022e0b142b38044800b3df40048dd1095e04e45ad812b1682038c4d78d1309a2069403b8b4f144e2d543888cfd01b62a340f181a31e06127c0668eed094a1acc3048f6b1d62123c5d28b511b32037c4fc873d00b218a41c682c5000a0cd402483631bca01fc0c08e110b8205b203fcb4f0c5612bc03b8f171916051c1ee811f006a0e32039c07f00e62d7a03fc80d16ad01ce0878b50804f009c0b48b5a80c30a3c007815b077a267a013cb5516ba025c0878b50804728dc068401796de04ea001cb5516b601dc1478003006e0244564400396b60024306807700062e7c5a9400396aa2d6c04280090c1a37447958b5700ee3bbc58f80231d621acc0308b9f1bca38440418085163e01dc004828f16b602441138b5710fa269c001837b168200c4066807e80072d6c04280090c1a01dc0308b9f1bca2d5c43e8b1f0e2233f427480171ba2069401189a70e2e38440b18f6b0d663ac40488f2b1d360d943e880270c0a29cc1408993190e27ac5678b13187a000c49e89c7112a03a2013cb570d660214004807716b638443068b9f1bca21f458f871119fa13a400b83650fa237440d287211e56366401380ab13d62a345898c3d00061714545807281073c0c1d280d7190e3a6c0f283650fa202044f58cb1032e04640708cdb02ea2b3a040cd99004d01ce44782fe80073bbc5ad8b5d1efa12940014061963e2d5c43e8a6b018a01843908723023901865ad8b57163e21f453583a516a219145ae80090c1a01dc1478091044e18ac0398b5b0ae23c0c5ab808500462c7c535817f02ea36643228f7d0d663ac47958eef041a38446f28e9b004e) (ReplayFast.packedGroup 5 0x2541cd8980802300645aa8001001200b45ab8077005e14e40b48de51e061acc4398eb113123a6c70884b70c123dac6e88f2b1b3205fc1b287d10042336c61e804b16de004401a8b5480232d747be84a5101e1c74689814f006e27ac0118bd900262dfc67e803d029218a407b8010806f2d540008009005a2d5c0b48de51ba224b45a988731312384425b8c1d007a06340898d56804305d45a880af004100d65ab8b1f003900be5aa8001005a011c5a8402d96aa00b45ab8c07003900b6388871d00060e945a780cd0c122d7409180090422084c25b80770122007c3048c470a362a0c05d817080432b3c0228c86803f0a3c03b401d9676361a00dcb570002011c29c804a80332d5400f8000802b207c028400180022d7400a8b56802f00fc351889c802b000c00a89d91141005658f887d1586271a008cc490049001e0368552800300240b18077051e18240038b55095e00040458a990c5600540d84001800201dc0038b55095e006c00e80370c5634a45a7838d002a010a000c00316ae00440b18077051e001c080860916aa12bc32d89b916a20004322801910c213b40e0862b0a5a14740b782e305890056224844301b100460038b550ef22d5c5398d55174a2034001898910fa04045a98bd90c122c7c03b84af0c5603c40c18067013634a422984610892083c1098211169e2a3c5a8803b0b9a27e402d8b71058a293c056802f007200fc02682a500821b2c0bd86cf0a6d001e5a880070c1201dc2578b5500221de4010401196aa001c00880550e3a2d3a008c00316ae001c58f898910fa182403b84af00222d0431c802111a6123a008c00316ae2c7c00382eb030e169c00881a300ee12bc304862b1a5200d45fa8021169e2c7c0018b57131221f403b8a73091e20343dd809f0b9a055c01f838d019a01bc0e68bda8023004400383588023000c5ab8007030e2c7c25782eb0c56169c01a898910fa01dc38e81a311d62d3c668817d0002252c539880d05ae1eec36585430b9a005401f82bb15da0e3401681d717b5001e0048dd100062d5438e8d1309a206940ee8b1f16ae01247818989110e3ac47958077094a3a6c0038d85101a004c01e80631efa2d446cc8f6b000a053c106809d010238445ec8a8d1bca0d8c319816b19fa15c402e400796aa2c7c5ab88870006004453582cd018a054c45b80cf000d00465ab86b31d623a6c0048dd100062d5438e8d1309a206940ee810b151a1efc3e88077169e289c58f80491e063cac2528f6b16a20044406808117b22c4c7be8e1119fa05ac0ac801680c72c7c2478a73110e000c1668be3116e054a00bc571002d01760c08c49002d)) (q (ReplayFast.packedGroup 4 0x6046248311004a003c00683ff002a2d540008b51002200145a78b57110e2624007859b0d3a01e400980590ad21534147816308260e7c0668016802b059c09081510b1a032477688a30f460dac78b893707c2049c5b84013800a2234002872100e60532008c71d16a9003e0028b5f16b900360028053002a2d7c7be400783762d32002cb51000e00640048077000a003425b806116a6007c007804f16ae262428d899f017e030c16b8b55188e058c304807d00fe2d74169808b048201d4032804910e6103c076863707362cec104400780022d52002cb5516ae00445ad8001000e00140238b50800f1c740098f0300223bb45ab80210d66001c74d8eb113d632c47858bd919fa13a400c80091ba206940f180011c220d943e88de500ee3dac7958103151a336c070804b036e2dbc5bf801d00322d5c4398e1119fa2d6c4c48eed003e01dc0048f2b16b200ac3148d9702c601145e580ed11d224da00ec1fb163e082c00e8128800b00640968b23041a00140134021800200445ad804716a1004e00c8b5700222d6c29c4007800e1c745aa4007804212dc03b801f001218240098b510226311c2bc81630826001a010c00116a9004e7088d13001237441068de5002630744968d99029d004e25b8b5710e600445ad89890c1237ec0d486130432) (ReplayFast.packedGroup 3 0xa001c0008b5b074a000a003c03100ed000e00080030af200240b184b716b618245a8807701220a3c209803307b201ac120400580ee00040018b510332002c0b18b5b16aa15e414781cb082600145af871d17b22d745a78305019a2272000c077000a2d440038b5713122d540008199001600fc59e400796aa000425b8011169e2d444438b571312001c02f812d026a330c064899c800f00645a88175001237447088d990022344c0a78b550002011c0478a8d19b6006c795800500ae001c5a78a2719fa031c7588e9b16ae14e43598c3d016206dc5bf837513d63c0c4438989005200f425b86091bca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008008000000040000800000000080020008010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008008000000040000800000000080020008010000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008008000000040000800000000080020008010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 87, 101, 115, 155, 174, 207, 219, 235] 0x80008008000000040000800000000080020008010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
