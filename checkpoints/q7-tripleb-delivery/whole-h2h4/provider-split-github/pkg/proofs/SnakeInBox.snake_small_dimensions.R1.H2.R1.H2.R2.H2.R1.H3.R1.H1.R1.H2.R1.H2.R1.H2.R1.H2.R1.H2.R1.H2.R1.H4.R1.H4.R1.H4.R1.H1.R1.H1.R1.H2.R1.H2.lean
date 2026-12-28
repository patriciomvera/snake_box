import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x115623444)) (leaf 0x1622bc5382f)) (.fork (leaf 0xe615429813) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x106a0b) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1468dc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1dc33863) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x133e604be)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2d81f) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x150870)) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x124e42274)) (leaf 0x1e22c456831)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ae35469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14b866)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x102145) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e25c4781f) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x141e7c284)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16224446889) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x15787e)) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 28 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x138840)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x157ea8290)) (leaf 0x118a2f)) (.fork (leaf 0xe21a432849) (leaf 0x6704e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846c8a1)) (.fork (leaf 0x17627c4d893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c32863) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13e2444788b) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1538f6)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12c651278)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63dc798b3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x12622c41803) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x14d86a)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43284d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c48821) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x148689288)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12689c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d432835) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1da2c45682d) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x118e2a26c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fa3b4728cd))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x15369f28e)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x5))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x10915f) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44688b) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x176ee65ca)) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021c436851) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x128649276)) (leaf 0x1762d459833)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1f63d4798e3))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043e879) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14c868)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x144e82286)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16625449883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2b9)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1762bc5588b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 29 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 56 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 42 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(start h 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1398c2)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x14a8e4)) (leaf 0x19631461883)) (.fork (leaf 0x1d61b435863) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1418d2)) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1558fa)) (leaf 0x1a23346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1d239c54869)) (.fork (leaf 0x1722c454889) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13065927a)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xc21742681d) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19224444809) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x16bed029c)) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14be9028a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x111195) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be33c6588f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 53 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 44 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11762726c)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a869) (leaf 0x1f63ac6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x150e9a28c)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xee19c23827) (leaf 0x2023fc7d8bf))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x134e624c2)) (leaf 0x16e2cc53897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1962ac45883) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x173ee02a0)) (leaf 0x1d633c668cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x126645274)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b616c2981b) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b635469893)) (.fork (leaf 0x1021fc2f83f) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x161ebc296)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x142e7e284)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xea19431845) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23646a899)) (.fork (leaf 0x1a22c448889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x18ff1862e)) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1d439865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 29 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 55 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 63 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11ee36270)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c855) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0xf61cc3585b) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15a6ad292)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d21a432849) (leaf 0x79072))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e26c4581b) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13b66f4dc)) (leaf 0x1822e45b899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1548f8)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61ec39863) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1d22a453889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13d84a)) (leaf 0x10d1b3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1f63cc718b3))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18624c41803) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1696cb29a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16629451883) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x14968b514)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca19422825) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 48 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11ae2e26e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3945686d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1488e0)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x4e01c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee35c63897)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1528f4)) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xda19426845))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12a64d276)) (leaf 0x1762dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e635c69893)) (.fork (leaf 0x2022043c841) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3298)) (leaf 0x1ca35462845)) (.fork (leaf 0x1da1b43584d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x109147) (leaf 0x1d239452865)) (.fork (leaf 0x1c22844f899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x146685286)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1ca1a432845) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a626c49883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x63e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d432855) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 30 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 34 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 51 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(finish h)⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x122e3e272)) (leaf 0x1822c456891)) (.fork (leaf 0x1b61742d84b) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1181d1)) (.fork (leaf 0x102a03) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c64859)) (.fork (leaf 0x14224447889) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x15687c)) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13e8cc)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a81d) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x11e23445883) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x14f8ee)) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2b4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x14ce92522)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1a433827) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc33837) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17e2c4578ab) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1368bc)) (leaf 0x1622bc4782f)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b875) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x14fe9828c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ce19c31827) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1346614c0)) (leaf 0x1722dc4b837)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x172ede2a0)) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x125643484)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1616bb296)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x19222424809))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be27c4781f) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x14267d284)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xda19431825) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16228448889) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x18bf102ae)) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d439855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 45 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 55 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 41 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 62 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11de34270)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1e23bc678af))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1498e2)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434865) (leaf 0x6b056))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d88b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13ae6e4da)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce19431843) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x104139) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4888f) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x17e6f52a6)) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1622a453889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12d653278)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba35469855)) (.fork (leaf 0x18622c41803) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x168eca29a)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f821) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x148e8a512)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a25449815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be3446784f)) (.fork (leaf 0xea1942a835) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2b44682d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(filled h 42 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 58 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 52 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 43 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1378be)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1742a845) (leaf 0x1da394668ad))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1546a128e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32849) (leaf 0x7))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x10c15f) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be35c63897)) (.fork (leaf 0x19a2b44888d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1776e75cc)) (leaf 0x1b63346588b)) (.fork (leaf 0xee1d439863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x12964b276)) (leaf 0x1e62d459893)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1f63d4798b3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b635c69853)) (.fork (leaf 0x2022043c871) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x164ec2298)) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1b43582d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x145e84286)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1a432825) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2bd)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc2a835) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 56 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 42 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x121e3c272)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1101d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4294)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c4d897) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1c23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1857032aa)) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e23a472869)) (.fork (leaf 0x1d22e454889) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xba1542681d) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3646a895)) (.fork (leaf 0x19226444809) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16ced229c)) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2a4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14c691520)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 49 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 44 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x117e2826c)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea15429845) (leaf 0x1e23b4728ad))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e434839) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1478de)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13f8ce)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2781f) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2444688b) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1518f2)) (leaf 0x19e3346584b)) (.fork (leaf 0x10a16f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2a4538a3) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13b846)) (leaf 0x1762d459893)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3d4798e3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e635469893)) (.fork (leaf 0x2022043f879) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1626bd296)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b435865) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea394718a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x143856)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xca18c22825) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x12e25449883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2b5)) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439835) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 29 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 50 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(start h 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11fe38270)) (leaf 0x1822c457831)) (.fork (leaf 0x1b21642a849) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466891)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15b6af292)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3686b) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13be704de)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619431823) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x181efc2a8)) (leaf 0x1a2334658c5)) (.fork (leaf 0xe618c29833) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a452889) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12f65727a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f63cc69873))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14e86c)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda19416825))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1662ac51883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x149e8c516)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 48 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 43 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11be3026e)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c234467851)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x156ea6290)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x5b036))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x140850)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11218d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17aeee2a4)) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c8c8)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc59873))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e636c698c3)) (.fork (leaf 0x20220438841) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x165ec4298)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43282d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea39452865)) (.fork (leaf 0x1822844f891) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x144858)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda19422825) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1b634c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1622b45282d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 51 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13a844)) (leaf 0x1e22c456891)) (.fork (leaf 0xf617c2d853) (leaf 0x1fe3bc678af))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021f43d875) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb6294)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be27c4d897) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1428d4)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31843) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224447889) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1887092ac)) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x15e2b45588b) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13365f4bc)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742681d) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x16fed829e)) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14d693524)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1a433847) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x104177) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622bc5388f) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 61 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13683c)) (leaf 0x1de2c45788f)) (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x108177) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14f69728c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13466127c)) (leaf 0x1722dc598a7)) (.fork (leaf 0xfe17c2d84f) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1508f0)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x125643274)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021fc3d83f) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x160eba296)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x15222414809))) (.fork (.fork (leaf 0x103145) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x141e7c4f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219431845) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1a224446889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1578fe)) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d439865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1762b4558a3) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 45 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 33 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 41 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1388c0)) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1e23bc738af))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x149862)) (leaf 0x2023045f8b1)) (.fork (leaf 0xe21a432829) (leaf 0x6a054))) (.fork (.fork (leaf 0xca12422843) (leaf 0x202384688a1)) (.fork (leaf 0x1b627c4d893) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15e2444788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x17def42a6)) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x15229c52889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12ce52278)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0x1f63dc79873))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba35469895)) (.fork (leaf 0x14622c41803) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1686c929a)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x148e8a288)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xea19422825) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdedb624c)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d42a835) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17a2b45282d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 58 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 52 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13783e)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x1fa3b4728ad))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1f63cc6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x153ea028e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x85))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1376674cc)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x1ea3cc72875))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2344580d) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1776e72a2)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1021c428831) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x128e4a276)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63d4798d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043e841) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x14c8e8)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x145683286)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xea1b434865) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13625c49883) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2bb)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 38 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 56 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(start h 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12163b272)) (leaf 0x1e22c457831)) (.fork (leaf 0x1b21642a819) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1f61ec3585b) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x15d6b3294)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de74282)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x184f022aa)) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22c454889) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1722d452835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235462895)) (.fork (leaf 0x15226444809) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x16c6d129c)) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14c69128a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x114195) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39837) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 49 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 40 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 53 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 44 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11762744c)) (leaf 0x15e29c4782f)) (.fork (leaf 0x101153) (leaf 0x1e23b4728cd))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43a859) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x14785e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13f84e)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x151872)) (leaf 0x19e3346588b)) (.fork (leaf 0x108a0f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x1131a5) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x126e46274)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63dc7a8f3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x161ebc576)) (leaf 0x1ca31461845)) (.fork (leaf 0xe21b43582d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x142e7e4fa)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x112a23))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1b23544c859)) (.fork (leaf 0x340580a012223846010) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2b3)) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1d62b45588b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 29 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 41 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(start h 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x11f637270)) (leaf 0x1822c457891)) (.fork (leaf 0xf21642a849) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0xf61cc3583b) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15aeae292)) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a432829) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13be70280)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619431843) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1816fb2a8)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a452889) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x13d8ca)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d81d) (leaf 0x1f63cc698b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x18628c41803) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1696cb594)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16629c51883) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x149e8c288)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0xe05b924c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21dc39867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 59 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 52 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11b62f26e)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3b4668ad))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1566a5290)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21a433849) (leaf 0x5602c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1386694d0)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f821) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10f18d) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17a6ed2a4)) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13c848)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e635c69853)) (.fork (leaf 0x20220438861) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1656c3584)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43284d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14227c4c821) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x146685508)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1d436865) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d432835) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 30 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12363f272)) (leaf 0x1822c456831)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x104a07) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31823) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23646b899)) (.fork (leaf 0x16224447889) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1568fc)) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1d239464869)) (.fork (leaf 0x1762bc568ab) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f27c)) (leaf 0x17a2d452835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x16f6d729e)) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x14d69328a)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x110a1f))) (.fork (.fork (leaf 0x10113f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4784f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622bc5588f) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 4 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 37 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 44 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x116e2626c)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac6686d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b839) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x15069928c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e6227c)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19626c45883) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1736df2a0)) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ca2b452825) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x125e44274)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c4748d1))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1616bb574)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b435865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14267d4f8)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b235464859)) (.fork (leaf 0x1a228448889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x18c7112ae)) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439835) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762b45588b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 29 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 45 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 55 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 33 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 62 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x11e635270)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642a849) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x159eac292)) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d21e434865) (leaf 0x72064))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4888f) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x154878)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1d239c72869)) (.fork (leaf 0x1722a453889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12de54278)) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1aa34c62895)) (.fork (leaf 0x14624c41803) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x168eca592)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14e29451883) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14968b288)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d432825) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa25449815) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1da2f45682d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 31 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 48 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 52 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11a62d26e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3946686d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x148860)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c32829) (leaf 0x87))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x137e684ce)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19a2b44680d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x152874)) (leaf 0x1d63346588b)) (.fork (leaf 0xee1d439853) (leaf 0xba15426845))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x129e4c276)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1f63d479873))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043c861) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x164ec2582)) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2682d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x104147) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822844f899) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x145e84506)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ca1b434865) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x16626c49883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2bf)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d439835) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 30 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 51 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 42 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12263d272)) (leaf 0x1622b454831)) (.fork (leaf 0x1b61742d853) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1121d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x15deb4566)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2844f89b) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c23646b859)) (.fork (leaf 0x12223c46889) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x185703604)) (leaf 0x19a32c6284d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e84c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1ba1742a84d) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc2782f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14ce9228a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622bc558a7) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 1 (by decide)),(prev h 60 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 44 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11862926c)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1aa15429845) (leaf 0x1e23b4668ad))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x152e9e28e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x136e6627e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2444688b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x176ee62a2)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021c437851) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ce31c53867)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13b8c6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b635c698c3)) (.fork (leaf 0x2022043f861) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1626bd578)) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1438d6)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13625449883) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2b7)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 29 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 56 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 50 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(start h 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x139842)) (leaf 0x1e22c457891)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e234466851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14a864)) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac3182b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x141852)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619431843) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e23c4580f) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15587a)) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22a452889) (leaf 0x1328b4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12fe5827a)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc59873))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14e8ec)) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c71867)) (.fork (leaf 0x1c62cc51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1458da)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de37c678cb)) (.fork (leaf 0xf21dc33837) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11c63126e)) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1576a7290)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21e434867) (leaf 0x6604c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1408d0)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11718d) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x153876)) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61d439863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12be50278)) (leaf 0x16e2cc51833)) (.fork (leaf 0xba16c2a84d) (leaf 0x1f63dc798d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e636c69893)) (.fork (leaf 0x20220430841) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x165ec4586)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ca31452865)) (.fork (leaf 0x1c22844f891) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1448d8)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1b432845) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d432855) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da2c45688d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(prev h 51 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a8c4)) (leaf 0x1622b448831)) (.fork (leaf 0x1b617c2d853) (leaf 0x114a27))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43d86d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x15eeb656a)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12222408809))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1d639c71863)) (.fork (leaf 0x1be27c4d88f) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14167b284)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xe61ac31823) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1b235c4c859)) (.fork (leaf 0x14224446889) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x188f0a2ac)) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3b47586b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e6027c)) (leaf 0x16a2944a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623c45883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1706d929e)) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2b4548a5) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14685c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x105177) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 37 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd862dc8d28811302243758d22865b0e04196435f9536060c550435d9a320b1403c80f486b70b1410a82b686b31e6c4064357839e1de43e2877086ab34944b48a9a86a32a8c6ff8aa0869b22cc1a24349940237f450243479a32021416280f4868b284450581c88687269461489fc8683347c34a8a1113a90cfe2fa85b4867b17dc6648d1c865f2aac197433b95e22bac69a433988ce113c19bc403080a06f219ac18914fe0cbe55781c8865b0de40de4329902e376c4084323895213046538318823b047408f81c08643363c440431b995216f218cc95117462d9218bca3d148206fa18acd1d04fa35d413c431388ce3462188c48b1a4a2aac55241899a4629ec0c48a7e861f346423a830d80f603c2185cd1908ea0224078430988020ffc0de4307879a0f4c0e04305a3924762129c25320750c0e129903885ff094c81b42fb84a640d20f5c1eb1ea50bde0f58f5085eb07ac7a742f383d63d32171c1eb1e9507ce0f98f4485bf07cc7a142d783e63d02168c1f31e7d0b3e0f98f3c83f707ec79342c783f63c9215dc1fb1e450abe0fd8f20855b07ec78f42ab84723b1a154c2391d890a9e11c8ec2854708e4760429b84063a92111c2231d290a5e1118e92844f089c7434245844e3a120fcce77048a07e47344293848a3992148cd130f110a3e68986ec82b734440ad40439a22010a146c96b17210a2e40b8dc710290a2668c804101e109d63ca881484e31d743af8d3484cf253c5d18b6684c7253c5d1898280b7016c0de4261a09a413c4b68d2484a740bc0009030845b227444f88a1114607245148a2d1a69087e03d8072843b1c2469241fb9e36073c78e41f39e721e8479d41ef9e5235bc79541ed9eaa3d5c0cec19d0f82346a0f5cf4703a63d2207ec0fd1de1002e0058f011de207b4005823504723c040f58eb71d8e3b640058f031dc23baa0f6cecb1aca3b320f5cef11d5a3564757400b84a607bc11c8ec9046a3aec1168eab04463a6c10f81ed03e607ec10e81eb0016475c8ea8e2a8017002c71c41eb83d6391a10ec21d1ca107ee0fd8e5e83e707cc73741ed83da39fa10fc21f1d1907be11c82350406088c1138edd1dbe3b347638eb71d723abc7538e951d0e09840fc81ef1cce39a47318e5701aa3952130ce770e7639ca129cee11ddd09161228e5303963952122c1ef1cad08e675e81d11d7d08d6101822d1d51080e11a8239040607e40f78e791cf639cc7338e691cc6395c0658e548473089c744423584463a5a116c22d044e087c745422d84463a62113ce8100063a0a111ce8f039a3a4210fc1ed040639f20f6c1f303da39b20f9c1fb03e639720fdc21d03f6393a10ec21d043e47548e98e28843f002c71b421d83d63912101c1ed03f239aa0f6c1f303da396a0f9c1fb03e639320fdc1fb0406474c8e88e268407002c71a41fb83d6390a0fcc1ed03de39620f6c1f303da392a0f9c1f303f247448e78e2483f3002c71941f383d639020f7c1ed1c9207bc0f991cd239638820f9c00b1c5d07be0f58e3c83db07b40f791cf239a388a0f7c00b1c6107b671f81eb9a2a38ea005cd111c5900260048dbf001507a60048dbd0015079e0048dbb001507960048db90015078e0048daf0015001e0048d95001500160028d45000d074e0028d43000d07460028d41000d000e0028d3f000d00060008d3d0005073e0008d3b000507360008d390005072e0008d370005072668b8d131a61070668a8d111a5d06fe6898d171a5906f66888d151a5506e60058d0f001106c6685800a835733fc00541a9999a002a0cfc981000d065e4bf8006832725f4003418992f2001a0c3c977000d06164ba8006830725cc003418192e2001a0bfc93b000505f649a800282f71ed400341798f66001a0bbc7b1000d05d63d7800682e71eac00341698f52001a0b2c7a7000d058e3d2800682c31dbc001415f8ed2000a0acc7670005051e38e800682871c6c003413f8e32001a09ec717000d04ee389800682731c4400341378e1e001a09ac70d000d04be3858006825b1b6c00141278db2000a08dc6d3000504663688002822f1b34001410f8d92001a084c6c7000d041e362800682071b0c00340ef8d82001a076c6bf000d03ae35e800681d31aec00340e78d72001a072c6b7000d037e343800281bb1a0400140db8cfe000a06cc67d0005035633d8002819719e400140c9800e19dc00240af800e19d400240ad800e19cc00240ab800e19c400240a9800e19bc00240a7800e19b400240a5800619ac00040a3800619a400040a18006199c000409f80061994000409d8006198c000409b8006198400040978c92002204ac6450011022e30380088107164c0044081893a002203ec49b001101de1b2800480e30d8c002406f86be0012036c319000101ae188800080d30c3c0004067860e0022032c3050011018e0bf800480c305f4002405f82f6001202ec1790009016e09e800080b304dc0004057826a0002027c0ad0009013605480048097029c002404981460012023c09d000900be04d8004805701a4002402980ce0012013c0650009009602f80048047016c00240218056000200fc025000100760028023000d006e0028021000d0066002801f000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc722a4ca7f1a45000e00186ca8a83276468f453d93ae347a29dc1cf0281107e20f8d228a73073403940f981f23462078c0f11a3103ce0798d1881ef03dc68c43a5874a347a016c1cb00590e8e1d18d1e83bf077c68d453783b2346a0eac1d51a3507760ee8d1a8a6b073c3b8427784ee347213cc2791a3909ee13d8d1c875b0eb468f43ab8756347a1d3c3a71a3d14c63f78d1a8a5f1fa468d452d8fe2346a295c9cf1a3d14a63f58d1a8a4f274468f452583d23412291c9d51a3d14865508d24894b2a6c6924009801234321a8c5b71a510aee1a88d24854f073436e42279a361efc60287ee808330542148b62807f010401f8d1f0d2e346a05cc2bb01723c3c7888f071e0a3b8468c81251de23bd47728227018b3b2c0628ecc81730a9c77884a51a323b8477282271d9602e4766451f8412147617382bc83af075c68d451b88da2bbc22845199f12208c7c545178012189432545158396262c358868a8a27346405b812301e5144640d82748a1f0ca421b881f039100a601481c08a1b30ac5f78e0517cd134e2698e74854f0a9c77c44ad895a4672285c4ad233512961538efa89431294750403b89423ac2015cd1f007600ac1d345099a46254c57e8a7a8a0f274c68f45039a46119c2368d1f12a62a0a27fd177185a45e21ead09d07aa427a27ecfd9114a3f6a27dd0dd1562437a038cd1f074a01c41d344f9906208140e48005038113de80a82eb202513d67f38fe91fb23f6c7e68d911f8913ce84e8a13213d13c64478d1c89df11346af845687530ea468f431386263464061828889172ffc245449d868a12740e444ed819e18b415e44eb82e2242468e44e588a6368422644e3955a2aa469a44df94860cfe19f8d2889bb346407c8d4901e906462c081910a8913664cb84d78d22274226ac7c50f9606fa175c2eb12363472243c2c905650e76115822903790aa6242848705371c1c3a44239873a34a2103cd1b0a96081c0ec42358f3e2032101cc2b06b107ee68d815705a6075a0f9c7d90fb606fa0f7c1cb0d1507ae3ea87cf037d055e0ab87871a3503f668f898917fa276206bca49148a06fa005c1ef09aa07ac0f982231e6e07ec154829b0016080c11a82391e2e3c1478c8ecb1dc203f47658f051d3a035c68c40fd9d4a3ae407e8ecd1e0e1cd475740fd9d8e3ad47628edb1dd603f477e429b85363b547708ee885533b841548eeb1dfe002c78c44d583da3d820f7cf751ee613547b181ef1ec913561118f3305be0bdc163c1ed1ebd088e16384d5054e3bfc11182a91dd9135678a82a71df23bc47898f071ad23c12153c2231dc23ba2113c1f91da1088e0fc829b1dad07e615384d509ae088c11384d303f1135e2528ea289ab128475944d39ce61ad473844c9a042001c81144c5a0b6001482e44c3a0d2130c834837f20d5130e68f898d20d5130688583a1221912d625a916f182e45b225acd1f096a45b460c916e896b346c8b6856b22dd12b68cc8429232d12ae8dc81e923750aae8e0800923850aa614d8edb0556128411a8eb685370aa425584a5053512ae2508eb4894b3a7468c80871d3d09ce1398d1c853f3f6414f8fda89433ab410e8eae893f1e54409449d929a276224dcafb15f234d224cc4290b7d123600083770919125e50f8d34892327f450386a70912072450b8d3489132854244448d864e0c72245cbef1c0e2fa2244ca1b039111e65ff8bec88ef10b422344738f420874445827288e326245fe8bec88df347437d874b027e2252225cc3306b2112c4b384488897105c4fe444986b206fa223c99f134a113a222c811086e043c0e4444196ce37e45b4443f8272050c3a5443d87ea22d41b5443b94f2348a21bc80d02c620421fac8b711760d121f5c3f507d6070213ec27d1a3910d62dd8d288867243c3a4443196622ccc0df442f8fda346a216c98908ce347a214c5d71a51109e105820d0379108e067863108a110862a485531a6510764b58aa4883304740e0803901f5105e4ce89a3037d02ee05d80bf0379105625f84bd0379104e2a585551a6510466918a7f1bf22a0209ac74d026a1d22207ca7b1a45017e139827900be103614181c0881745445d391528813348c0e486e1065e2a02200c82b1a6909261248d5104990ffe3f081db1af207521fdc83d107234d21fbc98f037d0fce40a8dc310250fbe4578d3487cb2a7c69243e3967a2cec0df43e19f1e3e921efcfd9050e3f6a1eecaa51b9a2a7a1edca831a450f66254836287af25ac61c836487a72a946e78aa2879b2e546fe8b9887971dec3b843c9825e04ec3a741e5a30207948c143c79b120aca1e2c77b037d0f0e0e4894d15050f066928b0d06a10efe3df8bec877b42e486441e3a22e078c88c43b1a3460ec21ddcb171a490ee66d585bc876f226468e43b3895216da1c0c38123590ec61c091aa87432c6c692439f932627421c6c4a307190dd648a890f123e0dd468e439d8b7e361c2da439b8e9e370c3a843998f0207221cbc95f15450e564258770872717542dd438d9a5217d41b1437999860de21c5c81d104234d21c2cd1f13a238044e74381a34e079c8d443798f3e223a093c127037d0dd611082b086df1efc5f9436d901a377c407436b941a283c69a43699a361fac6ef87e886cf25944fe43639a52083c1b1436593fe38044fe4335866a348a1b1c5d10b79)) (q (ReplayFast.packedGroup 6 0x129233cc9e113c61112113c2270cef374c2174675985608d2339c0eb02121d2a338c8a1039119be2298da3089d19b67db8fcc8cd719a46fd866a8a47347c34a85228cd71aa46198a028a473014283c5071bea148a334c6a9186628020cfc19f0aa50f5e35983d68ccf04e437f816d1a39198e58b86628ccb349419781c912be1532331c7070d661d22330c0c308c6114a0bacb6302ea2daa158c2b11af20ada32fc68f03dd197668e8793113e15da32dc17b02d215da32cc7531b9a1d3232bcd1f17fa254c32ac527020615021e1cd23066a0cbc37483c28ca70cbc0e4894d0aa919465fe8b270c85193e69482150c9b17541a841918aa20642325c703054d15ce2b985448c931efc3eb84871a3501064a987850081191e16082dd056d191668e879f0e0e330c27846438bc618022f7c5ef1a3903066918ca70a1102f605e80c103790cce4ac83331a45190668f8557007a0e9231fc2771ae609e231ec1bf0c3207ba31dc7970aed18e661780088c6b08842f3462597ee2fc2311c8f50f7623ba310c12b01e5187e68d85371ada077a2ddc345115616ea30dcd290852083c21a46198fa21f340df461385ca0af20c0c9fd1402060422246118f8e1f0c0df460f8d2207ba306c1490c1705bc29d4609874e36641d546079a461b8c65385b68c0b1f0c1e545b79a46254c2db460383920d144b08a068c032dac5b4894f0bff1e0c0e445fd96562cb40df45f9928e15722fbc8f50f9223ba24ec49d1a3d17be37d88a10bd30edc6ee856e8bcf030c2eb4141837a109c0a045e397462e940e445e18dea161a2efc7c917fe2fca0c7c0310182063c01645dd9a320b4c03c80f0897312ec25c81bc8bb7021420d45d98b9e17022ebc2e50592063415e448b8f92122a2e9cd1b05a605240eb45bf8e420a9a23dc47b15fa348a2dec38f072206f22ddc36b114e0d122dcc9650ab916de6918aef081d13e683d908e85a341ec8494297852e0b42264cfdf1ff113167d98fc889873ecc7e742e385c63e920f6c1ed1f0112d67b48f80895b07b47bd44ab9ed23dea250c49309923fd2249c309098a3f82184c30909863f2a184c309096a3ed2184c2e309563e9a171c2cf05c63e42167c1ed059e3df210fc1cd00260c2410f41ed855a07b47b5448f8742123a1cac829040213e2182c7cd165a073c3cd877d07290c0661f878a81330c0404c4133892604ca022c49300890a9630085fe848b18ec152415d8c7205720fcc1f91dea09142508f0c855b07e415683051ded07960f284ac89a7134c25645b5a29e45722d9d14d22b916c6896913e8b5f44b489e45ada1f60bea2d5d0d921d916a686d90ea8b4f436487545a3a172432a2d0d0992155167e84d90aa8b3b426c856459b84c2421a129cfff04a5166680082528b273f5c7f545919faa3faa2c7cfd71fd916367d68fbe8017002c7ce458b80163e6a0fcc58b03f23b4a2c5cecf1dcd0aae8d882aa85ef46bc15542dfa36246d2163d1af236902e605c8f84852702e47c1400b8172002c7c3422385263db205cc58b058e0bdc16f80b904463cd22c5c2931ee1142e1498f6e855746cc1554381a34a0e02256d193095913de8c7850a83cb45ac0f244d3a2d2079217fd16705fd13068b282fe85f7442417d42f5a20e0bd20f1d10503c6130488841e383c64472130d04b04c10bce82482f285af411c16b42d1a0860b42129d01104a50abe80782ae854740341514297a0120a5a264cfdd098b3f1c261cfb1096b3e8c255cf8d05c73de4167c1ed1ecd0ab6785824483db12840f682e3059e3cb478482ac83db07b47ac44a19de60c167678ee28077398c01d43039cc200ea155c303055612ac8df42ab8556471a181c305060612ac8de4303855647120f2c1e522fe12d48ba41e583ca462217fc2ff22fa12d48b942ff83ca461a17dc2fb0982445217dc1e322410bd617a84c122250bd60f1911e84c30bd417d826120b10bee262906685eb130c83a42f385e60bd4130905685eb131483242f3898641ca16bc2d705e6098482a42f3898a418a16bc4c320e10b4616882d704c2414a16bc4c520c10b46261906e84a7094c16884f7203d0b46264902c855f0c0c15784f720390abe264902a85470bfc15184f720350a8e2649028852f0bec14b84f720310a5e264902685270a4c17a80b91e620b5a149c1ed1eb9091612282f305a20abc797424583da3d6a01dc2a30076128414b82450526134a24bc03f1a311246880846921fd107644e88a11146227c248896103921a9c5008489092d10065568aa908020cba0b6c5f70839017e02f8d1c8283073c0d1816d028116260cd84868a07118c2814587839a1b8436e449f9036127a039c1cd00f201ca253c3a1159a114a058c1cf094e052c0a04091839a02c404880728797073c1e5405580a20154619880c85f30bac17c4263800a098a2c2c82904023c1c782875b09f204a468c41db856635ec15b41d99a3607646b581da8b0734a42de8dad0b710d7e1af8d248b0316f4694457d8b6a34a22bdc5bf1a5115de44b8d1c8aeb224c68e456f912a34722b6c8911a39001e003892c8acf1fcc68d441b8836348a2aec001127d079e0f38cd68ab700144c141e983d2190207ac0f51a3115660e8871e8aab2a046914553954634922a7ca9d1a4915365528d248a9729f46914093843a3454049431d8002) (ReplayFast.packedGroup 6 0x1e5461c880f1bca204a3f3c81b0f2620523f2cd290bea083c2c1437986f234723f1ca4f14a606fa27acfe909ea3f0c7e640bb837a02ec01647e19a360b2429b43a99a3e0ea46cb83a6805701c401581c08fbb1ed489c452591ee304429247338e661cc40df47cb8e0a3472305c1a30c151f1e411832886670ccc4ab8d1e8f8b242c27847c39736376c5ca4087810e34623e0cd1b0aae1ee23decb651baa2daa3dcc03d03ad1cf64b4855c8e47347413d8d5704ed1c7616982468e2f263c2fc46ef9856264c38e417f92c60f92093c7bb0a59037e06f817f024d1b0668f803d0abe0e9235fc5410caa064c0e4464b88f61da22b9c7230c95151e078804901e5081648386ee8403151c2b941679f123e2c1008205038101860eb80610a6d018e12380630495048e359874c824304840918d32828b05140b3853a8c47346c3c28bff0a5116b64878622876734a42e783b28b3700d40cc81d6855b07e4156873d1de10d9661c83590e2e0d92285c5d50835124624885ac83c712440f144938d7e142a14bc68f052d0b5e34782d680771afc01d84931ff10bce34782f28b1b1a3c2cd42938d7e0a4a111c6bf044507b601d86bf03d902e635f80b886131afc01d8308895b00ec35f84ac89431afc01d84a085c71afc01d82e2859f1afc01d82ce855b1afc01d82ac83f31afc01d81f889ff002c2c644d389fe134a0f2c4ff03c90bfe27f82fe898313fc26045b18d8216c22d7c6c10b5d0bd624882f485f7124487e82fa8f6f1b0489447b58d8244aa3d9c1710a751ec60d081a503791ebe0d681af03791eb61ef8fe68f572fd45fd8d348f5307242f18961172d03de07b8d4701e91e9e2a58df50a911e9603b81c08acf346c2b38dd5085d1e8e68c8467006603c23c6c6b3187227f23c5cfd9053a3f6a3c4c37706fa06f23c3c195090d03160628d188eff055c3c2824e8ef3243c40b477392a207223b8c2e7016a0ada3b7c03b0d7e0b3c28c83e08edb0f3c1d3476b85a603c21e7c3cf07a234ca3b4cd1901e6354407b46d98db234921eac3d5212241dc83f47678ba2085412447658ada37ac2784763930a262c0df41db81860b1431681da8ebf26245f6470197fa2fc22c5c94916c5002e35f858b0ebe3ddc3ac870100151d7e149800a8eb307dc7b146c1a2462cfc89246bf9e52055c795403b80763462347c68f0d82347a248cd1909221afc68f4701844602e2329c6531a45011e3918701054d00be023802f01e91d5e355860e8eab346405f82c9006203c23a9c15503ad1d1e061867c8e8b066439b474195de195a39fc1bf03d61c9e39386ab03dd1cf678381251e091c4e3898b988e77118c22c47398e461c9c0df42279a36207c3df822686af06fc1f1879d06ad0d4e0298736869f0c741a78353186627f239bc03100591cd607481070e95035606a80cb0e911cbe3a780e70e91067e0c2819e8c03347c0e48601129e065e0cb85408e3f30cc35981eb03011c76602836e8e3730cc35989fc8e33066468d434f869e0c7238bc967037d1c5640d8795101d1c4e0c28b908e231d643ab8d348d5f1bb4357470f90361e4c40b453d90361e4c145449d9a3e0d1424e408d8a7a150203ac08d00e91c36214807300f20954125470b826e04fc3a5470990360722378c4a50d16153409c81c88ddf207440846ed827604bc3a546eb9fb222b47ed41f99dc207e2181c03f01e100ee181803f00751b9e83f90908dcb3e2441b8f8a804b03d401280f083ef3e240fb8f8a828f34940a38d1c8dbb284433546db9a4a0cbc1ee82bb12c61bf40e443dd87ba349236ccaaf0dfa148236bd13522891b5645881c88cef19dc29846b7846a1e7c35b46d39f1220c47c546d19f5e3eda367cd1d0f2620540bb83b68d9b34743c9857702ee2052365c155048d1b2650885228d8f3f644588fda82cb15bc0b284f087070f6c09e840e84270e241c181bc8423084410981bc8d8b28046fd8a028d871a9c50046c1a07a255c81f46898d12349235fd0ff08f644020a3c6ff0a42051c2b746bd8a9a04e425246bb92a62db235cc79f185608d435bc0e910291a6e44e869a893b072424e894d0a7b370429e46af887e152231dcd1d113e18ea07ecd1f12a603f2044c08901e11a8e7838f05025204ac0e0469f8a6a06fa34ec43108e11a36371854a822f045c34680c30cde119c68f847b08c6348c32b469b914634d234cd0d521cd01d603a85388d2f02ac05380eb08891a363468117014e030c34b846708a60e8434c80c3058a076a34cc6a90c9230cc0c046979a4a2c5c08b8d1f142219a2347d03d066640fa346c2151a511a1607680e50e951a0e0618467089e0df41bb839c822f34a4061811708ce113c1bd837d06ee0e743248c33058a0acc5938bed17fe346c0ca803d0bba06f208bc6850d06045a345cd2512be15340c98a06822f193c06182c50566347c3248c33164e11c42c481ad035e045c68d46898cfe1a1e19785208d0b1a0c06182c503b51a0e10a8d288d030d140e4895f140d19fe6928dcf0dfe199233ec463089d19ee29480ef0a5919e65fc8c031a69142660a8340822f347c6948351182a348c4a984291a4a08e419e8679043a01cc2de81bd089e000423d85090a06149c08b832f0d22206c0df879b051519e668f8d250cf60e846fd845307ca11ec5558aaf0cf2150233dcd2512d6))) (q (q (ReplayFast.packedGroup 6 0x52e0a5853a90b7330c42d471b962e1c6a320cd1f08ce19020b0c3df1f85057e0af816116c524de3528831117924d67f28faf098924ce5ff87c917d124c62b585368f732ff468f856b17fe1ee468d4295852a34ca350c6b31866204232fc6a10cbd132626482a2925f1e8440643a39b3e0e8a496c56503ad24ae48588430bed24a61838608924f1a540e447f7a1161fda27acd25233e33148d043fda15e0ff48578d25148642c21fecd2307fa42c214ecfd309e90a6614e8299038124967cf82171f411eb668e8fc51fa21eb2096cd290b9e0fe41a84119825a04642a549238186119c22743b39a5218a41fc83b291fb027435888fc91d734a4475857c924311ec68f491f8fba45221dfcc05077d246e5d18b6a92331efc469491797461ef2488c2e7019e0ac2482c2e703360b2405a862b0579115622a8da508a5240e24280b708a11d1e31687468abb06fc3f1855c91fb105c362427d881a09f2156c0c5055923ee3fd909491f3173c25483b31b1615ea47bc991132e06fa479cbfd16d523ae6d9843491bf212c42681be91b707340df48d9834e184a46bc087010a152a469cbef1c122fb2464cc2b164e2fb215cc2d911920ae2465c62d0e5114d63ec8534918f2e5c6ff8b9884071a941018329037e1c0c39a48c582ae05545b148c188fe117422846459a3a245432243eba13a0fac84f48bf85463f8c7fb468f82e202c2151c68f05450a5e3478296855f1a3c15745998d1e1662129c68f04a515ae60b856b1a3d22f63e9890f102122ee0618d18819b262468f83f908be111a028c0cd00a200b245ccd25067a0a3245bc5cb03d122d6161861286930d2435386029167029405086b310c922be599882a8da33f9c27a84fd0da104f609e8a7314da1afa405c6a9101522ae3ca882510291b3668e86cf1b9e1b3241bc9a1106d20fe7c4883f1f15229e692895f15560f4a452c6b3121e10da44cd09d1442427a3ffc67b0ffe14b2331c9150cc5225e2e681e8912b268435889fc91272e4470a8b92912324543cf889a8ccb1b64332488f91e623e469a488d8d52207c40847e78fce1a22445c00503911ede02487b690a7349419788530dfe0aea41cc6ab10710a162f189631735017e047805e84ff0a1413f8d3291131f5c3df82b90586346a443c6f90b0d05ae68e828102d61c8a442c2eb12120d6a441c6970cd51cc639881f28ad715ac5ff8d1a8d1f401416c900281731a3c05c887f1efd02e605c8f9690ff3e247c58d811eed21f6314867d87f219f243dc78512a621e65b08e1516c521de16180cf0336147a43ac75b0ec207221a5cd1b007e0b4c0ef430d9a3206f405e830c863b0d2c18e48739a3623d43114871984a287c4ff486f93262c9c6158bfd17e5153e5b28df716d10f661ec8d2883eb1c8439281be83e307d40f88d32894b34942528e0b0a9d21b6571837f089d07de7b284b51a363e4c7ca81f71eee12aa435cb8d228121a606182c905690f1e17586b310210ad61e382b490cf15243a2846988d2347a432c1eb1019218e35988388c27082430948619a36206c3c0852c90bf2c3442ec3a108a1216e3cf8c2b17212156042824690a7349419781c912c61532394c2c501860aca2c9c7290b26346241cc915046920ce7ec82991fb50ae61598d610571164e16282b28b1f164c2c78fd91fb63f447e28d911f8520b631584150af91ed6162821505791db611087708b6310a43f242fb9a3e10843b642d785f616c2151c2a305ad0a4e1498f968d1f02e47cc45b18f6a16c2179c7b522750986179868f04c2422240ec2f321091fee179908281a3034441942d985b234623f7c0a910591e9e21888388ed7028c3fd4693813e026c4d487ee8bcb18c416280c3034e184a2edc0a310390d4e69185e50bb502ce05983528d07346434886930ed6346a324cd8d0d0518d63e986488c1b18b431a45bf909a1b8c2df460b8316183226cc4d91a3d0d1e68c8463068d087e006821e86af02941ab457394a615ca25bc4b70c151d163d38d22817f02fc3a245078a0e347a37ac84d0dea1b7c2df46098c12347a147c087051d12d624984b4862b0c5468e47658eca3472428c7a10f3e09f41738d1c8a7326a44d381be818f031c29c484f9a5210541a840d381a6113a424cd290c560d421e9c3d31a4921064a98d1e85eb43dc17a483d8d66203241dcb3f06a120e60df81eb0f32211441548378d620602419c0d3037920be68c80c301e920b62f1878316c920ae3be8534903b027c51e89690ff51c7e38f871a901f34a431684348e3f259438f480b903e204a18ac2e7062920264b186b90391201e162824a90070d5c0df45af895e12c40de4491890a11621abc0a1013a21141ab42e3892216ba167c2cf05c60f840fb8f768f6f346403f84dc8c7f2c9c61485de83c7438c3db90f303c5013e31f8d1c8097012c027824a80930124026824a80bf006c00b8d1d05ce017a384c81f0e11200642c8857037d1ffe0bc81c88ffb006c00c86a31a311fee21889490ab91fe62798d1e8fef42746d3909e87ef26541fb457596221d221a1c96b068515be2b78dd90ae91fce3e78c2b167a2fba146cc2905191fc60ca8199037903de07b8d188fdf30ac0f58be68fdb1e145ff8b6286ff0dfc4c68d1e8fd734747e184fd1f9a3f8a156cd191dc20ab2011c02301e51036140840c8fd3) (ReplayFast.packedGroup 6 0x1a5c36242f788520d42163c2c705ed295e3cf895694a725740e441e7976e079a32ec3b71b9e1972413cf0710ea3c12412c825104e34d2528c6e90dfe1562526c64d1b6a0e4a24acdb506a1123e1b884908133123c04c8494942b2cc447e48658592063443249c383f212aa4dcd0a712a90346201840501a228524dbc337067d0e4e1fc839292f31ce43314857807a119c078424b8baa0214125478f8bd626e23bbcb3310ae1ddc3c7853489db06342764957998625ac44947eb9f5e3edc26187ea929b1b1407285068c73128c2e887e48aab330431c43ed9b9215521f3caaf0aa509fe13f83ed07cd16e63ec85b903e50a567ec8fdb053e0a521cac3951f11082e0ca820a91971a9440843f5967a212c1fa4599842a232a130c59904c1094e12982608b1b16642c6438184a6163216fc38105bd0b1e1c082c687fb25341fe4955929a4312149c29312ad02e605c8956855f3ff4157482d9f2a25523d9c82d1a511cfe29c873e8ceb1f6c33a420b84161eca482c9c31a3523f651e897891f30884482412b9a3200dc09580f89173026c47e487791f234a2422c5f511711fbe31888768ed702b43f74615813e1daa2c9c7250b250f1e17283c68bcb08242f242db8c2a0b6a2b4cb2d136d0b562b482d48f9f21143e742b9842e0ae20adc15702b50a460ab8290945f0f8c51746758d62242433a451d844214723cecd1d10b21c1448483788d471a943a6425d8f3a1f12048c0790121094612e82508c3f3c1c782861f0d45292e1fc84630cdd1f1668e87070f89291e2e88350948b278c2a948b5831a22d250fca95143d28fe67b899f17cd23be484884311dd1dbe3b788da94733f8c2644a1f952e2e6a1f3c3e70819236e19785e3143e0722151c6b111b500ee01d82a2946f2ff44a98b62946b17442d7835094670e8410149bd961a26f20bfccc30ce20cbc0bf4a3182f22e4a365c5d10d9528be47b89b5037d28b62d7857a94570f8426149b1815a26c2514c2e704420ac2513c6ab1019244631689108e37105c38d4a2191ae091a2edc9a70bb524461108910943f258c4a8855a8e3725ac38d4a1d9a3a330c38389150f3e1d920fbc1f712a9256685289588a3b1fc428e48b3922a22ca2c2c3e10b0a3e2a2b1c9a9134e1e9a16dc5630b920b6a432c2ed05790b6e23582db03d1036e0df80db10c918ee2f7863b039128665fe8b2711a516167b285851a35285e5fe88c88c3f001443a41df8c3e077c0ab8b62942b1fc41594a13974625845cd45ff8bfe1102504cd29044218b44754a05933e2782500c2f322910afe15f82bc936f21144db448d8b5e123244cd09d213e22643b749fb8186121a4fcc21105791fae3f583df1fc522ce3cc88b2925b346c01e892c8b0b0f8406285851f1127c67fd82ae88cb45445d3915285ab185423282d493df347c01e89a493db07cc2188bee93d33e4c4aa49e197d6385c5f347b382921eca1cac3951f152766851895893af00f43f046f78dee161a4eac2710bc50f9e1f3827e93a7086410d81bc93a300fc01e8526808f211c02349cf97da37a45f844a197fa2c9c2508de917d9271e4c489c6898b0f847dc444987c213120f5c1eb089124be4978276939b428c4ac90c0926b254c47948978bc62e5a3f5cfb90fd5166e2cd8d1a8fd73f0c3f58fcd12691c067fb82a287570eac68f44a1964e1c0216ac2d5112d0eae1d68d4b07550a5e25082969397021c20744ed8586085427649c9964e11c24e3cb27138e30a46f48700938f30a423849c5a2a22e9c8a949c390361e0429849b78f3a20aa3c8c1f5037e1ab40f7477592a62ff44db43f58eea1e4429a434d87ea0d32328cca70ca1270637e82ba805b00cc016451f816a0b1428f49bd95de264c574413d994a327c69a40c188ce2ff465380c10a061b8c47b813c937706fc2dfc7030b7d26e62e38580936f1e0c5b649b5928a1cf24d9c845108e06fa4d8c0a71a4a0cbc37e83c0935b0e8428d49ab955e1d124d2cd1f08ce0e924d0c95116d9023e04781c09337053429d49999a361efc5ff88608ccb349458b866489df0e8458684ee8a1f14440e486a50a1d26564b183dc931b254c21d498b996234d22efcb270bbd260e0e485e302e61102457c6970cd11f3e3e78799115d216e4b5885a8b73105c2dc44ed85da13b24c0c6b103dd25fe3d386b110c925f651d868892f70b7415e45b992922cc42dc4979929216e24bbc5c31a3925d65fe898917e525ce10c896c80132c64004491b92a2246a4b8c829106207224b7cb0d15d10f362f18b9b079a25843cb81c892db052429d495d81ce041c408464d9a520fe4326492583a207221a4c3450691170e2e18d248edf28640e445c392d6349458b84f78e0e330c25243b189ee0ec22d1cd290b8617b42c042cf8b86172469940c5924a031416744ff924a03143b7403b818a249401d43fd87fa168a1dec3fd077907b606281ec861303144928308895b031425644a1818a249425041f9818a07e21f0c92507c113d649284fe801724940058fad1f810e0627a8380876313d41d8495987fa42d24abc9251f5525564928fa8929b0ff485b494b868a1b124a0cb170d5a27f249fc32f07a510f66618b2712d62e6a1a6c43d069a0daa2bdcd290af6362c1a8493d998a129222bc44f1ac6115a49dc485019e113249cc795174a231a338c89f0ce1)) (q (ReplayFast.packedGroup 6 0x6fc4b4862b0cfa13dc6914ad9837e25a43158387063a348c27b83a108a2119c5178d1e95af12fc19b46c394221b0a56acd1f15de1f0245dc54b010e03c21a3c8bb068d2b3610e870704ed2b2e6158510890f1fc42434ac9816e1da21a1c3710685035638380d49573267450a44959a52125421a4a8f8fa61cf2308c7bf0e7913fe68d86110a510f665448cc307b234721acc6b318720d62062c4ff018a346a523ca471a512a266628d2490cf219c19983a49503346c01a80608ee302bc05688268c7b06fc355863c85270a4c7c480b904463d947b18d7f1f1506ce0ce81b28bf7347466385fa875b119c3b8437386e60eb21fbc3f71a45086e10d8d1a81830304691417f82fe349230cc09d0c31099667b826487db0fb4691479183e61e4213ec27d1a3126ee4dd8d2894f7385c5474a35946a34a2536ca891a351a3e054868e8eeb032454040d19b5a0342389cca70ee906e60dc8712884f2cac2134919986624621f4cb2b07d129a60cd8ab882f705a40bd43fb87f634a24edc9db1a3129362598a68834712ec0d1485790ae34624daca4d1a511e3e3c78d288dc31b8469149ab9356348a458ca7b1a4515de51e89b4877334a41dc857c8adf15bc68e42999a3a29b42bb420d91620a62048c20d012118e631c8d288b7f29042df44a788da129a546ca8d03ed2b1e3df8478958b00f42e94625983a1892036c03f01e1016e6148974804301b4010805a8933085c2148350867b0cf424c4ac3842a28d2207c333064a103c10a82f68837106c6914ac1842e0cf42be4a2382ae05241b4482397fe0e62219cd2913a619320c8c4a903210f861f08f8910463e2a142c0af015630ac14243538d561c9421943319a460cc41a9441b864a106a49dc631070e24ea4a5cc33129526f651d89bc8d8b288c5f540cb8d8a032c2834551964e154255fcbff17fa346c01e8d1e94af346c2ab884084fb02f43d181bc832709f468e41838306064c4ff4a2593d214640fb4855858a175410a8854912708542ea80628c5f18bc1a8473d964e295a1f8c33d0af90fa64a3873c863b030c525411f9872224a079c31f063900e668c8039023e03ca1b3cd2516120f4a141cb0906cd0a06586835484ff0a04141827f07d20fc40e040f780f603da30cc79b0c310e7e68f89531a3e2ff41cf4a239c362fa2116ca25144608b255ecd1908ea151a55cc7d714af30ac46949679f6e1eb47e986d0927b1e843cf8272925730e452b48a987422c34229446995fa11a23c8c4170f211fae69485d109460d4209ccb79228104be09781390e891dc657e84630d7d1d8e3b188fc8e3b01e438e4713915216ea303cb3f094628da2fccd231492181a236c46d1a31109e4b385f884f724ac0c68d1a82cf059c28c8d1a82e334740de842702e209ea264c7131a350c26692896b1279058616282090ee100ee15684931efe27a425583e10fd63ebc184803b02c2132255bc7af0a3d185647b8615037d2ace34a8566956320cc30f46879a4a0594343400791fe001a512c69b144a08b2552cd1f182a1f02551c07901f11c760aa871c945f0c5c517496f947625ba215c42b0849145e24185f30a2d0cf619e8d2495431cac495491792a2245a54fcd1905a6215a54dcbff164e2a6a2d3c3bd0b4d196e3bd8b2d16c505ee0bd8a6d0cb52a7605e844e95371e045d2844095331ba452d43f787ee1afa52ecb2b14b92a5e40f853084372ab410d49bb93a6291a27bc4f71a492656692832f132a07222efcca70bbd21ee68c85e50b8634721ccc5e316d2246c1cc43ad879e10841d645df982a21ea132c5390bbd093612d826504991d463a88dd10e95086e554832f0d2a086a1f6c3c3065e0fb2305c317137502360468d1e892f10542a243fb89661e3a10cc2190c15086e1fd842e8087125c0214073843601ca4b1c707065e258c6618aa6952b120c2284a8f89b210c226bc78116c205a40bd856c87ef347c7068a4901ae0fdc26b49d5973e2e844ea4a8d896a14644f44a8b92160a6a543c62b016a2a1a0d1c1a3043205bc4cd4a89815a03243c087ff16c12a1e0d382ed0f692a163178d2891173f8c1574299915a222c14c4a83967e2f9a12ecd1d19860972540c0a90f06296a4edc03d08ce03ca2f4c5e91a39275e47f85768aa32e943ba43fda14e0ff2279c4f320f1077668d85511a360b0c0ee484193ae346a3e0c8410a4d1e2e4a989da8d6f346c16987c08cd334743cf86b709e215dc09b866883bb05540ee46c78d8e1e2c1ca445788ce115a534cb3f08e1280e22e848108a51d4e2e8821506a11c4e16987528cd32e64389865b039115d635985748b0b1d6c2ac42df9de21612155c2df0555148633486a914d10f962908dfb07c926f667b872b13790e761ce88648d1f0d145014225844a1a3a53fc4290af529f668e8909108619721ebcb1707ad29ee65389aa8f1b25ac58b878c94f31acc09a49ab8dd226aa53bc43f0dda1d1235fc3830d7e0f6a370caaf0dc21d1253ac21510cb02d44324491816e1242513c90f144d29ce40e909494e3050c1cd4a038d52280a32ecd1d0f26227c32e4a6f868a1a0435486c48d3f066c2cc46198c321a7a536cdcf076d0e4e19e839294d3043c4094a658efa2d8a52fc61914be06fa530c7951125297e3588909046929764a4873c8c83347c1bd864094b7210c338888094b3) (q (ReplayFast.packedGroup 6 0x274c4dd85d109920cdc2c18d250d2205344cd8a150492200412d8d1c83f72d8c16c852303f50b66219895316c605d40af82251a4a28541978119037d08f62838d1f12a6346401f8d2913a610cc11e8337080e34940e785d3142a032c1a081bf0dc20b641a685d11336294c3d084eb05190d360ba88f285b30b6469485d1029a266c2c18a5304921e8412d87cb09e10b660ba88f2847b141c68f89531a3200fc694823913762d8c0ba822503f60d043bd8a891a4a0cbc58b8317063a199c3404225807e1a440fd421b825e0c72070ca89063901061bd8d1f12a614cc2a1853f07220e3c5ed8bc717ca2f8c3198ca70082282c108834d1a5210cc4e98d1901c234a4653895305b20b4c11e8d1b06a21e14692840716da22c43ff40e181c234a44e98433194e254c3c287ed11ea2db44dd85d1066e101c2c18d25029a14ec54488b10f421ffc1468845044a13ac14c40e19a3623140eb803f01c2329c1bd8d1f080e34944588551068903864dd8b6302ea1df41a280e11a4a2854520879081c30dec68f89ab1a4901062a18391071e18cc68c8869178e0dec5f185071a3e254c68c803f0a822bec2348ca70a66150c29f8391071e2f6c5f2863319d634a421989d301c234a44e98443017a26ec1a880410ba503863b4872901c20b64169823d0d06346c1a887851a4a0cdc2038b6d0a5a28540e78179037e086c3464729871e0e4469489d306f6141c68f89531a3200fc2a08469194e14cc2a1853f01e2022403c8243048216f4427858303ae14ec3948d250f0a0d0447a87a11556296c4228d1c8e530fe420388ba842308443948d18869b33ac66f834c93b31e7c08f45c18c5212cc2e049598c562ada27cc9d912b21fdc27c4a9388ce1242198cd2308ea0cc2488cd1900f22a7a23ccb2708f114c646f89b31a52244468e452f8a5e14c24a3c77b0f7a251c0df49d79a3a06e44eb836a8e5318c4394481986fe0e1c3c6480b8e6a1a9440c47c395261f0a27fc88d1bb2202a04fcd1b013e026c60a869109fd2c0e16c88f5056d22b624280cf07f21162282c8ad050e3472139c50504e52b162598ac4935302443c4490388ce0dc448147278faa26a43934b0183360ad257ecf770a322bda552c96713e11eb63d686d11fa2147c7e149b788da19ba1b0c4351b6e0d822bcc2e1057d15c62b885791a65089610b88431a52347411289b6901b1e84275880c912b1f4c67b886e897725ac61c8894843312ec10c48638baa2ae4691459f8ba2128c2c0459d8b3a167c3fb90948b7730e443143ef855a12aa0dcca0f141a06e41f785ba830734944af818313fa0f4c203847694df2624537494f929e2e8c552423388ae347a118c2310466075a540ccf715012bde7bf89e895e724ac6924af1949a216a55ecd1f1a3200f423a8abd005524be69183db08d222ea027c04f125d281616e82e91a65250e6918a3b07b5035604f89150e7e2c3406a456d922a1c1c2b6455d92b6250c2ae49d59866281248ecfd11fcd241e483891d1a690e8e5fe83a2907f2c24344429b922a0a6a41ecc33107912861c384a082cf20fc0b342979f5e0f7c14b46a38bc6275435148f3964e178c0e4894f11e5295651d8a551a452bae0618d1894e329c41e043a3957e15ac1d18d1e91a715ac2ab88d292db178c50f424d92da05241264a5594aa193a02fc05f1a39281e0618d1881d703ac503435f8e0e2c341af489b839219c437f889a84cb30ac1324ae382ae05242944ae19a3a242c383816495b710a452843a387460e9256cc795144d2b1669485f5077126de4db8d2889430dfc1b884a0954f1bf42f143a58ad62afc1d2441b9a4602142ea841a952330845fa88d28f872a443e14aa596d6375c5b347f58f0a1fd2362c99317fa1b12489c4151a5115a63ec8568801332f44898c2700112a5661589388997132c2688246947f30a451f492d9a3605544964a818fa630ac5f34a5395121602528ca890b01249e5218a468943128468f4575914a294a29bc90f0e5615d2084c1350e9a04240e4452f9bc214ba01acd1b1a3e00d4540802b0a6d10fe21f86ed087524965628d1a916b1acc21f456d876e2b042b64893951223aa2ecc3f90bb10c0e231830290d30844394482f8d222a923e2cb270fd915fe352881f0651145e174857f0a2d1e5e68d892704b91d3e10b82210c891cb6338832f14a207222bbcb3b0aed1b966948a89198616041108d1c850334943838cc30501135639684d50dca26a4362472d9676269c5f846e589aa0f8c46946778e0e2c34485872b0e9d059e372892502cd19863598b17122a1c1c3a541db842a076a1f2c37115290e76614841717d907a616681e886cf066443443499a4a257c252431d87ca3492177cc331119097668d87bf0e1219da114cd25065e257c51d8366829708a40a5422b9a4a1cb468c8d290c561cac18e867d06fe1e3204cc0851125024e1bd8922805f1cb4694862b116a34a4472872d1a3a3494661872b0e4a1c843e2825d0e0e34640df8ad9162e00bc6928d291a3a239466187c50f42066c25f8972805f2b6c4b480011a320b2468e8797198618ac0cd837f0b7a0e441bd822b073a347c15e82ef005e348c18b8577154e2e0c5578348805f10141158d1908c6087c03d8661005e20bc049807d01312b6e692872d1a52347439587250e42239412e8d19162e) (ReplayFast.packedGroup 6 0x1c02149c2931f75002e149800a817302e47dd43e18172002a062c0c509850f360628fb8855b0ab425a43a5855a124a0fcc1f909690e5e04e80a5014230ac0f5406980d201ac207437386e6347a060c4630181069660a81a4870315740df417f913e05fa07bc01501ed0dae31688ac86c3251c2a7435f83ea18f21a6c0a50c3106a60d48d2285bf0dc4549416f82de203214fc59f1a510a765fe83a4852b0d7c6924289994614920a5c4b1029508a6064822880b72c9c02d418b814e1a3a058c18b0161094e520888684830d84694400999d6002211bc9910aed08c64c2842682f705ec68e422f947a29720fbc1350ae907c66928aab12b60f4a0d2c7850bc6254c6538b6c831b263c52783e8821b163c086411385922c02086caa504a502d66198470805f00bc7b282230172044c2c681a5005e044c2c681f11a36066c35b82410aae00f4118818d059208bc0fb81f91de202d415e810d08ce03ea117cd1b03360b240c68f65044602e47de8409096e1eb41568ee105be12ac7bb8a0711b107c60178113070216340c68fef1a5207c44cf8cf718661f4c4f041f183e20ab40fb41f181863d9411180b91a363ef414e84b70c1a07c43d68199032a13aa0f8cf771eca0f820d2cfaf1f76259c15681f6831b18b46944113805e3d9411180b9072e0ab40fb402f805e02e41568492805f002c0c681131f5e0d341c0858d1fde0a247e1836b005e34a2089cd1d079a163426c8fbd022506367dd858f0b1a06344b34051806606941be8050831b0ab42498a8d144a2bf47b180c308ce00f41648857031a3b84156849309b207c43068d2883e33f0c7e88fe71fb21bac14f8833046e08bc30f81ed1de22194289861d0c4e0a540f8855f03c1114e0fc8492822734a4104862d055a13c2017c02f0a2a044c3e488f511de1c9439084310915044e4768a8519ee044c0fc8a8d1ec629d43318d248227030c2338ef105da1ed40d281a1066e0ce42298789022601ca28acafd055a124a017c515005e2a1c694402f9de207e401788ed0cc6349228acafd055a124a017c8f5151a3d8c3dd802f11dd10267de851485133ebc1a683811fde1f242dd84090186119c3e488f5058a34a4316860d0c2613240d283390f1201e414486228a2b3ee414e44fd8f62184a1a6c397069a0824694862d055a13c62498a8d15fa179c7b144eb86720cdc4d444d99a3a3f141ef891c87c33bc40fc8ee1151a12ac7dc83e105bd13260d08612896f34747e184fd1239110e3838cc31121102667b8aa0879b3f1468e800b07be16421cbc00b1f7a163a1b5cfbd1fa21b421a6cfc31a3a002c2c8858f09fa3ebc7dd43418a5e346a126c37d04990b663e6890f06b102c60b780b084b7298c53384d8849b118c1bb803d061908f61cb8d24845b346426e892101e9089607586f0843730e444685110391084600a800d13a61c720fdcc270459079e61c8a5e83730db468d41a9994e26320d1c33312a619020afc03f007a14a20a6cac51a51050669482150b0503de68c80bd01ed04be355890f0cb103ae07589fc82333474421890b0bdd03865648d1881b705cc0bc8440819705d435f4041871e0e442a1821100820dec68f8953070e14cc2a1853f07220e3c5ed8bc717a62f945f1863319d6337c694843313a6036c2148c9b05ee160c6928337080e28540e780e10196282c0978cdf01b6326c1c3837b1a3e33ac5f18bd3178e2f6c29f8d29071e0e444e986330852160c17b84071a4a285419b81cf01960dac50580e11512150c5f289bf14d60c7408c86f90e0a0d1468e85b1108a05b40b48a1e823306fc08c8d29108a05b43d089e30a7607bc4668ae28233347447f86ff079a05044ee811882832f1c5e98be517c607bc22288cd15c612da097c5270282347c348812f1a3105060df84091a320dac5078a0d151200fc2e9888f0f0220d429682d312e609343d08d1d10b2275a097c03f0ba504664f1854c819734940708a891a3e254c2a080cb14d606fc18e86f90e0a34742d8896d02d9038668f8a111299036e020837b1a3e254c1c385330a8614fc1c8838f17b62f1c5e98be30c6607ec1bd8d1f14220e3c1c88d2913a618cc29f843312a614cc2a18bdb178e2f4c5f28be31a4a285406d88d511c603846928a151a3e282c5088d2913a610cc4a98a8902322a2469489d3015a05d44dd8337029a14ec3d08845051a34740d188010d62111208cc345065e046468c821b124e2d8c0af81bf044a1e42070c57d0b060cdc20385d1039e05d41a2832f0d7e04bc37089bf037e07bc4ee8a4481b734941c783911a52274c66f8ceb06f6347c4a985430a7e2f6c5e3863301b605d44dd85d1066e160c0a6853b15121e844228d1d13ae06e455681e681b734941bd8d1f14220e3c1c88d2913a618cc29f843317b60d1419780e106f6347c1a28d250c660e441c7853f086634a44e98a11065e2f8c50a8cdf19d6254c2a18bdb178e2f4c5f2815701b6055c692838f072234a44e98cdf19d60e1c1bd8d1f0a8614fc5ed8bd317c62a240a088450f4205644b5853b0b7a07344a081be8283349468e81b90dfe15ba06dc57d0b060cdc20384050ba2073c29d812f0dc21afc5b587a1063a26fc0d4836b01b612dc0a089571a39036e0df85151202036a070ca370ba2249c2c1812f01c107ee2838d19007e08f40fd803f1a52))))) (q (q (q (ReplayFast.packedGroup 6 0x83e0ba8600827f0c5c1d64137877a16a206cc7070ea102be68d823117fe23d43c287c90cf621cc6928d2902d22c9c614863708f2001c06c899d11be02bc69480c3019902be6918ca7015e347410782e507ea14d429787a10dd222041908137027e1c8c58b830885cb346c3e48c2908f221cc06c858c815f329c5938d1b17fe23d43c287c90cf6200c05786e30eea14ba09fcb17027d0a26236846709e909ee3618680827f1ba437e8881027e1d42118c5e5046106a655786e9116206a452189b684c71ddc0df42319a3a210c3228d24815f02bc54c42198e562a2a06bc9611416098a065cd1f0bf2348c4a98ca715de2ff421880d70195016e670805a83bf329c48d85e30bfd064e19987c4832333dc362418f89b6131c2c14169964e122a093c7d31866278208cc2c90f7103a61bb80e88163422c53980b081d300f42b283271349039e49881de81cb3f6c2828fd8803b007400d83ea81bb029c0548898817b02bc0648898816326e42798426800f0854003405b95ea0a22003c0dd164e34640038d1f00b6119c05e8ca70d6a1a9c6e28c2901ca347469284f912d6073c425877d07ea14d42ba818f066e02c40738d2512d60c24553855081cf15f4475806b06320a740e4861d0dfa13aa072c5c3017902c6233833708e5016e02d80e901ca02c468d8d19024e016c07480e50162346c0738d25023219da093c1691a39016e06e8d25017a28ec68c81270e5633dc13d8cc305ca016a093c1691a3904664328d1881bb346c47a878517fe049a05ec0bd0d4d02c65ff80b0817b02f468d88f50f0a346c5ff8126817b34643068d250232178c68e80dd000e02f468f416995d6175a096c3f905bd02f669183f91a3211d410c80850836346405e8a9e800f001c4e340eb9a3a330c382869b0add001e003887a81bb30a421e405b9a3a210c48582950c75001e0038d191a46118c1fc805b097a12fc29f8a9c80b7348c326400799ee001c4c3863f1a361ad468c848f00b61f6406e8d2301d60fe40c886a71a4a2ff4593894f0fc60d340b4812c81d734943ec8c29164e261c1fc8b0912d608c43f1834d01d60ecc39888df039a05a448986030772199c36f82a6825b1bd40e440b191ea1f243fa40079a4a001c09680b10326347425184df12a6329c5fe85bf09f216e4425877d10562dfc5b64193825a254c65380b10fda346c0038d190c1a3472058c0071a3a17d459f8363000e34742fa8b3f1a4a02c409684df1a321834255412d800e34742fa8d23025a001c68e85f51a4602c41fc81931a32118c1f680071a3a183468c43ed9a361fb4199850a825b128c2ec40b1967e0ee2003cd2517fa346428984a30c4e329c4a9812d0c66101420388b1000e144c2518d250c4e04b46538bfd16a20fb45998b310a2618cc692862701620cdc0e5860a87db346c47a87c9085e18f2003c0070d6a02c419b848f138d001e68d88f50f921e1428a842f018614b404f87ff02f22aac0c283ed0c0a0f4c30a83a1039e146c2de80068c7b027c21886e30c0a2aac52d46338a261faa313c5130946348c09646058dc629043a24513964e1812255c953194e2ff468d88f50f9210bc53684ab065e1b8c28946059a4a18146538a370efa13e2003cbfd13120d144e78c1f185e27cc4fb83d315522ab419780e701d203943c58afb09361a6c47880068c0b26d469144f995721812247c391031d11ce2ba8a9c83f7273c0fd854085cb0b941648aeb04420af219ec4f9218105a66148b2717fa25ac05480ad02d21e0c19e861d091d0cf60b4833d08e5058e0b18a308463293c1184473815202b4321428d9a4a0aec0b6847282d325ac6148b9b02d20a32311c8e111ce2f9a30fcb27104518765448b770aba2da2093cd1b100a049a262cb3b11bd130e26284c283230e1c3148190836306c44c5455b92be156a2e7cd290b9e28b230cc21d06110f5653983d4884f41fc21346058d5a182a2f9c575067110be07480e5085d17c62628a2a8b1b2ae43054427884e163206bcca71492035c2188a6489272cb43024123921e048a247c4b3112d117e1fc845f091d0f564dc83d5092517be1ef88be844f1a5411345eb94760f0a2f3c5f10bd634ca2e0cd1b182a21843848ab3039116ee2bf89948a170214285427985d6242413c459f9a32137407c822d007e1f02204d07f08110d360df87e312d21c5a050c0a1013a17f41a642d1810e08b2052d08105a1028e05180a50e363492112c2251a4916762f585c70b81064e2148494811f3474047819283ef1acc0fb812288af0dec22b43eb87d61fe22c8c2ad15fa3d9225acf77096916364dc84930fee4242161c19b05860af22bbcd19058a2a8a156c2ad13d220b443f83ee8aeb0dc41bf878d1a4915762148434844b2c241124551951217d45cd454f8db2143a299c5ed0be60f3a297c1c90bc62682181c085060514a651588bf07d2149e1ef84d88a4b107c01287a48a472bb457443e79a4a1bf41f34515982a1aea289cd23194e152a27ac82f1a3d13c63e88a2689d7349458b84a489b33f0c22444c39a3a3f141ef8fcd111512de3b181be83f307e44f4882d10fe270a25ac4531efe20b457e8f65138512ae68d88730fda1a44218410d89ea04320f6c45303d9124e854895488e320742ce4427903a425a207c7fb0b3910263fd9096855f3f9415743e99fca) (ReplayFast.packedGroup 6 0xcb433d44d18ea634a2262c0931a3d0fd669186e9155e10ea191c5091a3d0a0e33189790d662b9414142dd8d660fd456986ae85970e1c11082c90c62030c0cd82bd05d20b741fc873b08fe090416542e59a4a16fc3dd890f0afe329c3c28631065e0c8c20386db05761bf40e48917170a0b92191cd250cde28ec4d886db03922a24191857c88fb29fc25383c288eb1eec48785ba8777243c1dd4241848234a2138c71104e10f2e043806c8633346c1648061157a1f8213acc2b19ee1cac2d683cb109a1c9c355847509a9089641b822483af2c9c68d803d0592243c61587d303ae21040ab8937063207244b8827487971cac6158cf70b5a0f2c4d384c488eb1f7c45e43cd88fa158430b83cc871b2a2414f430f84420c3a023cb2708ea1fc40238a68818b22fc1c680c5117d06063598c33122a22bc0c086710df622d42c244c79866220c6ec852080f701ec10f80ff01f5130e584897c861f0b2401e830f090d0e061c08874852b207c46542818f7e2454615879f19860d5c14082b30afe20e44d987e3052a226a1cacc05044e0e6a062c2d7072a03121cdc39b1a450cb61758b02859f0b3c37240c9998628ec48a8b0d0192153a015c32d0055032e68f899301961f5443744ab93860b5a1e0c3c11a3511ce59386ee872b1dc41ca44618dfa29c21facb1114f10fce593846087d308542c443c18d2a2a5a1cdcaef0bd50e2e48a853c85671efc61583fc844f089c68d4167842a0aca0a1cd25161a143c37e83c106aa2ad40a18abb07160e6c40a879b0e7102f63d485e30aa224f200ec5a1081e007405e816709850e6625586b885cb30ac5ff84f10bfa0e62005c29300150b5e2f885ef09b20fa2154d0ef05ea0b5c15440db81b60fca154c2e5049a0b1c118804514020aa42399140826f44bc09b83f4898b131431141f7962e07da16cc2d90c15105e16c841689772c2425d448d964e2b1a181d14106050fd6171848c867b30ac59383f481a70df406940a5814a0cf2260cca70c3d077e59381de893f13442738350891b1a6417a8302878f1acc1e3893d10250ff624f8dc30a210c0e897840b06050f765be83dc841712e410543cb921e237c2fb42b185d6243c15843b988620ee217fd15505fd0ee640083ca860716cc18140c9815603241dc43a38022005424642ffa2b60bfa0f2d15903c901168ac83a280870114021424da2c20932153c3fd054d01b60368d188703158c1c043a58e8a0e9221ec43d1a51006e316801a89571f4c44443ad875a34a2074c0e91a3d0bce13082f2844b3494584868b1a3a08940e48965136612421e5c3cb037d116e55c87a6864330cc55c897e84f333ac190404f8852160200cc279009d005e00b8018811f0dc422d808e893b1aac14d43a590ce152a075c0eb07490c8658a83208317347c0c5849c8947209414543818f9e10c41c0449b9512126a1e5c7990795126e6158668841f195410744919a3a1bfc450856e88c32e9438942cb8c5234cc20982ca848317142f68240857f281415f8d328597118416588b6891f2c9c02d44738c7244ba22fc5050da90636602818c887b18a4254857a871b1ff406240af815e34a2013c02703a9082610a89b4811f11fc228405f871a34a200dc0cf08bd006668e82e70412006400d805f1aea023a21ac6b503d50f567d783a51f6e3ddc68d8f6507de0f52217c4ff0d110f8e42d867507c50abe4458527055d0eee1dd81f6884730e438a441d8d66127c332436f97fe0dba1facbff0f7e2fba156c40b05590fb620985710a890f86240842286db1e7c61c86b3122a0db2057c62d015d0f567e18fcd1a3a22fc3638528874b0e942c8427b962e09ea003c0071a5109ce280827284b7347c602825a8607247c8b08302879b17240f443bd8f0a2ffc29743b9961a28ec4b143b197fe18421d6c6170b9610d2138c27103910e8e8b084c085033494527828086c72cc42c5434d9a3e2624364425d88ce1e2422c41038206097219dcd25155608f2193cd2514760892003c1db000d0c86486855481d707e43ac80ea860709348ac82c7098208c2154d13505510bce84585a109e6103a172c2f30b690ab63ee85b485531f748a542a7a1aa16aa128c3e10b1d002e005858e849b463426941e5a31a0792118d18d076108be04382a6835306a469141f3849a34620c8c1911a4903de2858d2281ab004c07b409b8136027406a40c583e603120a5c195029508a60558228843318dc43641fb87aa02c20f9c2ad079907b6162830283232c5c184418d98521d7a096c07300f20942057c2150fd5001e0578d290c1a001a075c1ed13d1016e61587d317dd011e19283a2800f349468e8569008e16fc20b8d1d10863494383890b0bd222744518231001216fc2b48d29045e04b407581f503e618b400380c30552016c233837108a233dc19d896e80b704b45938d1f17fa254c5f48cdf1a3e228c44e849b03f5011e68e8569015e348c02d818d13262b7429c82c91a3e011c01e80c306150636691805b06fe34a41fc874680b7348c694862d018634941188d29000e34744218707121617a407583f908c6292c454805b043104b65938bf5183a273a075c009164e30a458b89cf17f6107202dc0b71a520fe42318d1d0ad2210c5938a4b092204b467b84a11a3e18946138191031a016c3ed873303e61f8c0758aff0a45)) (q (ReplayFast.packedGroup 6 0x2b651d80c31a3e119c0008371011e0b2401e80891152001c69482210c6a329c19f8b3f09722a4403a80ad00f61a4c61585db040613545678334815b347c0e9830707560e9c199856b02e901ee51d8ca719d22b445738cdd09a606242a486a5155a09c432c4047811e00046948d25143a348c0618221149600544c986350226285a00aca4b05920ad468f830f002a011a034cd1f08ce00f41b88928800334a403483f91a46349400380010f1a26744d182d880d3030c23b878d1a49000604782c900021f5c06181671a510006694808f018600042028403042a121a000c1431a3a34a46198d2500d20534694821506a210a4061808f0592193c03d8d251a4611dc00380690dba050c68e8c330f9e254c056800114820c5c19088b90d621e4c50580c90e5a0fd409282430459000603d8001018611dc08b40ad828634740038d2312a610a404782c9018619843598b17019210fc3ad8243045901ee69480c305d60d6a034c0011a4a030c23b81431a3a34a404782c91a3e192449184e5162e1e1c15b8789039a07cc691845b011e0b2401e8467018602240038d2918661ac40c180cd0216276a000c00115be030c23b8c3313c2030c69483e9011d000669281431a3a34a46198069029a05fc00381431a3a349406184771612131c619807b00d205fc00381431a3a349414180c308ee2c242638d291866023c164821709322b044fd8787056e06640568d1d1a4a000425d89b2815b06f40568d23073626ac5778793106e1d94298821d128a272c063407b80f62a2411c40ad8186118c10f80ff01a901a60bf8007018611dc0a18d1d1a4a2c242638c3300d2330c03dcd250cba2c24248822480d3001c0618477028634746928b09098e06040478d1f007a119c0bf82831a5230cc1648217108e27ec15b819900d22cfc541885b092a12e4214807b1a4623f43d384d3015a20da034c0c3011e0b2410b82b702863474423800708ee349458484c70302347c01e846702fe0a0c69483f100d201ec69184c30f260c82034c0c3011e0b2410b82b70f0e347c01e84671612001c0a18d1d050611dc6948c33090e09743c48001021626cc07d86b113c224ac0438ad100d20d3a0c0c08f1a52030c1f4417f9a520bac061835a829b2cfc57841439a52023c061822106ce1e1c19b84770f1a3492066c18113b503264c48c33086e252a047c08f000e0acc68d408f819a001c68d87bf1a4a023c61583570192301411381431a4608dc6928cc310721c1c4d9831702fe22420a1c0c30286001c1408d248287292c69440c99a4a023c66180cd000e346c3df80c31a3e119c1b881431a4634a40a68d251a36033404781431a46001c3df8c2b019105363378451080e0e8448a84f70db220220a1c0070186050c1408d248287292c694413d865e1d74271408f9a4a023c06180cd1a5204f40a18a4b1a36301411381868287346c61587bf143104f60618d1b019a34940478c05044e04f46948a4b1a3a348c2ef82210952168c49380c31496348c2ef84a9070e230428b82211a4a050c69185df0952145c1c382211a4a030c54488930636101420183c3135a05320a1c6db074211f42288405080611ac0a141879a462c9c0d481a482871ebc08182011a6504f668d808f180a089c692813d019a0e1c68d808f180a347469482211a4a030c23183f906d60ecc22c83a1164e1e14239826715ce2b7c2308796827b348c1ca8a3b15de37244d88652811f34a40038d1b019a1efc0618d1f08ce0dc40478a4b124611446918407074204f469280c3019a34a40478a4b1a46347c0038d1d06e2248c203846708a20e841108dff07ce050a09ec6d90db611d42bf82eb06b5023e4cf8d1f019a0dc42338d1d1a52346c061813d1496248c1f2808f08a2348c203840508060e840a68d1b0f7e30ac23c414d8442349400387bf01861ebc1ba81030afe1b6c6ff83e7098212a410082ce827b34740668d291a3604f46918d251476088400380c31362050e68d87bf164e2ffc3c28ca7077a0cb42bf413d9856061c09e8adf164e0dba09ec0c31a3e119c1b88d2907f21164241847f06d608840038c2b1a4a1efc43b8785029a09045938bff06de33a467b8cdd0c8e04f4544828502860bac15b8b03059a057c17d418798561efc23c413d875a15740c9837282070b044bd40cd9a4a34a43a780071a360db468d8d29019a348c692896b000e1efc06184db06fe267c216847708a2101c1d084d909b6267c1bf80c3085a11441d08d2512d6001c6198d1b0f7e32c409e80ab05de1aa443889ff0206286c6018906827b033426d81eb133e0dfc061842d08a20e846948477080e268c0038d1b1a3a348c692832f0576087465e8cb1151225ac61987bf0d6608141f38703078e27fc22581c909121c6c41081b1030e19e43f9813d03560f6a26cc54d0d7a0cbc5558aa9155a136410d86a910e2300c48341eb89b6267c1bf80c3085a11441d08d29019a348c692896b179613644cf837f018610b42288477080a100c3d783a1080e349400382bb133a268c61983750d661c0c0f544d998660cbc55584d889b71e3469240cd9a52349406180cd0f191366354810313fd08a611480c308ce248c22884070742229a141cc3311660a0a19fc221067d135651d8ca713c2134e691832f15a20cd44a186e90ee5040e0538102865b) (q (ReplayFast.packedGroup 6 0x1ac40df822f004a083412740bb92e614ec68d8157047e2ffc03683688167073c37f8705039206fc0028981023a00fc3b440a3839e3474692879d014630ac25040a38146079a02ac62d019e1ed4176851f1a3a1664692879d07c63492029c62d019e1ed4176851f1a3a166469280f701ca0cdc0e5862d019e1ed4176851f1a3a0bac2cc8d25080a101c1fc821500a6084c2de87891a3e30cc31a86dd00aa1b3431188590861015668f8a4d1a4a348c19780ed04f5014e0598d1b0c5a033c3da833701d2347c60282ed042a18d407281cb0a3e347417585991a4a0fe46918405080e100c61984ff0a7a293419780bb0c6a14f461984ff1a3e072c69283f91a46101c35a805300aa0324073879914a210a443186e1037d02ee05d803f0a0e0d1437f831d14a210a443186e1077103de3ce83e281db349437f831d14a210a4370869c81d3119c019802d020a0382059c62d019e1ed417682150c6a0cdc07282eb1a4a0fe46918407058a02cc39b80310d6a0414619843711060cbc07482c50c96104404380f881d3276c68f40e79a3e34941978689063a0e846fd86ff0a36062a072c337039618b406787b50a3e347417585991a4a039468f899110020de428f87071a3903961bf8467005a04544cf845081ab346406180d50332065419b847681ab346410a80c30562349431a8d230b3230cc4d18989133a19941778075126e347c39088ed14ae21042b589ec81a31a9439081f50862073c5b183370ef6056401887791062039a066c61312ed032e48a879f1016214a063c0650116025469940c5835a003c009862b092d03060fc8f770a3212aa05bc2c51a361fc449640618c620e441c7854313f100de7788faf05ae22fc25680e5156100a64ed85470051009e68d82d3006e009c3b4402b9a360b4c68f803d0aae2494030802b03b102b605b846301e9026e7b280c51a35023e2e882108113348c23180f680b7247c02d407b83f61fdc4dc405b83ca1b5c02d40758d4a257432c405b85fe016a034cf631eee0fba02dc23100370b1c31b82aa800300043168d28802b030c0f640079a460cbc0e48745000a047416840019a4a28740478d290036100c20287f107f2348c6928407018e001c00a87d300020b240618221057a16fc615805b046e026c0348075066e01ec11083f91a46101419b85af029609a418d407b839e01ec56c8a2e80f7001c00a80c71a52006c1fc8d23011e030c1648d2500b6026c19782370b7e101c1e1874508da021c1e58755066e073c03d4075871230ac0e584350e6d01a669188b10ca1016e694801b002a023c1648403080a1fc40618221057a0ba408180c7000e1f4c0008d1f08ce00f41b8805b05b618242b283cf13de168c25885af099a02ec03a859a80b7001c6158d2900360fe46918d25002a1f4c5938305194e016c56c876b1292182a02dc46700020dc40618007011e0054694801b080e0fe46918403080a1fc4164851d1a4a16fc1828ca700d211441d08b27007a022406387d300b6119c00083710186001c04780151a52006c20383f91a46100c20287f1059234942df8305194e01a422883a1007a0224110855705ca0e9455781d680b702b4053857f008e075c476856b00b502b66918ca71a4a1b6c1978dff074a0f9c2b581de80eb078435a87c680d32c9c61587d31362234c13281d6808f1a94023865880071a9434286730005006e6928a1d0002030c0348d2900ea2824060801b089a12c4109859500ea28246948221011e0b2406181550259006e6948075018212a400380c30002006c6918d29002a01d450485f50442224c3e980c700d219bc2338d1f090a02b2060c4d100e9026e11b87d30b7e1a94194839701de01ee47b835e80eb000406180690cde119c68f89b70036348c00a8b27060a329c1f98bfd12a606a40608317132e083a034cd250036348c03489bd002901a60478d2901360b6c00a80010592030c0038d1f01d2119c01e83710aca11643048d2508fe120c1e88a1d0e9e28242f6807b057e066c3f8827500ea01a40a881fd03a9026e615801519ee006c69187d30002023c16480c30196225459384a1060a329c233803d05be234c0448d2513de28ec2ed872b0b7e0ccc1d281bf0e7e1dac19780ed025d006e00a87d31a5200040618a4b19ee03344378015018600046948a4b1a3a210c04782c91a3e00f400d89db0616349433b809b0ae629f41c040cd9a5200540618001149633dc3e9886f1856005406180011a52292c67b84630fa6023c1648d1f007a0dc439d8b2711a60ea44f783d1076a0c9416580bf067a0c340ca8318818f243c00ac015143a3492023c76113b500560478d29002a349402380010592030c003822114520d9c08986350f0e0adc068864711d60bac54485f504d6031c10f85ce818f01ec056c23718562c9c50b83f314320a141bf89970352113451981c880f70b6c68f8467007a0dc42998608802b005450e8d24802b011c6538d251a52000404782c9018608845148367022618d43c382b701a20bac03d80c31a52088431a808f0226000452580151326285a03dc07b12a62ff4063866f142e0fcc43c89970efa0c5c060407b8186001c69482210c6a329c000808f0592347c233803d06e217cc4548089147602b461585db0e7a2c9c4698bf5152a0e9403d832f0d26080a063cbfd0e79) (ReplayFast.packedGroup 6 0xf8c69240538b32076c1ad8c2b00a618b4000821505d630ac06786350ba2001c41d846705be111c02a833105d6023c0398d1b1a4a044429e889312d60c9c272405580aa033c10a862d0c6a119c003844717ce0cc42e8862f15be12bc47580b71512028a02ac0d31469014e68f8989077e346c38e8199146900be2e8862d042a20ec68e86350a1a221405788eb11ce126a00ec5d1000e0854316851f012200bc00385d1003a10f2017cd1f005e001c2e8843c805f20ec4c48c2b146a0efc38c401d800e18b4233809102c2174410a80cf1076111c005ca8101a628d2003c00b1a3e100c20280070f5e1fc468d8989033a3014464400b8806101400387af0f62002c01084670fe2346c0ce83f91a46101c067862d1856349410a83b108a20e8400e888519860e643f3401d867a2ffc692896b18562cfc10a8d1d02c20b9c46e88e711da2b2c446832f0aa60a3410e849304e60e7412980bc801700047d78403080a001c3d88f7705261fc47b182231a36146457b8967033a1ebc69283f91a4613ec86690bb0c5a002c8a08c2b00a643bc481908b00aa174449589c91a3a3f1483c83df0cda00bc034888b003a112447d8137147201ea02acd250c5a1b9402989030806101400387b108ce1fc468d819d019e0154692896b07f2348c20383a10622129435e874304350156228837f0f19014e2018405000e1ebc3f88d1b0761002e0058403080a001c3d787f10762346a005c05308ce00042018405000e1ec43f88d1b033a1ebc69283f91a46101c10a82c5019e30cc00581d300c602cc43184ff065e015403683b90e0a330c18e40558806101400387f11a361ebc5ff819d0c5a033c1ad805506fe2322005c403080a001c3d7862d0fe2346c0ce80cf019203140298403080a001c3d887af0c5a1fc40ce90cd1a4a0fe42338d1b1a460b140678ab900da0ee4481908b21de00047d78f7705263d8c1118d1b0a322bdc4b3800b1a4613ec85d8d1d1f8a005c1ef866d07d601a4445844905e6119451c85a701621a6415481e321a6273437389c720f103261ad805506fe2ffc464405588ce033c316805480db30cc4d1806d11da2782036c9a30d6201b40f740c580a6100c20280070f621ebc3168c3308ce1fc468d819d1a4a0fe469182c5019e2c9c062848b158e237447388ed11a20dfc4468253133207240028229002e1062062c403080a001c3d7862d1866119c3f88d1b019e0d6c563837f00ab015422840b39a3a17d40b540538806101400387f11a361ebc029837f18661232029c4670806101400387b10fe2346c0ce87af07f2101c10a80cf0c5a014c1ad80b3074203142cb823b019230cc6928d23121214f427f867f065e0aea064c171062a007c08080e0818b100c20280070f621ebc31680cf042a1fc468d846700a60d6c0598c33074206741fc8d23080e1f942c08d1d1512242429e842e816706742288cf713a9014e0038403080a1fc468d819d0f5e1ec41fc8407042a033c31682eb05ce347402a808708ce014c5ff40a39a4a30cc29e84ff107d01562018405000e1ec43f88d1b05ce3474175819d1a4a0fe46918407074230cc29e84ff19861a22029cd251a461144619853d09fe003c2618adb0669003e5688acf17d5001e0298405001e015425c80b312e6346c31680cf0f6a0bb42cc80070fa6028c28f8d1d05d634941fc8d23080e30cc114853d09fe072419786ff19860c72059c00708ce1014029800f00aa12e431680cf0f6a0bc410a80c50f4218b406787b505da166400387d308ce028c17580b31a4a0e842288b08816702cc14540c59a36249401e82d50abe1e3c09080e081671014029800f00aa12e431680cf0f6a166400387d308ce028c0e7851f1a3a0bc41708d2507f2348c2038215103e206c19783d3186608a4344896502de1c2452886b113ea27ac3c785cd037e200437b80b30e660f842b884210189001e68f8bfd058a0fe4691805300aa101400784b91a3e254c31680cf0f6a0bb40518c330192147c68e82eb0b323494203821501ca11a428d8afb15f20e8408580f5000e10a411f88d70a762abc55687a10c6a09e42518a6e800f0fe4691805300aa101400784b91a3e254c07284690c5a033c3da80a30a36042c070803f080e147c68e83a1114e0bac2cc821514a2001c0ab814914460d0468d82b9028e1c22003c2150c5a1014029800f00aa12e41fc8d231a3e254c06787b518661664203853b0fa605140e782ed0a3e0bac6928d23058a05bc35886a71572001a072c62d019e1ed4176805300aa028c61980c91a3e147c68e82eb0b3208544c487d30caa15041c28405001e12e42cc83f91a46101c072853d01ce2b6c35f40e59a4a346c4b981490f4205bc1a5828b13c62774414893e8193347c051862d019e1ed4176851f1a3a0bac1fc8d23080e085424286351866146c07e8d25141627944ef89e707a62abc22240a380a618b406787b505da147c05185988177348c68f8953001e12e410a8145039e1ed4176851f05d63494162809f1572001e68e8d25037e200438286cf000d027e10a86b102de25cc29d8d1b02ae183c467809e800f348c692832f0e0a0c74528842907b61b8400340b3800208540a281cf0f6a0bb428f8d1d05d6349416281270c6a30cc4418ab911ce23b446886cd065e02cc18e8a5101761e8402b816f0532)))) (q (q (ReplayFast.packedGroup 6 0x7dc3a489511746035c509821d0aa21f0c68f839300e61ecc30d8033125d01462cc869f06b606743d78d1b06b201e43868073122e08740e4874b0e92154c3ad831701be0a2407a4041800e346401d86b30072007410a862d0cc624ac47284b30b321a7c0d681af033a346c19b870f07e20cbc17b8707162e030c2618349012607243268d1f0dda254c21d84690a86113a01dcd190bca170c68e40399a3200e42f28d1d034e076c05580a9058a030c003862d1a4a1a9c58b80d910ea0d1c0668d228073346410a80c30c5a18d400e80390afe346a01cc6a5003a0ca468c80010d3e066c0208faf000e3bc422980b91dc202a4055882701d6259c12886d31eee12b42f882af04c21a9406e801d103e03bc418810f020e3d9452b81dd0e9a00ec68f9077225e08ac39584710812348c85d90ef1372349486682a709f6036417186991a3a3f1417a8297014a434c0f182ad00a6015402080070d4a346434f81070c5a014400e874d0e56349406c8d1d103e08ac69181a3033608542c9883114ae347c0ee82c5018612cc01c8bfd0b62264406889b680ab2ff42834053a282102c02d40519a321a7c0cd8041000e1a9400e82150c5a014440f8831020e1cd452b81231a3e164c08d836480a3007435040419a4a2c5a01ccd1f0d4a00745fe865712a62f5434b881101de14aa017c72f0d0a233c2b3401d9a32030c3168014802f17cc68f401585d6243c1ad400b850e117c68e40079a320004162800700720054005801703b613b467b802e8017001c316800b06fe2624119400b9a4a18b40678007002a002c00e8215008218b406782ed0f6a06842768d1b0016001c162834d124613943c4807900e6040426e40418c6a19ac61986970082278201ccd230112175423180850132107c03b811d068d00be0b48d1a803b0b7c4db8656802f18b400a8007019e002c00b82df08ee085431a89d518661aa4692804114b1005e68f89890e81002e00b87950015005e00a80cf042a18b431a80171312285a005c62d019e005410a8635000e11dc61989e10082007401c8e17102a0144214802f1a3e119c0678015001618b400380391c2e05cc0bc8b65066615d414e40519a4a24e424a404185d623741ad403988ee085431a88c8805f005406782150c5a18d44c48a16803b076c27688d11331005e00a80cf042a18b431a80071a3e30cc23b8017124613941bb801d0f1211e44648d1b0fe2052408c401d819e001c233807302020d7200bc015019e08543168635000e11dc61989e11a4a0b1467b876d1a3a330c2614015802a014400580171a3e254c020802f182a001c10a80cf0c5a014c227847b070a1a54348801d1c02261402a842905ee125425e8af30072347202ac0551a49007600b8d1f005e002c60a805112a618b406780070082014c227847b070a1a44692808d003a10a443c865b0f0204fa02ac953182a21e432d8781037e0c5c37088da80a70054028800b002e347c4a9802f15de261c046801d0852347c60a88790cb61e041fb401d950e00bc00e8007042a033c31684951092203c25e8a89187200e468e8885046a27744ec401580a2010400b8d1f005e3054067862d0cfa00544c38ad480a3001c00082c51a4602242ea8463010a026420f8077023a02b2020c02f000e18b406780171a3e0dfc60a82c500820144104807900e6348c2cf80ff00c101466928a87005e007431680cf000e0e3c01c8d1d110a14f41c8837f002e347c60a82150b7a105442781cf086610a4691895300a218b410a80070722033c1c787af00822a1c017801d00723474442853d0f662a2420a84331a460dfc00b8d1f12a60c8c69285990b7a073c2538689062e30cc04f40518d7e13d418b4041800e0e3c01c8d1d15e500e60488958805f346c3f78d1d005e24ac692402f8c5a08540678d1b05860bc40cd8579000e12cc0178a030b3a104c02885710a8a34941c7839106fe001c68d802f0c5a033c50184b3042a0b0c17882eb033615e400b8d1f150e0b141a8857d07f608242e685e70826348c0d1863517fa2ae4619804112ea2ccc01c847b13a2174c10381bd05462042028c62d0b9a11ac0f44039800e00bc49d80171a3e18b410a819b019e12cc16186350412348c0208c3312ea2ccc1bf86dd0d3e115408880730b7a02ec04f8316805f12cc3168215019e005c68f8007058a00bc21c8d2514aa0d4410484291a4616dc57783cb073d00be3168215000e033c16182f1033615e401c845d005d00e63168215019e0b0c178819b0af2001c22c8481005f12cc1a883fb0b9a0fb200bc007042a033c316846706f61164017837b019e001c316846708b2115c5438215058a007400b862d042a349400380cf150e2bcc25983f108ae295444287bf0412028c69140179a3a058404888f912b212f420d8051002e02cc0798039038101466928a55074225ac1a8857d15120c2408f86bd06220874384821b10a2230c11d83130acd00be68d82c3007a042c070401d8fae1eec2cc400b800e002c31682150952291a005c01d1a3a00042e88007042a033c316883b00a617443168215000e20ec68e80cf001617443168215000e20ec067802f09da0bb468d87b5033a0632005cd1f08ce111c00580070c5a033c19885d1042a20ec02882ed0f6a067451f84e511d628d41d0861900e5002e00581cd015e) (ReplayFast.packedGroup 6 0xb147d7801b038e146400c82d7006e12b43368f051f8a3f0c12c826f04da093c11c807301c6008422740199a32000431680c306b60bac0038215002e008c7f781db0c6a001485d8ee10016347c83b90ef1de2007400d8d25225e3ebc22980b9096a259c4f8810d081e13ec86685a705c6109c34c82f50606125421480270afa2a2419f8bfd12a6347438384d70056265c00c80d4803744bc7d78ef108a602e425a896713e204342078d2509f643342d382e3004a109c00d869908520bd424a8302803744bc7788453017212d44b389f1021a103c69284fb219a169c17184270d320bd4181801b164e285c11b893506fe265c5be813909de080c55384a4804b3ddc7b289c3096a3ebc1ea83df0135006e48f82ad049a006c11889c5008900760058d1f1a3600948978005217641dc7f78d1900023ebc0038ef108a602e40ed84b512ce27c47b180c1084e43bc0118953002e2ff4086840f01860854316863506b60bac69290cd09f6169c34c82e305ea0c0c24a8429004e15f419f8a891a3a1c1c26b802b1a4a1c1c68d8d1f12a62ff4061837f1322113c277846d094a00b45208e0b003a10ea016c383101100ae31a88c8804f347c59f80b4804b346400081db0c5a030c1ad8215000e127c47580af0ece022c04a825700ca0be417e82a50bf5002e00b8d190186000410a862d0c6a0d6c2cc82c508ce002c2ba8459089e025c016885713b60b54012802b00ce01f4013824906a2071403589ef18562862016cd191a3618b406184670aea113c00b83b0804f01fc01e85c7047e34cc2af81d5004e07fc04181c1063e0eba015cd190c5a030c233844f002e0ec2005cd1908ce005c06182150c5a18d42cc800b06fe0ddc0128c3308f2346a005cd1908ce005c061862d089e002c1d88d1a804b00f42ee87f08017346431680c306b6119c22c844f002e085431a8599058a215c01e85dd0fe2276c16a823b00fa0d44407806b018e30ac50c86c0800b3464000862d01860d6c0ed8599002e0854162800707f2175442a84630496021404c805900ca0d1c07880250092007c0e181c1036600140dd81b7036a04cc021824502ba0cac0ad842508560204037813107461d8413e800b00e6095415040239a32000410a82c50186348c1fc85d508c6021404c8089083e012c03b80250381005e68c8001042a0b1406180171a460fe42ea84630496021404c834701120134292401d94f6096c1e28b628033196c18b401780723464316803b0d66005c00c8403080e101469287af162e166400e8d190032100c20287af0b32001c6928b17080e005c01c82150c5a017c14f8d1d15121a2433188e515c1007661c83d912d61b6c0b187e88033005c25482150c5a291a00bcd25002e006431680071a32085400e80390076008c01586b3005a030c020402d8b32067461984368057001c58b86b30072007468c8001042a0b14061862d065e00ac10e86fd00e607240028951006200e401586fd03920cbc68c862d1476024c016403182da186c28188d7004a03d4206824b159a093c1ed805700ba16f40e0844f02522b4c3a6402d81ae347a015c039065e001c58b86b3003a3464061862d005628ec0498d1f103206444a983d701ae21f430d89b7087e0722015c0070d662c5c00e874b00720cbc68c862d02da186c11e81c910ea1bb41a3874505ba1312011cb170d663474383892b09660fc40b2846f0692072200cc017000e2c5c01d86b30072007468c8215058a030c31683f90806101c20287af0b32006402884070072008c54485f50cca30e44b58a608047001c68c80c3058a085401c803b002e101420187af003200ac2038b1700761acc00e8d190002085416280c30c5a00144a888a706762aac10e816d004600b401280f1081a09dc12787a100ae0cdc6198031037100ae2cc840707f20074316802b0c5a3464061840508061ebc10a82c5007200ec00b80190b32101c619802d065e18d4452402b8056030c020832e8057013c01540519a3a1c1c33188a70d0e23a4528842900a20cbc281802a80a334743c983b702ee205a015cb170d66030c02081c903a229dc1f3870b026a1bb437e8d1f005625942ac88cf11d22ffc0fa88750ef6057c3b44041986618d4452402d8a0610a40a0402391ae10a42c04019880a101c58b8b3f096612fc56b85a50b7a191461c896b12720f9c19781c90f52154c06b80050f42347c5668467005a00cc011840c802f001c58b803b0d66007468c8215058a030c0208d1d002e0fe42018407080a1ebc2cc88e111ca19643a4821d0e06014459f8ad70b4a072c61c8359077612dc00c80051a3e103423380330c410146003803b0d66007458b8d19000216644728749043a04d432c88e11a3a00e410a82c50186014c19781c902da00144a8814108520f6c28188d7045a0094094840d038209dc02e824e802f18b40288ac1002e2384472803b00723464003862d18720eec4528aab0cca035c52a84c4802f18b40288ac1162e00ec3598039003a346406185990d3e06b40d7819d1a3625ac25286fd1872107421188db0a1e2954505801680a730cc4524051808234740038b1700761acc01c801d1a32000410a82c5018618b459f84b3097a30e44b58939065e014401c8b3f007612cc61c8939065e25ac0038b170d66007468c8215058a030c31688e111ca)) (q (ReplayFast.packedGroup 6 0x30ac68f8467058a030c008837d002613f403f850f1a3602dc05f81990d6a00d4194856b0e6a260a00dcc2b058a2a3c24785f311da1324397850f065e346c1058a9480270b1406187a2801f003468c80191a3e18b400380c31a4a2c5c10a8635002a008c002803f157e00f4482800f1a4a346400c8d1f007a346c0198017157e030c10a862d0c6a1c0c59383b10be6073c1ce400f86a6007c15d8aab0049003631680071a32030c00c8d1f000a0034009840500e615d419c821d0a6d000631680071a32030c69280191a3e2c5c10a8635000a008c162870706a6000421485d1001e00740e68079080a01cc00d825f1a361dfc5ff83630771007631680071a32030c01182150c6a006468f80010ba200146928b170e0e0d4c162801f1a4a1c1c6158cc3003a032c3908859045e2a6c42b8d1a801f346400085d10baa10a400280070c5a030c69280191a3e2c5c3838353002e085431a801500460084692870706a6073400d8d1b001e28f41dc4021803e008200dc0c31221003e68d8d250e0e0d4c21883b9003625240f887bd004a0f4c2a5817d001e23b449940259a362abc1978709005d0086692879d0039007e69280231a3218b42038a3b062e248c0e7878880372ffc3c08b6906c620040bd4001800a001c3168d190186349458b8023042a18d400d8495080e349400e80010f390076692870706a630ac66180cb06aa098a00dcd2512550006383800114821c8442c822f100e0a1c22140198036006468d801717fa008c6928005000e26f468c80c3000208543168635002a0b1450b848f18562c9c1eb88e711da292c322860d00ea007454a879500be036a00ec99706fe3494197801d08d226bc42f89c111b50076197895307b6104421480870d96091c0ab80208037008c4a9801717fa34940028007137a346406182150c5a18d400a84071482382c50b848f001230ac59383d706fe23dc66f88e711da292c4db84ef01421e6c00d88c716aa1a8c1e4843a803734643168023042a34945208017018618d400e862d000e34640618001042a008c0028d25080e02bc00d8495085228f452080191a36254c5fe8635058a02740e58997025e0d7c32f803f003e2cfc25c8175126a24442ee857710ea11b40cb401f813a055c2038495085226d47058a411a36137c68e849d094e10ec043813b049e04ac147820d0de615b418087930521007621880b48037101c24a84291482254c5fe8b630c0e10c426f86ab1a3a0a6c58b40198046346406182150c5a18d469280050032239c476801d00360c5c3bd80a08037006c002801911a2346406182150c5a18d400a801f014e02ac2bf860d0b81007e00f8b271a4a30ac49c8d190186000410a862d0c6a001400c88ed003a239c0118953058a0cbc01285d1004e055c5ae8a20804f02845178703045e161c26586e51329009601081570ef628bc381822f0b0e091c214861e80432c9c5fe8267014207242f08a2e803f346400d8017018608543168635003e16c459f80b4803f007c0108d190c5a006c002801900be08544da8007018618d4476801d0046349400a86b312a62ff43a48a770e0610c41b08175146e07243bd81850c29008600d8005003223b44688bfd1a32030c10a862d0c6a001c00a8d2500460b1405480a701561a9434a85c102121834023850717a20a5200fcd25162d00764cb87568037001400c88e70c8a349200cc0170679003e397819f07920722005cd2515522c1415d4005800a42ec7f78d1900023ebc0038ef108a602e40ed84b512ce27c4086801701860854316863506b60bac011800b0806101c2028d25219a121c27d8d1b1ec60304238801900361e042bf832f001e1e04692832f080e18d44a987810d421acc58b80b5169a2d2453b80210e11003e83c8427107a1994435801d18662ffc48c800f169a2d3c4a1401da1de04da00dc0052176002c0118fef1a3200047d780071de2076c201862d042a030c20284870032007400b835b0036007a010c3450ab5007e1758635080e346c233801f1a4a13ec7d790cd08a602e425a896713e2043468d8f63018211c483c842717fe04dc39e90ee803b18b40038d190186005c011800103b60d6c17582150c6a002c2038403080a121c68d80191f5e3fbc002801b08ce349458b801c8037346c5ff90bb219a349427d8ef108a602e425a896713e204347b180c108e2101c31a8d1f20ee0f04213801b076243bc09b401b97fe34948a0801b164e30ac1fe8441065e0f7200ecbff1a4a30ac593801d04ce143c6ff83e6803f2ffc00d801d97fe30ac1fe857f11920ec436d837f10b9006e09c8b27088100660058d25080a34640618001042a166416285d10032119c3db801f1a32030c10a800b080618b420284871a36101c0ed863506b60bac011801d1a3200641e684670ba2002c202862d01860d6c2cc821505d2095c13f801a803b347400e401f8ece054c02c84e909c20cdc3c4801f134a0ebc18383d6803b3494177892b07160e34332401b8b02063c26780210b5e007c1d740199a32005c06182150c5a18d468f8c2b1391002e0058d1f002e346406182150c5a18d45fe873d1a3200042cc82150c5a00740cc80190ba21c7456140199a3200042cc801d21de002c83b8d1f1dc2001485d80170186085431681db0c6a0d6c17580071de212d47bb8fef0046) (q (ReplayFast.packedGroup 3 0x1c0c37e800f000234743168d190186006468f8b1708ce085431a8015000a008c162856b17fe346c30680070ad630ac68f86a5126e0d0c19483ff074e01c40a78028800f001c0008d1d1a322ffc68d860d1856030c10a862d0c6a001445240078ede001c1d34009891e232410c840309fa105a003c37f06e21c7a001c00d0002347431680071a32030c69280191a3e2c5c10a8635002a00140118353003e002461582bb00162abc5568aab00222ffc5fa8bfb0f56346c30688ab039204f42008002802318b40038d19002e008c00280c3002a085431a80191a4a347c58b80011a3a00345938353003e0aec5578aab0036) (ReplayFast.packedGroup 1 0x1a5234940018703001a34640008d1d0c5a030c00c8d1f08ce005c10a8635000a0b140048d250006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a000008000000080009000000000000000084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a000008000000080009000000000000000084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a000008000000080009000000000000000084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 156, 159, 175, 207, 229, 231, 235, 242] 0x408a000008000000080009000000000000000084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j9.mp hpred)
