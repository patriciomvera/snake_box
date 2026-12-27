import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239464869)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x123816)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x106605262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xeb5cf252)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x11a804)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x11e635270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe05b924c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x12de54278)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12589a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x10ce12266)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2844f897) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12c828)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbcd722e2)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x125e44274)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1288a0)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x116e2626c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xba1540e815)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x130830)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x124818)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x109e0c264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xeedd63aa)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x2022043f861) (leaf 0x12263d272)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe37a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfe5f525e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc7d8830e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x13e84c)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x134838)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x4f01e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf75e725a)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x15226444809) (leaf 0x129e4c276)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc8250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff3fc)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x16224446889) (leaf 0x137e6827e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd55a3246)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xee19c2b847)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1328b4)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xed5d3254)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb5d64234)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x139842)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x1358ba)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc658523e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13b8c6)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x11862926c)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd3f8)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a815) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xd8daa248)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf0dda256)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb9d6c236)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x13a8c4)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d88b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11562326a)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xff5f73ec)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x133e6027c)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x110619430)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x6a054)) (.fork (leaf 0x14227c4e891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x13623445883) (leaf 0x12be50278)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe95cb252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x11c63126e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1318b2)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x140850)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc53827) (leaf 0x152874))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x107607262)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12a8a4)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb4d62234)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11f637270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe0dba24c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc5382f) (leaf 0x63e))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x111e1c436)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f891) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfbdf025c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10d613266)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x126e46274)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c678cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11762744c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x101dfc260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x13f84e)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b23542c855)) (.fork (leaf 0x1722c454889) (leaf 0x154878))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12b8a6)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x12363f272)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf37c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba354668c5)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0x120810)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f63d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12681c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10fe18268)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf85e925a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13c848)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2844e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x129822)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x103e003fe)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xd0d9a244)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16228448889) (leaf 0x13866927e)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xd5da4346)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10960b264)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2744681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee5d5254)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x12163b272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe25bd24e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1622bc568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x113e2026a)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x12620c09803)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf5de4258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbfd782ee)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x15224444809) (leaf 0x128e4a276)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe75c7250)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xced96242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x13766727e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133836)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf1ddc256)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x20220438861) (leaf 0x125643274)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c1380)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c678c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13683c)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xda1341680d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xffdf83ee)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13466127c)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1722644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x73066)) (.fork (leaf 0x1c22844f89d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc357f2fc)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12ce52278)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xea5cd252)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1388c0)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x105e04262)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd259d338)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x139e6c280)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123896)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x106e06262)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1422744a81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a824)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb4561234)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x11ee36270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe05b9370)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c268)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xc4d82302)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10a16d) (leaf 0x10ce12422)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023fc78881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c8a8)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x126645274)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe5dc4250)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c668cb)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11762726c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1308b0)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x121812)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x124898)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x109e0c416)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b826)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb8569236)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x122e3e272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe35bf24e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x114621440)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x12222408809)) (.fork (leaf 0x14227448821) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfedf625e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc8589310)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x132e5e27c)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdd5b3364)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1348b8)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf7de825a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc157b2f4)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x12a64d276)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc838e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d452825) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e00260)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x137e684ce)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x108e0a264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xeddd4254)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb6565234)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12789e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11361f26a)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xc6d8623e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdc5b1360)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b45582d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10de14426)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf55e3258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbf57723a)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x128649276)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc638a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xce595242)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x16224447889) (leaf 0x136e664ca)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd95ab248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c440871)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf15db256)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xba56d236)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x124e42274)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe45c124e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x115623444)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1662ac51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xffdf825e)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xca58d240)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x133e604be)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622bc5588f) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x72064)) (.fork (leaf 0x1822844f89d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x15623445883) (leaf 0x12c651278)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744d88d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x138840)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x105603262)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xbe15c27847)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x132834)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xecdd2254)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb5563234)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11fe38270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe0dba372)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13583a)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf03de)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x11f88e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdbdb035e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10d613424)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf45e1258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11d80a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13b846)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5388)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x117e2826c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x13666527e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd85a9248)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf05d9256)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb956b236)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x2022043e861) (leaf 0x13a844)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe3dc024e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394668c5)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x114e22442)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x120890)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x13365f4bc)) (leaf 0x1d239c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5d03a)) (.fork (leaf 0x14227c4e899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e88c)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13c8c8)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1298a2)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb155b2b4)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x11be3026e)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x131832)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1386694d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd65a5348)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee5d53a8)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x121e3c272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe2dbe24e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc758730c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10e615428)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc05792f0)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12964b276)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c738c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1378be)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff260)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14224446889) (leaf 0x1376674cc)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12581a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10c611266)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf25dd256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbc5712e0)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x125643484)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x128820)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c6b8c7)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1368bc)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1005f93f0)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xcb58f240)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x1346614c0)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 33 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdfdb836e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622bc5582f) (leaf 0x2bb))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11161b268)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeadce252)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x11de34270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x105e04406)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x13a66d280)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a6e74d8a9e9df33a6c54e4ef79d362a6a77ace9b15313bce74d8a969d3f3a7c5404ef19d3e29fa777ce9f14f93bb674f8a7a9dd73a7c53c4ee99d6a29c2773ce9d14353b9674e8a189dc73a7450b4ee19d3a285276fcea913f13a8e75189e89dbb3a8c4f34ea59d4a276a74ccea513b13abe4e58eaf1d3226f276dceaf13713b6645481d29daf1d8c4b287669dab219c20b85a89da722c40448ed1857a0362767c6fb0f1a1d82766c563125a1582765c469112e17ca764c2411cd53b1e26284c711913b1645d86450fe61f22761c6450fe619ea760ce75081e1bc42014ebf81ba22c275ecba70cca2ea275dcb891cf22e2a75cc5c70b92172c2e68e710dba1b844644d67916203646b380de9d6f39d4377870711723a56039806e9d1f27c44f98e91883222d274fca751cee29da74dca930a0a2a5274bca8311f22a12749caa11cfe2a8a750c45d016622da759ca6114be23d451a4ead9492030c5254eb59d6a296c5248a4b1d4e3ad47558e9d14b63ab45058a1b145a3ad474e8ea914b63ab452e8a41148628d45148a191d662822753ca1f11e62882756ca4b149228044738a029d6b3ad47568e9d143a3aac5078ea713fe3a8c4f78ea11d263a5c74d8e9f1d223a3c6a18d4112fd3a3e747898c9d233a444cd4e9f9d3e269274dce9b13653a5e74b89c29d273a4c4e94ea19d422782756ce9d1d563aa47518ea5146228cc50f8a211436282c5068a01140627ec4f489db1d5a3a6474a89bb137a26dc4d58deb13513ab64e589c5138e03247564eb59d3a3aac7548a45148e28d47588a2d14362834759c9f913e2238c4f94eb1946a287c4778a209d5f3abc4d38e7313513abe74a89aa9d5b128c4584e9d942239f45094eab9d523a9c4fe4ea99d523aac74e8e991d2a27344e789c7137626f44db89ab1bd226a2755cea513b93aa675189ea9d4f3a9c7528ea113bd3a9e75189ec9d4b275473d89d69d47278c73a89e49d433a4c74e89d09d273a5c74989c09d2f3a6c74b89b09d373a7c74d89a29d3f3a7c7508d411a7e25f2750ce8f13153a7e74889989d3b3a4c74c89be9d273a5c74989ae9d2f3a6c74b89a09d373a6c74e8d3f1a7a25ea74ece8f13113a6e74889969d333a4c74a89ac9d273a5c749899e9d2f3a5c74c8d3d1a7625e274cce8f130d3a5e74889949d2b3a4c4ce8e951d2e34e469b89749d2f3a3c4c14e959d222642749ce931d2a34ec69c89769d2b3a3c4c24e9393263a46456898e9d1f22a44c04e8d801224840054e8b8012247c0054e89801224740054e878012246c0054e858012245c0054e83801224140054e81800a23640034e7f800a235c0034e7d800a23540034e7b800a234c0034e79800223440014e778002233c0014e75800223340014e738002232c0014e71915e22ac4624e6f915a22a44614e6d915622bc4604e6b915222b445f4e698016229c0044e67801622940044e658016228c0044e63801622840044e61913a002a72fc89900153976445800a9cb722240054e59905e002a72bc82d00153956415800a9ca720a40054e518f42002a727c79f001539363ce800a9c9719e40034e498cee001a723c675000d391633980069c8719c40034e418cde001a71fc66d000d38f633580069c7719a40034e398cce001a71bc633001538d628c80069c67145c0034e318a2a001a717c513000d38b628880069c57143c0034e298a1a001a713c50b000d389628480069c47141c0034e2189b6000a70fc4d90005387622280069c37110c0034e198882001a70bc43f000d385621e80069c2710ec0034e118872001a707c437000d383621a80069c1710cc0034e098802000a703c3ff000538161fe80029c070fe40034e0187ee001a6ffc3f5000d37f61f980069bf70fc40034df987de001a6fbc3ed000d37d61f580069be70fa40034df187ce001a6f7c3bd000537b61dd80029bd70ee40014de9876e000a6f3c007076a00126f2c007076600126f1c007076200126f0c007075e00126efc007075a00126eec007075600126edc003075200026ecc003074e00026ebc003074a00026eac003074600026e9c003074200026e8c003073e00026e7c009073a002a6e6c0090736002a6e5c0090732002a6e4c009072e002a6e3c009072a002a6e2c0090726002a6e1c0090722002a6e0c009071e002a6dfc009071a002a6dec389001136ee1c180089b730d1c0044db7868a00226dac2c5001136ce0f480049b63079c0024daf83ca00126d6c1e3000936ae0f080049b53072c0004da7839200026d2c1c70001368e0e280009b43070c0004d9f837e00226cec1bd0011366e0dd80089b3304940024d97824600126cac1210009364e08f80049b2304740024d8f823600126c6c1190009362e08b80049b1304040004d8781fe00026c2c0fd0001360e07d80009b0302440024d7f811e00126bec08d000935ee03680009af301ac0004d7780d200026bac067000135ce03280009ae3018c0004d6f80be00126b6c05d000935ae02d80049ad301640024d6780ae00126b2c0550009358e01480009ac3009c0004d5f804a00026aec0230001356e0028021000d3566002801f000d355e002801d000d3556002801b000d354e0028019000d354600080170005353e00080150005353600080130005352e000801100053526000800f0005351e000800d0005) (ReplayFast.packedGroup 6 0x3894822ce031ce1410e45d87c912b21f2a820c8b11c22386c255503fa072174c7bd503d8e1e22e281dc59d116938962ac8e250ab940e62ea85d91e4540de31384fd0ab13b2611e8ec89b5709846d58266a06b0774173503391660c7409a4e2b9c4638ac2ad503190de22d2817c8b1095a3834816c4b91ce140ae04f80a31cd540a616b82d51cd5409e18c831b118d409636d86e51ce1408e45c86490ee61bbc431901ea04322e438a89590e2d383645884ad1c1a12a280fc711117140763e288baa037133c26888c8a0331fd43f887ef0fe639c426484cb1191405e66187f71989405639b873b1ce1404e3b4893f0ed5404618a890d061d403e45b81ad0311403617888fb05d5402e3c4879111913c46788830ea013135426b88c89e9f1c147a74fed8d0639b27b2c7030d061d8a7b9c4550e0a1d8a7aecf231ce218e43564fe18a0622f26b5c8bd065e0c4a7e4c7951f9135765738afc9abf00b40198d5f1aba35ac7f08f5d200600c43bc802f11663dcc7b28f6d1fda13b445d50078f261db2802c4230b7d400e07088b0a0030b247ffc32f06193ff638c88b89ff7198c4108f689ff30b247f9c33106193fb633f844f0d52125425b8f229ebb3f8401788b3006235ac0198d5d1abe39cc7ae8fed1eca3fcc7b286270f363f541598fb50ef210a47d28e6d0c7e22ea7f6c4f7116615944588fed01c60acc160862b0ef219fc766851d1eca3e947fa8e6d0c7e22ea7fbc6270852164c7cc4ff588aa1c143b44ff39166159428e84df0a653d7601788b31eca00bc0168033006222cc3bc867f0d523c8c7ae8e0d1c16124430288b49ebb39cc0198031005e22cc3bc8d471fe23d7430288b49ebb22cc7b68f5d11753e4e43a8f929fe310147ab4fb18ef23ec27e9c187116d3fb64588fed01c606e445b85ff0b1e3f4a7f7c7e512ba1fa27f6c8b1035a038a7f5c5231fd3139c26e4fc98c623f227f3ce0b1c2612ba7f2ccf11d0e33ca7eac7791fa93f8e48081869ed738447b54fd98cfe1da27b7cc4904ee312a7c0ce710c861c627f0cfe1005e00cc45980311cf639cc7b288b31f023dbc45a4f798c4e18ac75f4faf90ea21ec7bd4f6f8ef210447b74fe1805e22cc7b2802d006600bc45987791fc200bc4598faf0c0a22d27d7cd5f1aba00b40198d6b005e22cc7d78f7901a23f627f0c8b11eee181445a4fdf811610c44584fdd983a30c27edcc891d0a322a7ecc033006200bc45988b11ce6022c3bc8d471eda3d5c7ae88ba9fa334447e84fd78c9222ea7eac44f0cfe1da47c2c96d1f093f4e45b845b112e17ba7d8c45b112e19fc3b24faf9f5e1e6c7d84e899d12346a7e8ce891a313f3e3f887ef11913ec601788b31f62203445d4fcd889e125279ec51d09fe3cf27e5c7f911913f26448889e9f8f21e443888c89f633ec47d7802f006200cc73d8e731f8d3ede3f388bc9f8f22cc7e3843101a63eda7e3cf73116a13ac7b64fc39f8612ba7e2ce451c921a927b7c40b1edd3ede7db88b31f4a3dcc45a8f6d081610442728e710c7239b27dbc47909023edc7e1c92909613f060b888b51f7f17242e14fbd912621e4312889e9f77193445d4fb9917a1f8c4b987e69f6f11e424084ae9f6b1e6c1f18f969f6711242014ed99176193476c4fb19f5e00bc016803311661de47bb860511693ebe47288b09f5b160c26e4fab88b6225c3b34fa9904e0c327d3c6c1125a1afa7d2c6a712c21a92744cd151d12345a7d1c6830e0618e431b4fa18a061f827cfc6271f313e5e7cb88b09f3b1de47c24f9591620f8c7ca4f9b8b2e16547364f9990fe140c2dc4f898e023e227cbc4a9127212aa7cac8b10c3e11342544e5d9f0e16e472e8f9390f623227c8c5930b2239b27c7c45509253e3633f8f529f1722dc0b38f589ef31de47bc85ff1e913e2637f8e6c9f0f170c4a985ba9f0b113c7c1c7930ec93e0630288b49eff38647168e709efb15644a6855a9ef71b1c36488c89ef322dc0c48ebf0c1e3dde249893909213dd633288bc9ee7181445a4f719c3639c27b7c8b31eda13942758e6d1ce21a0c31c86a69edb22cc298894d0a5d3dae7258e709ed31ae44b086b69ecf17fc7a44f65901a22ea7b1c8b30a5e1aa47188f229ec3192443187c49ebf062445b4f1f9e3e22e27aec4e71cda19f47adc63f0d4d3d660c288b69eaf1c142c9845508053d56176890905dd3d4e37d878d0ed53d462c7887f0b713d3e3818e6c9e9b3a241c24f4b831a22da7a4c77908b6124a7a3c1f303da39aa7a2ce711e46195435f4f4380f2106c45c4f1b83f23c6a78cc0731e323d0643388b89e7f22042dc4f3d9cee162427284dc9e77219c4274f398a0239b279bc4ff0ab13cd613a82711cdd3cce44688611026226a798ce8d1122207443c889e9e5f21744388f269e5b22d436386c90b3e169c430885d1192174c795c5d11e453ca635d895d0d7d3c9e42a896d10a13c963d987b51cd93c8e36586c51ce13c8645b816d03093c763968f1c9e3f390c38a8f1d8e5e39c278dc1f51cd53c6603a859e9e2f13fc3da84dc9e2b039c0748e6e9e2709141218e6a9e231ec445d4e4391721c4472187149e1f08ec11c8e6a9e1b088c1128e6e9e1734d46a24ebb9d762e52784cebb17253c1e75d8b909e0b3aec5c74f039d762e32749ce9315593c067498aaa9dff3a4c5544efd9d262a9a77dce931549)) (q (ReplayFast.packedGroup 6 0x2a2c77b4efd955e2ad2839d0731dfa3bd47768a88a0e72abc5594ee19dc241cc7478edd1d323b6c843518d89e622d28c5c2cf117a1eac45d518999ce426c67451878f5e13a42c49114a0c31e6c16088b0a0bf171c2e585cd0b92417c32b8e7107b21aec82a90609c6f22c430b84ad1c6e156a8c2ce790d0e197431b51839cea10242015099917a0dc484c50679cf2419a8c0c0b102c606a40c750539ce6414a7f4ce771fd1406673a808700dd406e3f787f1203640628bfce7500e608cc0374fc99cee04440814e8d9d1a3f227d1ce791f4545f673a8fb29f6b3ed44584f579cea3d5a7dece8d1f793f060b38fc09d873a04761517b90ca1eb44274f179cee3c5a753ce451c923a9c7e2517994c212fc52f517784ce2424134517588de16147605173916235b46b480e2a2e309ac4728264a2df1d8c49e876aa2db22d42d389310b493f9e7f388b09e7b1ed479e516b9cfa024a8b4c2e71179459e2d188b4a2cb168445a51638b4e22d2741ce830c69458612a88b8a2bf39e431b515d9d0e20c28adc7c7117545663f188bca2af1fac45e51558fca22f28a9ce810cf545463f088bca29f1fa445e514d9d160e1a8a5c5ef116d452673e8446a28f1c5c45c51458e2622e2798c7911e61450e73c81cca2831c5445c513f9cf60fea89ece850f4544ee73b8102a273095c45c513784b222e289ac25d117144ce74282c6a263096c45c512f9cfe146a896ce7500dd44ae739802aa2533a040f5512785d222f2892c2f11179448e17788bca2430bb445e511f827622ca88ec1351165446e73d8060a23304dc4595117827222ca88ace7709b9444e74181c0a2231f2445d510f8f9622ea886c52f1165442e29a88b2a21314c445951078f9a22ea882ce8b1135440e746889ea203167c45a50ff8f8622ea87ec0db116143ee06c88b0a1f3062c45b50f7831222da87ac4af116143ce73a8402a1e312cc45850ef895222c2876c4b1116143ae2f888b6a1d312b445850e78bd622da872ce8d0715438e17a82fb118d43862e48f869d4f258c355508b91762034818901ca17f01041e988b29ddf3bbc85f8a691d66297c5308a6b097e22c45258a4f1472422c50f8ea114413a8e50f846d144142fe85f8ea3149629247538ea3149242fc870908b1476288c77090731d1e3b7474c90871db626d446d89b69d4f28d451c8ea72115438650f809d1441437e0d4818ea1bb22dc2f6894f0bdd436e09988b2a1b31dd422d8ed6a1af07ec0ff8e6aa1ab22f41be88bd022a40d2869c0af015639aa868c5f9082e125a867c76112c61d9a866c8b1036a013406c50cb95c215a45714f619ec222ea864c7930cfe1afa863ce8d0715431606f88b0a18739cc34083e1077d421e84389c89d473a8c529507ba0f6342a860d07b1a1142fe7518a549d1f3a3c4fa5073a0e6281285ec8b90c921e0c38850bb916a105485cc8b50b96168a85bc33b0656231a85acb310b9e2cca859c8b50b9213ac2d350b1916a232484985cd0b4542be6248731189542b63bc8f650ec61a1473650ab87a21ab2854c68b03fa1d8a853c57302be39c4852ce811cdd428e5b7908d16d9428659f8b3112062cca84fcbf90d9a2fea84ecfdf010e16e284dc823066622f284cc1dd05e1425e166909586624242832cf2320ca39c2849c86110ba2322848c31512160c3279fc42f1e7d423e19c8316a11b188c45b81b30c5e22c2757c8b7032a3f4a774c8b7032a061c756c16f02da39aa758c42f09513a7628185589d5737e470086a49d530bac45e5035867e40d275ace73077d3b9645a85a7128a168a773c8b510ca3a7e274859e9b1336246d38e6a9d3713ec2e485bc9d271bc43768e6c9d7f22c475f88e501c53a5e139826f118d42268448e971d263a6c7788a911d3e3b9c7728eb51d523aac74e8a7114be29cc50f8eb11d5a2884530847313e53ab64fc8a0d1d5a288450f8a6114be280450180c1093e22c2756ca1b141228645178a411d5a295a772cee514523ba47598a3c9dcf3ba47598ee71482296475a8a729d2f2abc55c5089959a2b2c8448abb1d2e2af2844cef1151a3be47808ea5955e2ada778cef11d4a3a8c52c90891dce290a752ca6f1d46294c5248a4b14da298447b8a5e9d47422451f8a3d1d62422e7718a24a1133b8c7728a2a9dc73b8c844908b1d463a948438eaea1173a3c4fb5089a0e6281a843c9c507ca271a842cb7b1d062df2841cbb51d022eda840cbc30d162f1283fd07f116231fc1608c7ca0ff31f43cd8c7ea0fb22ec66f880f19b941ee45d8d072062341276fcd251d16349a83ccd2d1d1a34ba773cee5145e3b9c8398eab14153b9677290791d1e3b7a83cd07314113af65d48ebd117a077c5d35077916a2194278859ea0eb140c30c85c0a0e728047ef8a02a0e3297c53084d3099a39c2837cbf3180e30245fc8bfb17da243c5f24f518a0618647a8506d8d0a1de41e286a6a0d71de41e786830d4d41a6432857f10a9419e0ec81fb0399419632186aea0c7172c2e48f22a0c31b54464505f8d6e1b041ec90551ce21b4446450558d9e415282ec8b509e222d443286090b49416e20885a8a0b3169445a505789e2169282ac6d31ce1414e22583c3077d4146458902f209f11242258e6ca09b104c73a86f7083a3eca825c8b510ce1682824ccc305f23312711c8b51c4e388c2d050478aba) (ReplayFast.packedGroup 6 0x407a947c42b21e54a361938316a5131e041e79288a51712e47bf5289882e1814249528786720c327e0c4f71f814a16281842f110a16e2941c5ff24ad4a0645880b124ff06a487d4f3391721054799527d8d2e1a7c883527b9c0237f424a4e15a202385482c5279896e104424b527791764854916527591760c7445984f11022443a91ecf29247942f645c886d217949ce05080a51cd549c62fb9243a48617ca937d09b062149b63b8877d1f9d49ae84d83390d6d49a645d910f242a37e46ff910ca4cf39b49258eb4a4cb05ac0b491eea4c717042df84f708463c8a930c4ef100643fa92fc4fb0b8149767ef808521dd496e0ef872504c149662fb92578a3e17ca92ad09b0621494e84d832f0d6d494621184b70969493e4108e9ca49b0f1475a524b8a52149c73652499fbe022487752478c76193c8af52458566026c1474fef9fde22f2823c6b70d7638ec82352438a4a148c7365241878e3ad291fc111227548f645e811506fa435435f86bb03be0d048b4523b9cfe3cd291cc8b9081e21b4799523788d217e425b84110ef2125a91ace0f1c3243d2919c8bb10da19248ad4fe98a463fa2799c8b90c923cca918c413096e125a7dfc4fb1f7d48be7388f230cae1b02916c8bb220e443c322922b89de39c2722d10f1c8a4072914c76f0eee3f3a913d0631e4648962779164a4471e9c3d48e6ca44318fc8af521f917210548b38e1d2281487621185cb2437170c4a585bea43318f48c2520b8f4e482a90bc3750702213290ac7f30fea39c2909c41d230548468c582c91176483e432884ea41b18fc8c2520b8c824612904c1cf2285481e01a80a5225548160ed9142a40705ac0b48e6aa403053c0a88f34a3ff0b4c1688e6aa3fb053c0a88e6ea3f702c4159828ea3f3069c0ca818ea01b403445e51f7a06222ea8fac7a5117547ce01b912aa3e3118487951ef8402080c73551ed8f5a1ebc73651eb8afe22d28f4c7ad23cf196c8af51e598ae31647b78c3d183e30a2799c8b90ee6407a873c8b70a5211c48734e8b8eee3a2c3038f32a3c7328c65c51e1994632d2747cc9918ea3a3a8efcc4f18c147766128c3ea327309461c519997fe3052840d08117d1466e5ea8be8a1072f545f75085a10a420a782cb3716993c0e59b8b529dff2c345905197961a2c9a775ceeb15f9463e8c78ad8a1472b0456c519da31e2b4a8cfcac115a546968d191a518c5468e8d091a318a1468675e91a118753af675e919f184d3af675e919d182d3af675e90a318013af68408ebd17d5420684091971dfe3c0c5cf5081a1022f5a8cbd1971e0a466c5b25197a32e46645a75197a32a465c59c5195a32246545915191a322464c58751919dd6464457f4eeb9de63bac5744ef3a31e3bcc56a4e959cea35347878e94a31f3bec8c78ac2a0f735246a38e73009e3d1c0154edf9cea027c039816500dd429e2b68157214d41f645b85290c3e11942f54fad8a4e1ea473b84ff09d23eb27d9c701081639d42c5842b1f653fc673a841f1fe13fae73b87af0b2a3faa771c2c303a93bc67788ee2a0e73bc4527907320fa299a77dcef11df63b7c5284fe59fca41ea83fd07f20f546a67f291a8a3b741fc8d451d9998233428ebccbf19a147566608ccea3a732fc66751d1993e32ba8e7cc9f195947366368e98a397311c62e51c9988a31728e3cc4718b547166228c5aa387307461951c197ea302a8dfcbf7181546f65fb8c0ca3773bb45f04ebb96b23aea8dccb5b1d7546de5978b42a36b2cb45a151b3965e2d128d8cb05163142268448af4a35f42245794ee3949e3bea778cef11dc6289a778ca2314753c2e68f8f0a9ddf34747854ef99a3e348a780cd1d1a4546b68d68adc9d4b46b456d5089a35a422456f4efd9dfa2b128d6d1ad1d4a3c0477c8eef1de22a3a8d6cefd159146ae77e8ac69e1734847854e899a263a2283dcd0320f546a6680907aa18333fc86051a799fa43027f2ccdb1fc941fe66c8fe4a10f335c8434edb99aa3b6a74ccc7b1d313b7663c8edc9fb731dc7ed907f19053f6e7ed8c8ea34b31348d1cc372343308c8cfcc13233b2ff4851cbe71d7b42045e94eed974a3bb277acba31de93bde5d08ef6a1072e7477f50819e0642048418b9b1d7a2eaa841d083177142068408bc69d772dac75d4f0996d23c22783cb671e0d42165b18f049e07466c781908516c2428c5b85085a10a2dfa8cdcb4b23332cd48cbcb1f232b2c2c8c9cafb23232b94775cad11de7463c55f4efb94ca41ca8c7d07d231e3bec7798a8714c63baa8c7caaf156141f65268edf944628da770c9b71dc141e64da8ee09e173c2c83c8edf1a5541e683c8d329e173c2c83e8edf1a5141f683c8d309fcb3f94677907d19c93f967f28cf8a10f421c676907d19c5421e7f28cf69db73b6c675907d19c13b6e7f28cf49d333a6483f8c869d333f6c6494edd9dba41fc6424edd9fb63242747ce8f20fe3202747cfdb19193bb67768e8f1d7a2eca747d08317813bb68408bce9deb3bd47768ebd17613bb68418bbe9deb42045e64ef79dee3bd475e8bae9deb420c5de4ef7a1022f2a77fceff1dee3af45d64ef7a1062eea77fd08117913aee75d8eff21462de277fd085170d3c267848eff21462dda77fd08517093c1e7838eff21462dd277fd08517053c167828eff21462dca77fd08517013bf677e8eff1dde))) (q (q (ReplayFast.packedGroup 6 0x3a3e9da93b31d1d3b6e8c48eda9fb74ecc7ed51aba0f246aa842d2f721093bde97b8ef69deb4bdc77a51bba5ee46ea752d0791d493bf683c8efca31f3b8483c918ea35b41e48d64ebd9dc24bdc83c8ebd18714206770907925ee42028cad0791dc246528d0cee125ee41e48d0519d9dc241e48ce4eeba0f23b847754ef3a0f23b847794efba0f23b8477d4ef1a0f23b847785191a0f23b848c88b26a36346bc8d851dba312476a7f2d1891fc946a68c491a8a10f462484351d1a76a47428e7d3b5239d3b769d98edc9d334ecc6378e98a8074ed464d5401a76a32729ffc45308ae39b29fec379065a0ae40db90e4a7f7044c89d53f988c61c143b053f783b609829f4c8b91cda4fa431e901ea7eb22c46f083d7205d4fce45a857927e3172c77253ef917a39c490a86571f6d4fb6459819521b54fae411830c9eeb077c7ba53098cba4c229f4c6f50dee39b29f3c87f2687218c9a153e586720c329b8c77526e14f8e1f188210d6d4f862c7888110994f7e43f85030b814f7653084bf14bd4cbe45c8c211ede4cba9edd2150f4a3fba9ecc7a5242a443a9ebd1ed1cda19043e753d5916e4f4e0d390f8a7a3332c6669017196632da9e7ccc3274233129e6cee120f23bcc8658d5ca7970c749e4c30f12320c429e3c8b7032a3d2a9e2c68927871e343b653c18ee61d8a9dfc5bb12a216e29dec67d0d0239b29ddc581116942262e584230b794ec63fb830311794ee6158822d04c146be83c91af27722b3c9db93b121114ee67529088a76f4c8c55d53b5992a462c64b5079950622ec8c68a849dc33b841e89078a76731cc3c38c70a7633bf48d653af88c610a487952fb916e02640d692faa75b0cbc18b53ab88ce0f7492053a9a1962af29d3c8bd03ba4e961979168a5cf066c9739100a74722e420a873b2079357e0228d5f225540d681a88bca743200c4008e709c1722d42e590731c1616fa9cfc29f054a231a9cec2a9051d4e6e3bd829722dd4aee45b809925754e6635e8e251e454e5e7ef842f04c94e56830878f04d5498693088baa727119c1ee8eb4a723075c1389170a71f18e4329915ea69f4d3c8a7538d852e0a3a9c5c63f20394e260ee82b104d54e1e23184671cd94e160279383806a44aa6f5cdeb1bd243ba9c0d0f51be643ba9bfc8bb1ce248b43228e490d5d4df6748841722614dee440837f04d54a5625c83cb252a4de64978494a553108c9545377897612f44645375916212dc21190f0a6e722e43259371882e407a9b7d361125e48929b6c8b11ce20f64817536b916212dc21190f4a6d3357c021912aa6cf22ec45a8ddf1bc613bc9168e3520b14d961988316a6c71ab435783d126be436a8bec42922f9489645a85c924494d8645a85c909de41629afc80f11754d76459880d09e23db29adc6030c163dea9acc6a91c821a9a9abc3d122554d563068f5e9c5b44047169166a6a700e48955351916210bc7cb4e279c4e156a969c07b25a54d3e71f9150a69b130c26088c8a69722dc0ca8f5ea69306b445852c99e464b2473853478aca13dc76652ef9e464bba8e5cc19185e31048e553459e4639c432286aea6871e94428534190fe497a976d2ed0d5d4cfe84d86baa5fb1b2c97e533d86e60d7299dc8b7034e3d6299cc86722cd4cde2b28e70a66b39dc7365333996e331a998c8b50b961054839532f98524cb661e8c52a0e722d48b2894122cd4016791906320093ace79186c09de33bc47599072a65701dc8fe52e7832a4b9c45a532997b22fb2993c4291cd93b563028ed4a64b330c4018cc4a6472b840a98ae2a643312413f8c4aa63f329465b531d91624c6e04490faa6333c0477752c39d3a140c961531795c215cc571531596122c42989c1dd06e209aa988c66504d54c3e8ae88c8a02b312480a8c4aa61b3ff470b901ea617076c8b450e189ee4382984c63d22bd4c1e0b181651cd54c160d28f5ea60722ec324880f1bf94c0635d895b0d794bfe1ec86baa5fb0f3440a92aea5f722dc0ca8f5ea5c322d42e492e0a5f32b842b68ae2a5ef2e5c7dd8b98a5eb2cc42eb8b32a5e706640c988c6a5e322042178f3f1c4e16fa961cdf50ac1472e8e591e5239a31a48e78edd25854b662e392d8a5bb4b7445e52ef9ce2419432192ed924e1ab2975c3e311614ba627787f521fd497e2e4925ea5cf13c445952e5832a22cc0cd905711694b8e2078e6ca5c322d40cd819520b213ac45952dfa22a39b296ec1db201938be7179058a5b70cf487252d98b9a232296bcc4118ad4b567018df70ac54b4e038912ca5a307f494352cf916e06b47ac52cd83523e2a965cf231ce2195436052c98c8a1aaa963c4e91cd94b168848dfb22154b0e8e98c9d257e32a4960ccbb19954afe8ed90871d12469c7808fd11ddd4aee95d88b6a57b13c488652bb832a403a7e0c167253224dc7e052b98b9639c295bc1af118d4ad60d488b0a56714742908e6ca5632c4459252af8d52255435552ad86620c32955c3e31ff54aa62e585bea54f105438d52a58b96109c2df52a391621e5c458842f07c643ba950c3cb0d5249ec700892f09314a7e20590f2a53b40747179106a5370f0475a529989ee17242e052979c6a38a42e0516d916613ac2e4916c9f0319246fec6a71bfa1aba78fc8b91e3e3c7420a8f80a52b0f2c25c8498a52722c425b842521e94a4645c864910da) (ReplayFast.packedGroup 6 0x29247518ef09d8b2fe43718bfaa06349dc45d92152062251443691111d8a1934738923b226945b68b688b4a44f489c45a4e999d3250028e7ce99239d3c1e7838ef69d4b3a9457751d1a35a2bc2a00d40123a15546a008caa9ddb3f6c6278c66a34b3a3c97b8ee120f2469277acef525ee3bb45f1554f9dea2f7aa01cef517b93f6e7ed94029dbb31ac76e54fb816a53eaaa6cea108a222c2aa5cea108da22c2aa4c60d1169551e750846b11614f5e43193d6aa2747bca8954f79bbe53daa03cdd9280d4f6e9ed88bca7b34f6445d4fc1a7763f0290fd21f116954d61589061057a54d4458545b8dde516aa8ec7812a39543616a950ca2c7458c45a54bd847e52f2884c31d221155162c3917aa8630414a1853b5916e187c9da53ab8a424eaa9facddf27e94e1604b9384a61319f4984536fa6de22d29aac5f926a9550e2fc860d1ebd55062268613097643a292dc37f24b547a637f91e8aa7f161420791f0aa7b218c3d2884ea4331bb490c520d8f4e48328f9c1f923e53a566a38e94a9d30134a74520983ea0b2c904505387ba414a947c6fd251d51263819448a91b0f1ca46548f99863314824948ea94b529445b523f859a48faa9dc57d080e107c879553982ca02d41209018a4171bb490550a3a356428aa9bd08d0c3643daa9ac775089e1d9aa99c8b100fa4312a98cd591aa63cd2a97c6410e3554b67e7901b0c06125aa95d08d03524efa87ec8b1200623c487e552990ce214aa93c88110a5549616582cd1cd5548e2c3884eaa43492c2f9551f8322409aa2dc89728b5547620b9518aa370f2c3565143a052450aa8cc64910da1c6aa8bc4e522014a0e30c858f2505545616488bcaa271a2c3b98768aa231bac43e9342aa1b462c165950caa1f22d420b860520ed543645e950b90fa3c9aa84c7692026117c7af550798d23b72a82c3e30ab153dea7b88baaa0701448955501863e4532a7fc619208d53f68468f58a9f702dc73554f990ce2142a7bd21509de456aa7ac4e9222953ce8468f58a2c713842e49162a9e315fca3654bf916a52fc88054ef856e0a3aa76c0a9015a39aaa75c8b1218a237c80151cda39a473aa74c09727053bae7798eeb1aba4c8c56754e798a65396a018c651fb5538e3fe8cc4a9c31dcc85454df892e248c24c53378ace4cdaa6ec61b0be5536e19888bca9b338cc73854d794c2297c07793dd1161535681684b4a7a34f4484354d397f2243c5fd51dfa3be3a3aa68c6f3046222e27f6c6851fd9533e3c994cd87c61aeaa65c8b10f2643baa64c7930eea1db2a63c8b3223e237488b54c58b7e251c2de54c38afa10b494f54c1916206a486254ab88aa102c2be94aaa97f254481d54bd846222e437990d8a977210c424916ea9732c7485a8b251675448645e833122422424a3a54b7816a47baa5ac7931161511622f94449d9f3b3c49d8f52a6e3219c9b854b3a6e222e26d6d1691b5a448aa58c4f91042156c4a7855ea16722d430290b2a95f22ec276901ca95b1be437e8e6ca9571bf421690f2a95322ec43293d8a1c703ac07690e31e29529e234949ea1432d048508b1d16494b56354935925aa39c2a52d0f911da3d62a51c8bd0f4a528690a914ea93f1bec3c790ce9f873f0c458549d815a44aaa4dc2d905b609829e0c6ef278148161659204a933073c10554979cd640ac895549587c21484a49c3c31d69524683087931acd523e17f88c6a91b1484861548b8dde52263ba8762a0a71484829548781525202a42c8b3032a4472a41c15902ba231aa40c085225951fe04a80971cd551f6a008ca8a8f707748b854798112519a882c5fb10124412a3bc8bd066245a2a3ac8bd0662448aa39c3010fee22f2a38c47108de39b2a37d0fb11d643f2a36c88110b151ae7ba9170a8d31a1c8af865b0cbe45c2a33c267120e099289cc8b9226a238489c53118cc24c42a2cd459117551967ba81dd22ab22f48ab894922a9518e0448266a8c317e420b8492a8ab22cc18e9454a8bf4e8473d8e6ea1cf439c45b545da0c20982a2dc58710ce2162a2cd15b1286441aa2bc58f10fe2162a2ac03f21b5514e4339100a8a33f7c0448f50a89f0af4a274ea9900a23226cac8bd021644ec6ca8ea8a89f50741308fdf1ea15136330915ea897219442c54498f5a510aa23c45b288b1de43b154438d064882a20c15902ba3a5a9c5c8bb1cda47b49c5543f8ef61dcc8b0543da11a1702a19d43311693d9e1e78f66a1cf1864873543b8f4a21f442c542f8f4a50ba7d1c64f1f4550e645a81072202219445d5437a31a4462a1ac5f70bfa4472a19c58720ed50c6085913aa31b463445d5425a84a359c6d58e6ea85f21f47c48858a85b427c601542b8d5e37f4a14ce471ce14a3e231928ea84f21fc42654259162039c03f90c4a84722dc053934aa84308b405382b12719507e5708ae302ae057c737541d857a506e0448260a05b12dc8165419a1b6364488e5417916243a449990eca82b19fc3bc8764a8270f8c874541181d603b44635209845e076c9045109916622ec27888112211503e30f9258a81b021c8bf508b917618fc845540b8f2611a43b054099cfe39c2a03d1ed2441472e45c886726e54afe45b845b112e43728c4c8bb231232f48ec93d1257d4ed622690eaa76746249d993b51812306c60191caa80b462495f507fa31241fa8e6d3b32399)) (q (ReplayFast.packedGroup 6 0x5954580568dab12306ab45c78107a2124ab44c78125215a1e32b922f12561af2795c3df0d6d530e77288baa7ff4ffca61503fa07e3cac7bd5685889a40b424e56839c863dfab40c8bd09f21fd4b0b52b98b924ae283dc03920f559feaa680b1229559f6458844d0f2e4a4c9b6567ba8e639f49d056798a0a4e9ab3bc7f7231a456ab3ad069116951de1be9476ace713a4aab5671aa8e029c04c889711621e4ca0a4f039dfe3c0c783552390ca548ab37d1f70c92441aac9c85312e2564ab36c8b10f26504a872c2bb21c9578e70695e2acd71924b0e56698216599e082913aaa531bbca9454d3a9a62f92b32d665117a34344438d0eaccb34341bf8d0eacc72cac8505661916a1b143658f232cbf1044b2ecf7f2cb1596e925861f0be5596624b8925093538be71a8e2e9eff44047bf9166acaf22e43219628acab2bdc9dd8af8aca70c741875651a3164042b27ccc7187a32dc62995f8ac9b0dec872564ba8fa32eab24c6870d1239b2842c8bb0fe6441a782cf0521093b7e04382331dbd591e45b81a929da3d62b22c4590ef21a143b2549588b21a24a4a5643a326477ab20c8210cae1a241f086bca8b322ec3f99458ac7f195c35e563d84d223a4135563b9c7639248aa56399d46432c459941f29ae3baab1bc8b7035202c47ac56358352065404c818eac6738f47259154ac634d7c188562f9cda52b48af4ea19d4622c452493dd1de53bee77d8ea3943e28847518ea11161442e5898b25221558b63c986c2ac57500c5f8562991721e0420b903cac4f39acb12c08704c1588e2c185851cd958868158eaea28b22e481e896922893bee77d8ef127ba292ab0fc3c50d0a1de4356561d91721dcc7fe53ab8d0a4eaab0dc74d0eb643bab0cc31d06213f26aa485dd2ab147fe8ff8fc8ac2f3edc4af914ea50b189c942561581e208a48995613916600d486d540984f61cdca045611a17e00fc356560f9fbe3d5ab06c3e12c19359e45881a91acd506e1be941aac1b1164926560b83ba0df4a0e560984ea01fc8bb50dd916e17e486e56079eea1af2b02c8b70b0e4372b01c0892bed58067838b3b16a157fe1178e6aabfb08c4af955fba012125aafcd4e5194957de130891104c535fe6bf8e6eabeb4cbca7255f39e6a4e44133807f1cdd57be3ba95eea6e34dc445c5567a172559aaf8c3e5009e1af2af7c4170e353f6e8d68fdb20f24bdc77091a318cd3c1e8d68f06a34b46b48d25085a35a4212784d1ad1e1146e68d691b89d7746b475d5081a35a42026b3c8b1056608b404491771ace3cd2af6c1dd1f4d57ae45c8867203d57a642d9376a993113ca6455e7917239bc79a81d12261579622787790ed95026a048e6ea67f0cbc99f4d8b84ce09948308f750d8136366c68d8b222d545e45a84172a2d4cae057804d22554a8e058954d254544d689a913703a24caaaf1c793208d578601d815f290945361b0914cabbf189c2818423277d577645880892981576e27e91869af3456c7228e351ce151b637d946c9aeb35d46bc8260abb30dc41bf8854abaf0a4c116828eabab3ca41ed922eaba71d94ae8c96d0ed13f563c98fd4ab9f219c3758850ab9b08b411a8ed69e771bbc79d55cb912e1bec42655c9916600fc9f655c7889a57162fc85f2a62b2cfc85090b52629570e45880531d7d50f67af8fe3287957067919065079a4aba9d8c865116951cea3993b11cdd56fe1ee9584ab6f0c7418753d5916e4f54476933aab7756ec4b795b6a5eb4bd445a55bd87c6187c712510b967a2c1c77f54d999423292ad1c51f2b460c3aa2fd3b128bd4b1696294d922154a8e9518627116156ee385870921fd56e634483e10d6d56de3858709203956d645e915112de4562809c7730cfe404aad9c78f2b634e1c73686850ed156be45895492ab156b63b9959cab57225c2c3940ea8bf51cca2f51259b1e4492ad4c0991161569eaa4908d21f1569618e9010a74b4e9445e55839ba6375c28e84e709fa560aad1c31d116556867ef85bcab3f225ca2b5477917a0454a3b54a7912e529aacec78d1fb1566e2c4858b1cd940965fc902517f5566627585c90aca44baacbc5012229565695a8f58ab27557c426559181120acc130558f89a20f2c248558d90ee17342de51ad96be55245ae51d1a3a246b4ac58ad6a35b46b4577558b95c22b8c47f8aceab13304460782350de622e2ac3c8b510ca4402ac2c4572499560e8f692deab031154760557f917613c432490ff12de4072ab8c6190c4e55c445b557da1360c32abdd09b065e453a6d8c42f270136ce6d98db1226155e6342929aaaef51fc74a515b9176456c4ab910eaaeb3f7c7ba8727057a0982ab9c46108ca39b2ab8c0b1116155be45882b31acd545e45a88670c0a1624a8b5323957a428c4598aeb15da4c8c567919eaadb22dc05381951fc722dc7f18f5ea9133a4ca44556b84625344a4488b8a207220c88152cda59a22daab4d0bb2acf38b4738556584623a5c134556390fe15fc92f92b90b8155861f1955ca15f314c62a90af186a464aaafc2350dde22e2aaec6271d39556e16582cd29f54d46458879726a146ce37791b2aab322dc7e988f121f146ce4318ef6a36f46dc8d98b3116662ca44818b1caaaf22ec432901caaab1dcc377876caaa722d44328e149c27125470984929def213c4a98856a803225c7e9523b9162) (ReplayFast.packedGroup 6 0x32dc6658cc7210e4302bbcc1672c6d5dde442842f0c4e5dd628193beaee742fc86d532da65a3b72991d3232d1d5a4e6029692aee322d427790ff1c6a459288cd1fd22315dbe85a8b3aa43f384438d56ab916a390cb558e2d243d5db616f8cc2aed7292c778523ba4763bec97d8a34a633332c6529087196e3f946638e8926313ed6bb0826b1f6a0992bb4cf23299d5d9e15980d104c15d968b8826b272e41847cb576387ae43c2bb0d689122a54727e8ca6101e6297a860cfe51db63a248608ef91fa23c2abafd18d221d5d7632187372c395096a958f58a913375ca445655a23a50dcb2a507b815a41eaa37c8b1011251bc1f28261284a3dd473f8f230d795d6e0d6818eaa7f10a4a9f540594be03d4a02503f916a40fc9ad9166aeb3487492f8e709d3724cc74d4df3a87a55248b34dff9bfe37cc2ad558fa572563c96c5757a6ee5962b8cc8b32e32447c43688baa23f447c8c6901caeab22dca5290f701463ab2ba9c8b7201e55640b694eca8df51bc4584e418cae5a7c7238e410e355d46aa48fd2ae9f28d455e88b3116229249ee8ea2a08722f43f9865722ad48ae9159042a7df379c6f08de527dd5d36aa88cbaadeb0ac40f796f4ae9706440c75655aa9252fab13ca35157a589c6ae8e812ca95d261ec9416ae8f22d42be84552ace5b5eb6b8492ae8b3dd4afb5743a4763bec95d8a34ae8322dc8158eaea85b50b4b49573f916e029c757573d97da5c92b89c2b32e255cee3c993872aa95ce613c827d118d5cde1168e9722ed5cd61168e9704d55cce91d8efb270a28d2b5fce492d7d5cc673f8e6e9f6b3f7c7da572f96aa3c22a39ccc328e633128a5c5790bf2452aa04c27f28115cb605688b0a7ef0dc47358f1327ed5cae575968eac4f28d455e88b31aba3a8c97c90709d933b24b1357299e6a09aab93d0a715c558961229624ae2f103cb8b572598065a4ab91c03f29095c8620f9182ae3f1dcca388ed6ae3b3b1c90a4f0796763c1ab8dd19f1ab95c6685f803f0d4d522622a9488ae2f15f49d757158afa3b02b89c08504c14abe3c092ae9e0f2fb45a88f0717b144be27d87f509de172489750d3a1a65202889c0c122255c466ae8b12ae1f357477f570d856655844584ec597f22fec76286df11915aee21196baa6334c6476d970ba1823f42a04c73b28115c2661e970798065a4c61456c390c65b0ab82cfc710b15c0e2fc9604ae032b84571941f1cfa5af2b7fcc3516524c545aa8f0928062c9459d91bf17e22d446038f072d1a2f648e18bed27655bf65a88f06adf735745898b24adf30764130540581ee231a866c08921994b068e78edd23a651f49609404a55f3c8c95756f787961aa297bc64910c64c32b3dccc32cf63312902c243240942be6158c3d215e4bdc62951f3809a025c8f94eb587be3ad2b51d16722ca5524b515039a07240faa2ecf7528b9419e8338e6aadeb08fc14c80a7051d51be044946eaaf30f54abc56f3885654fab78d19b23315bbe31e944caddb15ec2be8e6ca5c74e3c9718e42add72cc42e78b329b373d646cd8fd2a43f487c73856e9835202c47ac56d9847e0a6492256c5ad8a5b62b73c4fd22295b96720903cadc722dc05892ceadc3192481e556b847e55aab6fc4f1297d5b3645d886d0c8e5b34af756dd88b6113c96688b0ad8f252cb635569916a105cb2c84931bf255a2b65cacf2d955b6e3c98768adb35b1c9b656d79bf2125ab6ac57f11695b4e45a84171dcd5b4620b8e9f90da3a7ab67c77509255b2e8ce96caa3cf19048f35689882e5a22b66ce4b220d3f6e7f290c11fb55b2e6ae93a91d455b269498e70ad8f37846f296b4a6db4dac9b656c59bbe378cb5a517d881a45f2b33c1092ccd5b0e324901ead83552487c53d99176377c6f184ef27b1421645d8647210952c62b694b0ad7f38fcb4f56bd8ada15cc738567d9162187cb3e56bb9bca378c81690f112564daab5cd02d27ea0f5cb5bc93521e15ad645e921522ae3fbc32b84fb1ce15ace6f98dff0ab95ac627d8feea55f4abc1e59064a6370acc98d4e2790ce22d2715ce2b207638c67188e26ad5f182c30188c89c471404711904f1cda40b4b56c3df282d5a1eb438e70ad5716242c593e8ad335a6445b56a9916e06440d090f8ad4f4d5c24956a5a1024662b51d18d222d5a8622c83c50925575679195d4ad3f1af449586c0ad3b220c43b935aad370f2c73856998322068c87c524d87be4932b4bc57d22f95a562b6911ca34715cc88e54b38c8252ca83cc8b70322068c7af4ee18dce1e343b45305916e064498251ada3be46b497bcf6f183d3a3e2e585c925b21b447384fdb9d123f4498c4eeb9be237ec2ad50679e26419a8d3d1a71fa146263ba86e729b3113cb1cc78f0ed145762ba915cacab5954b1c5665acca5544a6c91889d4759547518eeaab135624b2a8ea31fb54696ac48ea32caa46928d6d5891d4659548d68e8f25ee3b8483c91a318c14eceac4966527654f36b2a8ea327995016b329404a33356248cc51c3ab12470a7eed5891fb9463e751918e9d7b56247519655235a3af2840cea32caa42028cacea32caa46528d0d5892caa3a8c8d691a0a33b3a8c8ce4ef39d463bca778cea31de13576b2a8d5ca32359547519190a36359548d851afacaa46bc5828b1a9d1359947444fd1acca3f42b49d58918315a46b2a8b02ad1f)))) (q (q (q (ReplayFast.packedGroup 6 0x4834bfd87630ed2398472685032986180c3058fcf0f4a20ec8a758078ee622ccc0388b3116e1dcc84d95b72796462c16a82d7117a19fc90c97f7116a21b4b449761082e468cace8ed70ed239848308793046222c4bcc977f27763ab41a78039225651ac13385032d8e57c47ef958d26b655a2c03c8b5246219fcc0396892136462c16a891905ae3aac11897612305601e458844f0f261da2b53d6a71cd55fce45e887f2fe55d4645b8e732d423ab4ba858058faa50f2c01d1a32311600645894cf07c638ac79157ffac1e39b2bfec8b5082e21b4a128f1d295639b42bd9224a98722d420b87732d42124cb2c83cb1c3622f445a886d0a0652fc27784e91ce239b432b97150afa56d42d794c2a8c70dd4a3157fb917a22d420b886d0d16116422a9223231207d48d15425916a21b4397878d0cb61b04791922709de3f24a5f54b5aa9652d28c4c41710da1dcc324845908aa39b4274857b1d3e459423d90630d593aae45e84172a3a22dc3b986490e563aaca2697872312201440483cb11621ab4a768e012efe126422c9424a30722f4281835110fe51acada5425917a221428194ab2b6a39b438e978d277e18a496c5231882e547443687730c920c3c9af906d2ff222f4974867f0d4e37f4357942b1c9e391c70d8e112462105c43688b722be1d8c3b484971cc23f243058ec12a5a5092918c8b1089e45bc91887691cc2182ca96910721fe488c2cc9182a84b488c883515f916e552c22a847b2446412cab38503220e457c9dd87d528493aae324886d25d241b420b87730e5e50ac78e868307963aac82584550931412e736922309d24072bfcc30f26be54743b986490cfe3f5c6fe97f9082e21b47708f1d08f613bca5f57f9aff20dc4b4482310c921dcc33f906d082e5d84a8e886d28d6501cacd977128563874708904b2b024b1abfcc8b12db7113cb6d57f7aa9653b4a5ad4b50ed15fd65f68f0517b55fce45e95df2c6639c2bf8c7931e515fbe7568195031d5fa6331878d1f5a5fa2bf6d1972edd5f9e92597e71cd95fae27c95b4afd356e473657e787c2186474e50039162025480157e5a83239babf1c47108de51c4911864128995f862bc92b90b5144562719114abd7218cacf515d8af2559ca5f8ee52d8e50dc74792d90f764572bccc8bd116e53b4aac92cf1eb2552484696c7092652fcba384e91cda37b4bcc51a3917a22cc45b831d2a96113c22c8455116239b4b6384e90af61404a5f91652a924ae47e98f5f201e0f6c756908d0ab600e48d151e78eea105c436954b089e116422a8fd3116247b4aa4857f1dce39b4320920b23ce457caf5871b117a3dd4118827706e245c27b8c4ef1ee15f7e281934e9ddf07dc05a80b7205256da780cf011ddd5f7645e85032f594fbea1b9100ad8f22f4b6393eeafb74dbc9b657d98af615f4b2457d79cda55242bd8e9ea57f22dc2c385f9257d43ae45b85790c3243aabead4ed21bd5d6ea76975aa6d722c43c7936aafa713bc81c9058ad675acc73857d18b8624dc94c57cfa9725bf2be6c3c51cd95f2e3c083c528c15b4645a85830bf25b42be4cef114964ed62fc93b4af8f0654bad57c59de2467abe1cbf12f83301cb4857bf810644b28f0cca7196e33348438fe51e02478477753d3a7a622da960cc4323ba4b02bdec5792b8d4d4645883e30c4e4d42bddcca7196e33348438fe51d123c2c8f0d70b1db6332465091e0af732f44bd057b784623a5c13357a99f5a5ea2bdac46f28e2492caed57b38f4a567abd8d19b29ca466485757af8f1a404a801c08520055eb645e88850cc656d2bd5c26704d2221c7ba95b4af53482ca3857a79886315abcbd4712f2d5e967ba900caf472b840ad8ae2af43420c84f9724a183331c86051c388de5e5a8a3c7732c3a24c48a35727ae4e2b8277accc328be33128ffcae12d7a2b8a89ac8b9054644d2b5dd6bb116135360b68d4d23fd55de6a68d4f2aed52266e89488a49b1a04225924cab07376c2c89582a37346e477a4ebb9d763bd28ddd1b923753be675d91ba9d133a2477c4f019d123c02b46d68d23855e7eb468c2ead235a346164ea59d4a5a428e8d1d12d213c265ab8f08ad1f2bb4b47533986fe221c45e4e239c4622c27a1c8b5225a45fc7a1933911715e5604c9794ae7719fcb9d56a3a0e65a8a6c5d4671b15452e8a588b6aebb5d7445c56c3ad8622e297bd2f71171479e37491e6adbb552cb6e563582ce58d2a3bd47711795836342960cacdf4d7cb3755e1abc222caaddd5bb117556fe29495be9faf0c749af8fd71f4956ae23495aaaf3b462c18a54f79bc653daa03cdd5280d5c5e3789716ad2f102cb4b5689ad1222e27e4d3bb1f91585eb0b88bc9eab3d5445e5431859a50c2aa0d54111613fa62c687a90a023fa2857d0af265d5d7ebaf93faa17b0a5c85e579b9c1a3c8abccc3e11d395e5e3b993c2af2b065486f52c198ae314c9604e9f9d3e22d2bc9cb472df95dd644286192ee95e4630c978f8af217cab5cc8b11bc25ae2bc6c5010af616f29b5c8b1085e22f4442936b21ea4e0490a961722ae13ec32c902caf17115422c8e6caf13109c39456b7916240b4b5b902eaf0f5a04bc2cf1d2a395e0e6ae9196af0321b4af7577f916e06a40b38f58aef35de445b577d98a6541ca72947d194a32ec65b8ccb198e3f6e8438edb1fb55deea3e8ca51976) (ReplayFast.packedGroup 6 0x1ebc27a9114aff3426c45a97f9243e44ac45a921f0af21864436877321360cbc33f94ff2136192445a886d243e18642bc832f2d9a0dc4bfc823f0cfe5dd4a8e870d04ee4894a3597fd116a15e443685f921755ff691386bd07b65ff47385775ad1222d2a7fc8b108d20f8c3c994cf1c1a53fc3b68f230bbe4d82895c8bd1f5a44ac84d9775047e19243b9886d117a140c7d682b3241a5f9cbd59238a25722c4a9f9159241639b2bbac8bd0a062214bba87272b693f060cf914cad9b19fc3b9878d2d9a5f4627b85c92fa1487ebfc88b510da601c3b98649213622cc45b9423032a4234b9f93bb243e22dcb9f816f02da47bca11908d014e21b4324909b065e3f0411f8371240a3ba401a912b07ca5c64159938d2d115c6645887931ed23dd47da521f917a140c90f9719117a140c45b973f02de05b48f79423211a21b43b9864922be3f0433f823f2e515c66458971902de05b48f794212d115c6633f83e30f26533c2ad93e32baa4a642b6856b10ee220c3ec971910123deabfcd7f9117a6014bcc57ab881e45d438d8fdf04ee5eaaad8d01126be0c74974942aa9030b5c8148f1329015e66bfc88bd0a0622d4c0387730c92426c45988b7032a5e6433f97dd241a08c4ad8909b2fba08c445988b7032a22f4281886d0c920264aac934b27764234a2e890d2c25517690f945cab6322c4313956107c61e4cb8b95b11c42156c3b495090f524874aa596c71d5e5af4b8c935f1abe5172bccd6891169517684693bb117a140c43f8f9926820d54ada8fdf28ba575290fc4150b96487ab94d08d02de4eec04c886d0c925ca41a79029006a44ac06a80cf2ec2099ab94c30f2b6e4d7c9748dfd0d5e41948318415243f487c2e14d5f8462243445988b7032a404416a82d720565d04774834f006a44ac6af9419043a086cb945613916e06549c280992ab23ba40b7816d05aa419a8afc8b7032a4e1404c95591dd205bc0b682d520cd3dae7ef95f6aff35fe444b90d8aff30cbc33f88b5300e1dcc84d88b32ff20c1c7b5915f116622dc0ca867f116a21b43b986492ab202640b7816d26963c6c8468fc10462584a8afc8b10c4e45bca67879320c61da4aa58eaf277620ec9314f6bad1222d2b09c371277622cc0ca88b510da1924bb0841722e2076c7569613231a4594a5f9063091a1ab27e0c67f0ee61e347e096cdae2a4a9e39792a6ae2b3c8c96583db26015fe6bfc8919061d5fe645988b5063a2464bfc51598c3214a41ee8e9ca5bf492c96f5103912a1e548815447926e170ac03c773300e116c45a946107965474be585f9082e21b4a23909b0af2559c8b38e3d1c965ff445e85031f6e456491185af22e95ffe91194431cd95ff6a8e872d1c8e38f4b4482370bf25d8422d909b065e0dc433f8fa71b161d447ef979122ea501c92558019c7a39c28f3d2152446453ac02c8632f65511ec03867f112e511a804ca612012297a727d35f063a41b2b77c7a72ddd5fae45e8f1d0e3a1c7cbf55807a13622cc45b98070cfe22d4a8e8e4f116a105ca8e886d116e1dcc84d832f300a08041018287051a3ab48f38fd31eb2552484696a1092659641e58e1b300222d4b448237082e5d84a8e886d116e5ff4a5f917709d20dc4a3594072ffd60161978919116a5a2411b84172a3a1dcc324909b27960c3c9af8fd720da37f43578e47300a22d420b886d08f615fcab35805b00a22d4b448237082e5d84a8e886d116e418cbfe837123f60acca358267049e3f7c1ae97152776501c9639164b00b22c43c983e324a63dd4c0288b510da3c7432d959b2ee160161b886271f69393e45e8e4f0402080c1468ead241a479c7e995492985393e45e88b52d1208dc20b97612a3a21b433f88b30ee6192484d8e4f117a22d4b448237082e5d84a8e886d0cfe22cc45b87730c92426c0588503300a22cc45e88b5082e5474436867f0ee6192484d845908aa488cb6682d5241a600ab66c45908aa488c45a841710da56dc187935f29ee1a9c6fe96cd220e3dac8af5805b00a462c16a82d7241a5f74b63979927760d3c75691fb056655a4a3582672a860a4cada80cf2d3a42aca4e5805916e56dc187935f20da4ba4a158e1b1c3a54ec24b9223209655247e49107300a4882727c8b1089e4a54727918b05aa0b5ca7b97870c4e390445b94fb252a105c158828f04a25fccb1e8fe32a72086caa496a69c831e4c1f18e41205d393e458844f082e21b4adb830f26be41b435792e92856393c70d8e1124f23f0c30587952a5a43fc88385992426488ac03ccd30ee6426cc03868b116a5474b6d88b12432243484f8be5157a3bf48e891af159e2b5c51a8efb233e5a3c58b91b7169222cc3b9868b160e2c4459590a12e5e3aec8e088b52ec2312420b951d2d1221b462f88b70c92426c73087730d1622d420b97612d1221b445b81f903ea3ab4aac95492d42479cace876309260f2c351823106e251aca03959b10865b34b2e4e6197a2500c5f88c072d1a398445a9761082e5474b449189284a08c41b8946b280d3986ace87630ed230d473090611c9a1e4c1188371238a58248bb8a4b22e24e44a0f80892c4e0b7c1728b1d2972330c65990b51dfe5bf47828bd92f42466cbcf9199188242bc62b94e52a0e554474c8cbb23aa47848ef857f111a3af49128a6114be41c470d84d50e6a3aa4a155219917a)) (q (ReplayFast.packedGroup 6 0x401a932c20124c95756100828d1d5a063a875c8b70bf2116c87557c9af9222dac01cef1149654263ba96da9bd7601c45d5115a22a22d270ec5730ab55d76458861f0cfe22c42348793299e0f8cbcd50bd8d160c3a918c23f2461499645b8ead2e7d4a9e73684e920b15a6e21490eeaf5f04bc9fd5405a80a2982955c7972555470e331879727c55eb67169714a43f487c7b454c38bf23b92ac2c3e12b094e667ba86632b21501ea03924b273148c61599462a41b05547374ffda54a5c52986d30d28563ff27c9c57f0f024f2c187935f0d5e4abc36386c920c642ec70887390c16180c9ad8f930c5216fab5ccddf2d71434e10090d323dd601e324909b11661dccc038339066222f433f920d2462530c8c5830b2f5a470cbd788b510da53dcb4d909b06720c2cbd78649066222f4436918b29ee4a9c11f83750ee6499404482b3217a5d74133569b916211a43c9969b0eda105470e95192c46179c2f08e111bd55eb618582d705aa462c19c867f066222f43b98649213622ccbd696c72a1249cc45a886d29ee600c2bc90bd2c0e22c2a84c331117a6014a8454c3a462601c33f8331117a1dcc45988b510da530c8e187a52b3d530e45a9231300e530c19c88b321360cc432488bd10da6014aea4deb9bd63ad2953c67f0ee61e3433192a71d655ebe3b9867f23860b5c16a86492f5e404c830879306ea22c445a81b529d251fc43690291e2605aca31946f281a4e8ab03c7930c364874b4d50bd847e0b5416b92730cfe0acca7492452db24e3481490bd1e6602147488e711e4644b4356834f1be2581cb895803a8463ba40a49382a00f11a48034e1d90da19fc3b986491e66105495392652a3222c470d8e111c3a11a43c990f522ce176c3b6569b9e4648bc1ec8f28abab19fc45b942325f65cfc0b6816f211a22c49dd91ef243a1e4c18795d526be4ba2a61d807066248c445e98052a1145768c692d920b1542633f8773116622dc97d819511621e4c0a59508af13314c76e57ad8cfe22f43c68663110a5eb436084fb0d963c8c78e9788af8f0264be35231916a54744369231300e0cc445e87730c92426c8ae918b05aa0b5ca7b96c72986116c86894611c365a6aa61d6c7082e21b445e920d0ee622dca7d94c3082e21b433f9802a987530c9dd95692a924d54807908d11621e4c9b6515d916a105c4369231300e0cc445e920d0cfe1dcc84d88b322ba4624ba885f90af251849f98e2d297e0f2c73897d7255d5d46906867f22ba46244368649116e5d440b6816f23de0c3cbfd953b2f2d530eb718fd3116255248169658afaf1eecb635751882e21b43b986492dc622c4b8b97fb04020a34ba897d71fa55fee187935f1c9e412a963c8050fde441a8aec1f72ca55a2e8578edca463601c33f8331117a22cc3b98649213622d443684172a3a48c422d901321b217e486894612d161e243c8888f1c36406c1e5979722b948c6c038331116a105c43687730cfe5b6c45888bd241a426c45b923123160b5416b96c72ea653b4aa497512e8e4b1a918c8b3300e1dcc33f8331116a5474b6d88b1117a48349188145116e105c436867f06621dcc324909b060e5feca6195491f925d4c88e96a303ea5fe2918d65324615e5e436935f063a4ba495752c7a58e52fabfcd0632155601e3b9909b1166601cbfc9797117a22d4436933d2ada5ea445a9797117a22ccc0397f9267a55b47d6890d228e0a5c11b94ef1162419c4588469117a3eb43b9878f2de63fb444b876ca0cf0dd41589421271a0294050902920ce161c0b4901106ba1e9444b945b049659bc83e94670faa3f7ca7f5147921a0cd419388b52f2e22f445998072ff24cf4ab68fad10da1dcc324909b228e48e49488f331fda3a44ad88773117a55b47d692391fda21b484d96ef2fc6492c73695791e3e1e94b4055b186ea08fc15895b123160b5416b830529ee49cc147829b2fa622c4234861f2c4a39cc01a938325c639b4bff83e526225af40ce9738af5319fcbd496412bc622f4906886d0ee61924bf4878d081e45d47fd871b07b65faaaf1d2651162187ca67879307c61b2c706922f0eda578c2778e310bbe179c82c5641a41a19fc7d692391e66492c73697e92af20f84b208375047e56f471288b1211a026c159946ea4cb08dc14b924506160dd411b829705664914a3192652d99578e458861f0f26578ab66c24b06b953fe8ba97fea9df026ca77533d916a5e5c45e97f9300e1dcc459867f241a470c7d688972e3d590679196411ce15f4e9c297d302d640a2be9c2d705aa4e14a3f9480ac4b0b5c8c5837520523c4c043962528ce3dd4bae94432ffe39c49259578ad7b436c88e918d2d7a48ccaddc7d70ab556c643687730c9256c4add84e91fd956ee808935f2b7544aeaa78bf0af2f5fe4c038773213622cc48c832f0cfe22d44369797238644ac2c396892fa60a5c11f82b3248a518c932824b26795f4e45884690c3e533c1f187930eda1b143658e0d208e22544478e710bbe5f4a895c8b30ee6601cbfc867f23865e5c45a901320c21e4c458912b0462518c13b951ca2575a2445a51c3916e0654b1a8fe32ada52d2bcbc32f1166601cbfc979721361e3433f86490ee622d443692a723865c5290fc65b2495445620b85f91c595e5e45b81951fc655b4aa595aca38719fc324889723d2470c92597970b2a) (ReplayFast.packedGroup 6 0x5c763f787f12e3960061b690e49f5f21b4825508f863a423a894d0a321965caaa38d44928e15dee61a90af23ca539476e977aa9930ac414757ed960e2c44bf688b4ab1f1ecc9844ef790a625cc42755339162039ca994fb596763c227dbc5cb20b5455e8ab894b1f6d56069259584af87500cbe157e19bbe13bcbf05761879612e424a57cb88ae5f2ab7fc42f0b7d5786458861b26d95ec69bb90f4a08322f43d48501229d3ff63c08ffcac0f19fc2bc9606accb225ca9450e7a1ce0cc4b325081a31a4fb2b14c9672c514ece78d830ea4cb080c9325665acca1bbc75a5199980e5a32b32c6ef117a21fc45a857f268622ea7c9cf750d6d5aeeaa696ba9adb3c1485a88b4a35b3af48d65723ae4622caae4c6490d4d5daebb5919ea21755240ca84172d414d3e2dc934f0b81600e04c934aa1cf1bbc87357ad916e05bc0548f589ffb5a8474956f197ca427cb784e27a0524042951ceaf02da05bc6f552c3917a21fc2818f9927be4b0c9a7ce0f269d3a3e3678e8eadb307dcb6c52638f020f147d256d5a11a55c47ac4deb9e3656daa5ccb11297142f632b87eca1cf439c85e8deb2daa22f4a8888baa17b209c85e90e71bd60cbc9318881116e1e3495196d51c4e19fc45a8ffd211a3d7caa4841721725eb285ed0bd21ce37ac45d88bd2daa544285ed0e7217a37ac93150bda1ce209c197878d11021dd433f8ee12a965b5471388b5082e3ff44a38df30b961724b8a5263912e163c4408e2710a53ff6be88ffc9e6711648f6561da03e1c6c116961ca69f453c9a792971ce1439e8738deb117622f4b6a93e6a1cf334c45990e716920cbc5f289191bd630d455e8efd159e2b5c58e91d1235e427c7998f6f24c60c7475993cb217a317cc018773233e5a3c58b8b29236e4c54b9791b92382442c104820711660c7445b81952b9252d4a4294191d5e4d2c6c18f1b046601cc6bb80bf1faa35b44588f351f25442e7ea8a4b2c4e22d4583910b1dfe42d4b7e8f052a9e2f6c5f88bed20de5c94b46979f238a310462b95071d3222ec84f9725116622d420b857f216a219c5838a4b146a2d2467d8c35159e2c7455e93e7244a32ccb3294e5215e466465093b319863314400830120e25c0484052639e663dbc197909f19a622cc8738b4917ca37ac61a8abd1dfa2b3c56b8b1d23a246bc5e8926318be1dcc33f9803233e5a3c58b8b29236e4c5477c972f2382500c5f88c072d1a4714820935f1fae22ec65091cd2f6219fc3b986491bfa1abc36288632daa22d420b848d2acd5ec67ea8a4b2c4e442cb7e8bd917da5c94bcf8c4118ae541cbd850419e660cbc84f8be521ce2d245e88abd1dfa47448d78acf15ae498c33f9803233e5a3c58b91b71df2470458e8b29262a5cbca018bf1180e5a3462f8cd3208222ec6f590e7116e0cbc33f96d51ede2f945a48abd1dfa2b3c56b9803233e5a3c62f8cfb27ce32cc61a909f17a22af477e91d1235e2c5c8db8ef923822c7459493152e5e500c5f88c072d1a471445a8b07216a2c44a5c96fd17b22fb4b92979f1882315ca838e992cca5394857919923363c1477f8d5d15c64c5caf0967b19425bfa820cfd51496589c88596fd17b22fb47b78c35065e427c60397252f3e310462b91c52a0e3a645e890e716922f946f597b09f27031c8bb57b199f62c7445a8b07216a3bfc78297b12cc9498e93188b5116622ec18389192a3a15fc324886326de19fc7c952639e66498c6698919061e22d445d8919217a2b3c55e8a351df6467c1168f6f0afe41046f5857f2ec2547420b90b50c92218c61a832f213e2f948738b4917a22af477e91d1235e2b3c56b8a351df6467cb478b17236e3be48e08b1d16524c54b97940317e2301cb4691c50f0233ec583936f162252e4b7e8bd917da5c94bcf8c4118ae3bfc782919b233242bc76e8e992cca3bb414391771fbe56047da9549217652fc77296a12da650ac3dd8e6d1012201477b92471122563a7dac28d160e5d842bf90b50c92218c3c08bd1065e427c45990e716922f9484d8c35159e2c7455e8f5f1fa642346bb8fb5299247bc4588a4b1b0603149b18a5f0d8a1b3475e970103ae44a2820c22d11663574b13974f15c22b8c52582b32c12055c0af90a70c4e57cc1bf92a8a4c722ec4598f33045a439c33f8773116e029cb6a9423211a0a5c431864924c64d7c18386af271a491483088b511620f8c32484170e36410491352639166439c45b96d50c92218c799822d123219fc3b99423211a5cfc0ca830f050e22d49b784172a3a5d848bb8fdf1aee47bc6c193630d8a1b2c8318f232ace4a6c2df54c9916a105c33f94cf29921b143659063111a559c93186031f5d4a6e39c887b26b53cce45d9689116954fe97594caa96b0264a5a50e7a1ce225c86c4fb5ad1208b4bb082df05ba45c47da50e7a1ce22d2aa2d1ed1ded439e87388ba9d8302148bb50e79bd6163c30c90e71d82225caa297b50bf217ca760c58f0a523b04458953f2496225c8bd4ec1845a163c1598773112e46ccaa291ed2f6a103c76095191fbe587613b9176a1cf37ac3248867065e186484d90e72c3a219c2f485291dee48e48f6561dac3a225c33f92391e6646ccaa291ed2f6a0f8494d8e253002501a873c58f112e48e487391b29d6707dcadb50e7a1ce47b2785c4230b853a267448f0a9d6b601c45d5007912e))) (q (q (ReplayFast.packedGroup 6 0x6540cb88b50b0e1de4ac8819508b61de445a81972a92225c73b92170a523d3c3b6878d0f22367c7ba86bd104222f445d837d059a59a4af99688a42f116c44b9790ab2347bc8698e751d225a84ac88ee71175564622d95490b0e225cac885f30c421de47a78e6d0eda1e346cf8f75289222eaac8c45b0ef2225c293924b1e9e1db43c687911b3e3dd4a2488ba9b3f116c2c38d9f2a92225cac8963d28364ce41ba837b06d6485c6da88bd10a6231c792885d10c23a1c20595faa4ff3b24459889708b64a0a764c203040260b41468ec924fe22f4659828d04060804c16930726762b3c5a481f703fa427c5e88be50d160f8c3c9844f2de6113c3c983e324fe22f41be8203040260b4983828705160a34c078f750cb60984a7e9248b01f512445d56f3ade6113c93f88bd06fa0a341018201305a0a1c1458f750f260f8c983980f1eb24234c12976eade75bcc7b492532192334c41286c50d96603c7ac8fe314924234aa48ef12ede59b470691ab1ce247fc8e88ad725ea46bcb958b17236e3be48e091912a9239d47028e0723de0b349fd918d1e5946468c8879307c64eac9598e6d09ea3b328c8c8b3157a3abc51a974f116a2c1cbf688bb19421de49ee9191232a5ff478495e9279e553c5ec8f0520de5e84b78968d185660bc88596a125823a4467d9539059247bcbd783149d93603c458582f916a22ec277959b306347b4717915a9d9b42340d48e0d1d9949fec1681fd04060804143828b051a1a2c93f983107c61e4c9f18f750cba60bc8468ec902ee60ba764cec904c239dc9c39248b0630a341018201305a603c458582fa60e3d6293fc78d25563fec45883e5011249fac16d2bf11695c168499704b057402c794582989425962c13cf4f2bc96096924872704c1564613095911fbe22c430f976eb04722c4044956eb043406c7e156ef880a5bbab41d6d72d053ffe45d87a510ca49dab26d64d1d2d4b0645c8c2125813bde77b884f117a462c7ff4e61a35644a47308abb15ae2b3c19c9618a43322d4278959b0c0a561aaf4c85f2bd15b2eb6592189d9b4cdc76652c19ede4b02c0fc68b1c996076497966eb0371b2c89f5819916240b4738842521d9605e2c3886510a9605645a886526dd42e685c88b4b02711e43545811924a1aaa85cc4112171603e0d493071eb1603613a9136ae4722cc18e9722a7c322ec27888651c89549e44b86fb2a4e25c49f05097a12e0b2c735580b90ca2142c04c8b71d5a53b49675183916a161c45a84f10bee554a8a1d1431cd5436644b90d89d5713c4432910eab1b254c2d89058abe30c749e44e479c7a391c35c51a38d165b6a90dd2d90af2486a8efcf6f18ad39369af830ea7d341841598764aa2f22d445c88672512105ca8b845908aa4fa2a12c8b7089a4372730d72b21964c8abb4c67f2ed1428616a82d706b25d0290ccacf11662aec865971aa427435c8005125a24a45a2ad9cdd51ba2374cad9544d8c7e51329d7c593275d54b69d596a79e7a39b2bf9c779252939067ba866304c95e1e2bf887f1e4d431645880ed055e4312b4ec8bd104256d278bc5951e2d46468c896fcab9322e43b988bb10c62034b3592f72b91357e830878d04cd45167dd91449c433154a7256139d0e3a5aa25c5872895514ea2988b4a8ff22c4a3f8e6b009a3afaa2ec68b0ec95e6627895569b1b363479a51859e4a39b47a79184a1b31bbc86c5135a40244d2a57d0d7295d4dc645c86ef26e15ca643291ed10b1457e402880925b155de0429576a22f46342789116ae332194a1d52df8b0e39b48f684e925bd50ee37d943aaf5718747984eb99c2a38bc73855c18cfe5702a77d4ef0dae3ae26bed549032a124abbac8b720565dd26c0cd811afa099a7a3ce6b1e8e540abfecb1116564c52bbac8b7032a43dab66cd591aa601fc79a8266afbb22f441097dcadbf22d430296de9c63105c3ba8496afd708bc0ed9170a2d709d403f80e722d545d64588627089e5dbe1f194caa3233bec8d58ad72e562c4c8c8976f116951de45e81db059651dabf4d35f1ec1578e1e7880d0a6d59062c290f2ae730cc41648314ad7b22c490a971d07b243a2988c32925c70c6418856259fe622f2be9c2cb1fe5546e365951aad0b37841e596849e3f1e5c2128728a65739ac8f7932aafc72f44b7856ef884243ca91cc8b90de248e2ad8c65d24414b06b4891c72581507ea0f90cb1165509e2c79426a5234eec2c38eaeab9721f4ae554ff84ce418435b507d90fe108c2e2566f916a21948b2545b916e06a49838f58ade71b2440d86bcaba35744a0a5067863a4eb2abfd57f117553be96c86d91d71451e3c083cf0921363e4318d8eaf533fb4af24d8fa3da213a6cccd991b1e0532acbcf252b2d4cf615a836f218d50ce45a88bb0bee105ca19578f8c365e3abfcc7fb26ed45fe7cd884ea4bb49748bf58058dde60127e4cfdd23895e5e07c9132aa7747f40a654afa70a39aa95bc1a3256d572632488632b9250ac1e391ed295d55fe436957ea5e74bcc0c757fb901a13c47b04f3b8b0e225c79d557f91762034abf57d786f64392ba8c58710ce3bda7d2c781079e3e92aa2c8632a89462645d880d09ce1ebc7b055278b1e549a807c2ff05f2231aab4c78f08d2433ab89cfed285551be0769132a9d3334c84354e3a9c6330a809c36d118d501e45e8371274d) (ReplayFast.packedGroup 6 0x568e0f895a29d0f0b2474350e3a1c60bdc17e9410ab7b56f4b594f2d9162187c234953e9c0f39b49de9584b01b22e403b980c9c0b39bc8fe803b290946464ab86a8afbf5f7c45e57a58d7e3ca4bd252f59c1a43a47008e70a26b44d488e51d9a3b25eea985d30b11795b9e95996e6aedf484445e540b8d1607dca05553d8dde54f26b5d18b0f4a35aac12c8b32c221abc9af90dab00322f419782c921314d4e0fc9352a08b170470785b89f8b22c423487931c1938ce71986a51f8a41128a3d2890c0a105c49c9146ad0f1e94a91535d91660f3c9ae52419ba23fb4920533d83560cd499e5287a1ae4a1a92fd21d24be4014b435607ac0e186c92f50b7a1ae0c32a6ec58f29b9370e6e28dc3216e60028abd157117949260b394b9916a2c1ca5c54fd916a219c20b9166b01f075c1388264abcb1e4c33f95e4ade7423430c8f5ea6774d7c84d83149fc34ce41b88fe1277d57ee8f69522a443196c9104e87863a3a1a70bd35f2021604ec0989570f76385c8804e8783e24eb26dad5831cd93c0e58e90b51e05367e238846f23da5ed43819522a42f0dc41189390ab2308c44274d7fa3da21946bf4f49a7e64d1275fc0471d7d56063458ff8b02722d4c08863f0c8a39b473884e90796604ca5f5739a6be5ce2bccc80d2f314a0674091fc9b5b22f41988dad116222f419892811cd651fc02680e72a755aae15f90c69e331aa47a1c9570d594f161948337118d385e23b84790d594fce45a841127e53c7e91188baa71b1b2c79455d5835a08c415995d52719430e3778d8ea7cf557c11693e711714bfe36592feabdb3dd4af64fcb83fa4002bccd7991175493e84681ad249d583637d960d0ef21164ace540da9ca3dbc6294def8f4a22eab06d60d10421e3434486631bde1b0c35b86cb03fa50347e58de306224d7c7ff88b4a81b20846f786fb0f1a1a24a06877921862244446875f116e3c7c15980b10cc61adc0fe86c30d8a1b2c6f6887d1ce2385c21387289f97198c43e925309f256d445d4e179c361cbc70b88b9093238de116938c9e3f198c35b81fd0d861b1436586c90d8e21f44588f1f1bc638dc188935f1ffe22d278fce711e3e109470d90ec9c6f1adc19c925309f238dc7e58fb8a1871bec3c687790d1211643b6540d88e2503486188970df611c49e286890cc61e3434c8de910421b0aa06cdd51ba2492a920c5252481434e0ee82bd04d95f5628281150b715b46b688e92a3034ce41b895b4a7cb07fc9f2579586620b2418a571f859a0c32b41c8b908b61dd42fc84172d06434279bc3e310423cda7dec81d1f7949ce0fb96189f7b1e647de5309881639b2c08d8110d5d404e1b29012a1e7101c20e90f29d4705a40b590d6ad973becb6553cda79a3a8c45956219162113c3c78fc2a13b0b2445e909d05ae0d6416a96210dde0b2445e918b261249cc37788bb112e0b2445e971f1f5a22d2b10d621116d4276459957f116949ce3779272a25b44b4280861b213949ce16b82d524e622ec16488bd06b2462cbca88b31d5e225c4319456af2b55fc45a52b587ca0f8c95a90faaaab55242fc8fd2a8370accaeb4ea59d4a2b848e88efd157a2aec47e8ae2a1274d7c190504ba09622eaaeac2032ba94d8e9769362ab2f374cacb56859bbe5a12bf0cde72fc157ae37795eaaee35dc445d4e619cc24c8a755ceab117556c63d395b0a89b1e9ca2655858a5256129dad3b5116d423e0f8908e9f830a947e051038c4a440a963d2c711754ba697488baa96b029ca5a57bd8c365ef2b35d66b117135fe42a896b109d3c5e2938f16a2d701dc8b553af8e0a4ebaa23d4470b81563e37a958ea4ff07fc9c24d4d9a923532894d1292645608e45b81672d51355e6ab8d53283d356e6ad8d59283d4a7e382929ea503368c6d39168a19b4334458582da86e456a91ad2351fce59ba764c68b1d92225cc1687930c3e609c2ca85272b8e22d2c13c8972b7e609ac16cec9112e080c100982d260e07f4143828b051a1a2c458808903524a04a60982307ca49fc6bf90931ed23dd4a0d95551162080c100982d260e5e54aa491812fa95e56145828703fa22c46bf982d01124a041f290931ed2506c93f86cb1d92080c1009307051a22d42c3979508e211bc3a387591cda39dc8f790d3281a3d0c7488f190b365aaabcacec9116a60b445888970406080498397951166147cbc855558ef2116c3b695550df61c1445c963d2b023cd47a78e7f1cee3c8c86984cd1d2222d42fc9658a8373dd432e865b283622f2849d27f305a0a1c4588089051a06a4c1194c11d92225c142828b0f1a1e443a5875321264604aa48f49032a22cc45a851f2f213d268c09549112e3d22849c7530e7e1e4493f86cb0d921b14363982d051a0a1c458808929823b241018201260e0a2c8698e9121be552405d849709aa22d42c390932cb93d2636586c90d8a1b1c04488b50b0e3d247488411082e3c8c45c8e7f1e6a099ca319137267247dc4294f49916a5964b2e84d5212535fe93f828d305a22c40d49823050e0224a608ec904060804983828b0d16426c41086b1117a0df46bf90d31d22225c86f954901763d243bc845b078a1db445a88bb1e9e161c7734d7f917a0b3408993fb02f236b46c98d7ea4ff49fc14688b1305a080c100930721be5524143808925020f940d4982329823b240fe828b0d16)) (q (ReplayFast.packedGroup 6 0x20dcb5b88baa58328d477d93232fda426c1ac88b3258228d477d93232fda0d6434581f9305d4b06189831d0cfe60ba885c8b7249253b49918ef11df648ec5258a35159e189c9c18ad70d165cac57192f9262e15246f588bb2676113c3bc879324a24d12c17c77908b628d477d8abd116a3d242fc8d5d233e2b3c2a688972f215ade9b08e529e9322d42fc92f9262e4cec7a488baad0335246a390d6a01b3c5487181d720194cae2ab868b006a18646a58d491a8e4eec22691f326561e4c3bc876924a24cec41b88bb26de394e79196f7adee4d127e1c8bb0c8a1fcc8835191a32242aaa8dd51b0d960f2c8c857938a9a14f45678ae32d35492645b8b4924925bf2901cead24065e4ab98cfd12e6241c2901d20329715ffe7ba97fead372b5cb955573916255ccb4d8e6c9e075cbc7849249168d441e88388baafdb22d458397ed2dfa3c0c0b38b46a27322e474b9138aef73f7c214842d11620af4afb4edd9de2113c52552459d92491292bc61924ad59f6432837d117a1e94b3e5593a672557c1a99592a7a7059c9e94f4d918e3d343fb900f11795d968b897651161477e61a8c211852310c8ef91cf265e3b74a3e91d52ef5383e7078e191f853f368168fcc9c3f06840d588c6a2233bc471fcfd5149556f69dd858f21f1585e84d9618a00f19fc803562f8ca218ecb174ee18eea3b82af0c627085e4efaa5bcb29167d566627b9598ae7b2f9484f973c9d6322c43138eb0a917225ca4556bd917a5af405680a92a493e5605680a92a495af645887931f614836adf8f4eac47374445a85f92c46102c27791009f633ec490696bd2ab63e54a5b909b2d7a3ec4906955b1c4a3e54a5b8331249602c4aa388b10c3e0f8c70690e92bc2585cade90471c7238fcc0f911111761ebc7035111a222387c70354b7a96e0c32b0bd24b016222c4aad861f2a0a4ab4a5bd4b71cee381a7cacfb101623e5421488b0ad7b3ec405895e11176551c45e96bd0cae22f43d288b10c3e4fd4b0b84b7205a485427c8feeac2f22c430f83e321d15af643f88bca41b3ec405888b12a8e578490688bb0c3e0f8c3279815205d48362c388b4a88309c4a20920cad73462c1875683855a09bcb1e4f378146027c867902910a93e6eaaf82312b25433e9d888baa8bb556c71253af88164ebaaf0d5e1117a517445d95472ab60b3416594ed1162225ca2490cf2c8a3e6c382965b0bf222d2a53c68b03e24f8aaf0d5e12a8e22eca53945ca98722d42c394c2a94f462c4108503294d4b46816906ea0d321fc83455e9867207c4b0c52eb83e25862af0c0b11f615176a2e95e110424baaaf0d45d2bc23ea4975cfb11ed202c497555e1917a1a2caf0925307c622c40588fb0abc351743458fa71176551c18a935f1f62561436486c5016252dc4588f951cee0f8c30f95e108523da487491ed1cda2094af4863f25395176aa3945d0c324b4433f87791176512444b95470eca1db405887051162492c79b9826a8bb22f4712832f061a1de444b945c9f731fd427c8fb8ada322e445a96d12d054b469689547112e19fc3bc8764a5a34b44b5c567da6720dd442a54a7916221fc30d94f50fd9436e8c690daad73163c7d880b11162186c45d95472d723ec405888b1294e4ab434593e2ad7322f4956868b07c61afcc0a979aa94f551c45d80b11162186ca7a87a510fe4552a7ac7f329e95bc67ff84b720dd53d63fa936ca71b0f649c6563b912e22ecb1d94f52de2551ca5380b12ad158ee45e87a510fa1beca2588b4ac6722f432c96332c763b0aa53c8b10c3e529cb5c8e252cfa1e5c1f18de50caa3da47a2868b1f5144260258151029952b601e8151223941be2fc906e9c933924c0852938ef25672a21d4ef0c8a6042bb7cdf70d815f36be68498a2af22f43d290429c4b0cbc712521f9bca378493b935f202138960fe830ca44317e49f954f5a9ea5bc445d9569016a02c4458879707c6187c7ca842b24424ab41868fa91c4a0cbc90f54f5917622f433187f509f220847dc52218d1647bcadf8e771cda47b47c49220aad31e347d84d63916a161c82c55cb957604b455e56f1ade222d2883d107128a4442b78c5872a8e17e4b7895cb05ae0b54a7688b1251e358c2f495690df2596aab4c5e92ad222c26b1d5cb05ae0b54a7688b1251e40ac16496f11ac6462c45d954729ea1de48ab54f5a9ea5dbca2188b10f1e17949498895111e22f42fc88bb0e8252b43aa9109117a426cb5e9616a2130c44884935f25420f1490a91c3092a1aa4b0b88691ca64ddaa21c8b1117a22eca2187792b65510e736866128855dbe45d94f5251e1e3cbd4964529594426188961922120f0c45955cba316572c44b86fb2edd455e16b82d529da22c494782c9117a455c16488bd1f5a22ea8abc94905ae0b5481585f92a8e53b44589279059222f48c588bb22ae22c445e86610cb239b430f96812d6d455e8ab982f2429455e164918b22ad60be30f96b8ad6f0f74b5b56f1a31602dc05a955b117a40a4ae551c3a6be49da6b1cd63112e1bec9084d639ac6462c45e91c3015240a4ae551c3917a22c48e188b1117a1a2c45d877929b23eb4adf94aca3871a2c0fe91c29b4f369c6b18e6ab05322d445c86ef10ce5a0ab20c5f9112e1c1420596413052433a837c4112cb13b3684d8314a51f102c9474f838cfe3e0ab59d09b0619) (ReplayFast.packedGroup 6 0x484c7268779117622f47e18f1f0f4e10a4b4b95732206170c41b878b220a4b628b1d1631e4655cc33e94ccab8b492497c88b10c3e2b8c22693f72b8a5d7445d901126be4eec86e926b0bf2223c44a87791dba586c2148fec9dbb2b848ff812902564d64322936309123b727f9d26b249222c4226861f1fe649249dd88b1276a05bc2268ae324d6187c9fb8d49085255743c990e9090e411c34594471e92352a823c61f1f52411c81b93bc9fe7458c877575daeba49228b1c7931161557690990b7117a426caae526b87c622c29fbc8b12776172c9ba84230a7615049da81670b854f967438a491de24c8c1ac93e51d0e292477893232fda5d3c1ac88b1249211a430f953f08461e4c1f1966d0cfe17e424195bf27ee426c198926b2ed222f432e91632ae53a1e45a88b31d0e292c778932306b257147f988baaa431de422d88971eca3dcca9055c5a88e57127f9c3591d0e292c778932324923fcc45e867f0a0656149f98e4d25aa480a9f9c779249217e49dd93f31c72394a901c77908b6225c7b28f7325bd353e58397fca7ef492445d90910cfe17e49dd93f31c724fda9f2cd4927ca5adc6a792029d0f3fcc45e835927763a1c7f988bd06b24eec6a38d4f1cea05bc0b59203116a22dc9da9323284a3d6c3c98f689d0f3a1c0b4816d1a9222d445b93b526465094ba1901126be22ecad18779111e225445a85f91eb638e4b4b840b0eaa5a12ba1c8b50f263da2a68c23129a25a227adcefb0a4e22d42fc90112b462254447935f117638e43bc8fed1eb65a12743c8b527763fcc45e8e870c4e0d6455e8efd11664874ba18fbf089a17e444b978eae8749249919743159e2b5cb9591ff2ac25e4c6f5962c9e2739ac78996f8aac32084ab04fbfa7763fcc45e8e871f7e22cc1ac85291d0e42dc808890d066a5adc15e832726be0c6c56792852e6639ac73c924b0852102c7ab4fbf8f263da61f1844d0c4e3da432e8657249610a47df94d4a50b22ec7f988bd2776189c90e9285157a22cc991919f2fda35745708ae32f4647fc8538fc300fe488c91c84291fc25edab5bc339216d3da61f188211ed13a1e0b392bf11694b0677d919ea2c74eec8b14d4b87c6189c92890469fe73fcc45a5443885e1e5c25a4f5b946a102c2448f5b24955a169f98ef114965a1477294431ce13b76a778ee49fe73fcc7788a4b0f263b746a58359157a3bf4459862707c6494496092492e862b3c56b972b23fe58b47f98ef11496189c76e879307c649449609249157a3bf44599743159e2b5cb9591ff1a960d6474356278bf2105c43697e0a5833fcc7788a4b1dba352c1ac8abd1dfa22cc9609627063a5714bca96b7288d589e2fc8ef11496189c76e879307c649449dd867f0ef2589c9dd900120223a8c9af97b51175589ebb48e3911755ade567969a9c7321949b0562d8cfe0f8c6f386c52ed258b48088e3926be6042960c6270f260f8c92892f923fe3a1c33f9769258247fc97c83e30cfe3c8c118962d0caa5ada960d01111724d7c9574e879d0e571434594cf1c761ada7f9cd4b06b22af445993232fda49246a48ff3159e467c6ae92f9262e22d49608d472c4e1a2cb4091ef240a08c4b5b8d511175481686c88b8ac4f17e497c8e4d2b8a22ec33f877927e6394a960d32324064b040fd9000a5834c8c9018d4f24925fb455e8ff3159e467c6ae88b52582292cb1388b315c22b8c0b097a31a92352c1ac92050d16511c8f78da51b4636843bc8daf02ce5f24196830721ce22e47e09569270536be95f88b4a40b22ec98b92f91ab6355c6a883711e2648140ed91711e6a36bc45c970110da5024b2b56b79ab6355c90b83711e6a5c04af991710d8a4184af6538386e23a5c8b855c5863a0c3a6a8c67f0bf21e349f992caa5834c8c92497ed157a3fcc567919f1aba352c9608d5120014b063c983e308d2186497c92512ed1511e0fa81f9240535460fd81ff240535266a48d5124053fce1ac8ff306b24c8c19894470d164b040fc831526be571445d52c18d164c8c1ac8331288e480c0fa87792f9157163bc92490c324eec45a85f927e65ed6729929910664d82be4d2031cf2492430c93bb062a4d7c45d88b50bf24fccb7b8ee50816381c27e84e90b8220cc82c56f78b92418cb7b52d58402080c90156a39d225a8aa23d32324920d647f98331116a05a40b593bb0d163c6c2fc88bb27e64fdc432936ea297116c8a553f79e461de418a935f0d5222ec1e593449ac3116c86e4d4b86b22af477e88b32776352c6b088b7249205b40b3816f26465e4c45a8ef11df648ec5258a35159e189c04c819515ae43dcb9580d701a22b8c97c93f70a86152421794470b963bec51a8ef11496426c76e8793096a12142438deb061a4cec34592d49ac3352c6b097c9040239e445d88b50c322af49dd9111112e5ed499197ed2e365712885c8b900ee0a0414f9130af932af477e93bb1d5a480c45a93232f265f226b0d09b06b20c326a5d09b06b2352c6b0830cae37153429e8acf15c65c6a6a5cd4b1a92351c1ac8abd1dfa22cc88592c10c3235246a38359157a3bf445993bb012e4e0c34596b711660d64995854d1042426c45a8d471a92352c1b890eb02fe5e546d696ab28fe0c6c086900cad6f2b3c56b892d26a647bc22d8779116a17e47a4972b2fda35748cf8ef114961e4cb6d933b24a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48ec4588195279656dcb0c88bd064e0cd47f195ab112e51548c68f172b7e0654a2a8d85063a00fc1ac8357213a0d2c16a818f117254040d082a31dbe44e4c0694971aca5f92adfd5bf1e9e509a894c8b32b5644a291dd7bd14923bc4458918b24763acc45995ab225148eebde8fd5116144468949573832a3f8a894cb492356474455d91291e3e2c5c75d972f160e5ff2bded7bd117655cc888923b013206b497d8f5f2a924d7291dd7612ae648ec5a480991dfa2aec0ca91631fc63aecb9795c5296d444691d8b491e3e2c5c75d972f160e5ff2ab9d5732f794376b978ebaa62b551c75d57bd957a3bf48e897bd16924c5486e97bd264606a4459942322214c56b8d8ebb2e5e52dc5838b14a1bb5ef45a48abd1dfa474478f8b171d765cbc58397fcaf7b2af477e91d12f7a437498a8ef11d96292a98ad3231e3e2c5c75d972f160e5ff2bdecabd1dfa474458e971b2f7a4c8c98a91b929723c22bdec67f112e3bc4bde8a4b0a4e1e4cc1350dd9d96437433f845b116658d4a0c93c10dde5d4476e54199166065418e803f283240cc0d48099011245cc04488b9054606a404c87792b9a4fa4a9994c1017a579a765c61f0b0e17e42268ecb01320a640fb90069d97548444b8ecb0ef21a0c925840b23e1401e159828f0ef2557c8035273916606549394edd9e6e22f286ec89716915d7677891aaaf7b3bc4bde8a4aa6cb0b249b254b7963a42d4a5b559781ce01dc05f4dd78af2375c29184e52b2d55ce44b85f70af2116c92b4f1fa35e2c5c8db5315962e2ca498a5069a316549445e90691175458e8d791b72b8b2c1c58a571b963a46bc8da91b7216a2c2458a4d6d9fbe5312a29c8b5082e514a8cad1951ad94296a6b8fd1214a41c2c12cf231e86394a976d2ed304950fe35586a91f7650fabf3c8212fcd491614b9244accf599c79a4ff39ef6402c3605515a4fe3c4ab70c86d2dc157ae8c595eb2a2a46cabf2c8b303a20c74bf2526b917621943d28fff1ce2255ca7b576faede1ada9fbc67f2e2935762bc861b2439467e5708ae31aae15ccb3d54a1a94222f29f2d33906e22142ad8c67f0e0656c26c0c8b100fe3604a75520daa96116c7ac56e79cda1394b734d758a065a728cdc2c906b95a4eb92969329a6466aa80c2a7033e5402789c2bd1e2559d60b392bf1169511629395c69e7f189c27e8f3e9a9322c423184292a7d5af6458878f1d613d1e73580391e8d45f62c9917ca7273a446b98ee72aaa22d2709c68b03fa5dca8aac07b04c95dce7918f2910420f6c9174fd98f263f62abcc8bb10c64b1a91dd1d11d4a3bf48d58acf24762aeaba7c6910d361aeaa64cf9529913d9e2088f66accb14142819407aa2a501aa30c45b28c13cee79d89732cc956ee3e995baa74f22f4a9293a6a6f34de424c5233917613a491950cf856e02c411b828e9e6f07dc9e552bda6be0c7445d88b30c0a4af2799c4551e65563645a857f2b1a214282bc8b50c0a415abdfd3072f7d4ec60f89000a5c70c9c971501f9172407c75a517fa056369e73590d7006a540ab6dc3d7227d5bfe44096fea03f3eec80f5273916600fc18e9273028a4472b12d18b11761e94b1255bf8d0a56fa928c62724a147c6382859723e2129c3b34f859f0a5b6a6b4c26922e23f7c99c85b8a4a30f8c3c99250aec32b3c865969aaa8f5ff4b974df7960e5ff2b1dc1a52e9556f6192832d118d468e0fb91a2a7f31e4c9fc4f738ef23dca879c70521e53e567ca88bd10fe05f40c095bd11761e94b1d8fb10c3222d444b85f928961d24a904e339bba0f2c71986a51bee156ab1dc8b52c7640449af80b11162029c7ca88bd2a8e1de4bb04d659aca35a488e5761a52a5bc2b65d6cb1dfd564eac995f6a95b52b4459563b9f623e5445e887f117658ec84d85030d6a56d2b1dd63b016a551c05488b11cea225c3bc8f6524965ef445a563b912e58ec7ba918b1f2a22ecbb0935f06221a2c6d38e771b0a0b5c8bf886511695d8644b963b1eea462c7ca88bb2ec21a2c6d38e771b0a0b5c18493b122fd5d86bb0889723163e5445e88bb015a40a443f981711695d8645897611e6e58ec0519029219e225caa38f7511765124ba7858711695d86bb085f911695d863bc8f95117a551cbb096f1116945fe45d9449117a05f4aa3917f0a5255e4bb98779078a21fc42a91550bba384c90a5773813222c49d59773272545fe7a7917eae9f3bdc382965a9e6f225c8c58f95117a177443f8f36ac7758ec99c918b06a222ec44b9817116958ee7ca88bb2c763ec4ba788bd20c2601445c94512bed5d3e7d8879311613e5644b8f9511765d3c3d2963b03ba5af46a481fd288a557cb3a8f952d7a35246ba8e77241935d67ca88bb2e9e58ec7d890610f4a07746a490d71aea4ce41b89817116959d6458944f26720dc4b3a520d83fa4834a224d49865e0c32b5ec32f1f2a1a2c1864f959f2a22c43c98fb0ae9f5d3c34596bd1c4a22d42fc85870c325482ba7c32f2d7a0c32b39d673117556e633188212b715fb63d2944aa37f065c18f914ca37b46f48df94d317e157f61b895fca827504c4584e87916a3a1c5248ef126465fb445892490c3e5d3c6a48359157a22cc9f28acf233e35745708ae325f211342ba93f723fe49ac7f985272e3614e4ae285270a5222c430f91630bd205bc0b385270a5222c430f93bb21ae) (ReplayFast.packedGroup 6 0x48ae28193daa10b22ec4369085242a48aa803c8b9082e1de445d90072dc2386c90a4ffda0de49aa803c8bb11725a2420b90071ff936363c5876f0ec94b462268de325a1479661a91e529a63102bcfcc35239247146208f6f183e5a42a69d1bd29a65e7aa56c8b3240252b46c694c71e6a364c0bc566985a659a2b1fcf232c7e39c27dfcbe5213e5a927adcbe522563d6aa7fc08104ea519a720ce4129fd5d1679486bd20c25d12b42c4d326f15646aaf9590ab47102c9c5542d97b62fb4a165743845a0accaf95135917222cc01f9134abf34cbcafc4f699bba377c8124f5ba13e5f02a70c6ef29c23bdaa12c87f302d38e6186963123163f0a901d717241639b296acfe92b893c0e1ed9344a15f42bca725643917230847b79642a20b1ddc8824fe79fce45926a7d3931a9e3c0a9a6ccc3198a538c9e787ff26994fce1188f3528cd3c2e2e58f0aa06f3eec89c4d4b9f2a47e27a4c3310299511e7d891f8a08f0d9c1ae4ea79ce23a9c9164e838bea18442e38e82aabb4d7cbca53b5a74248b275cd15b1c8a3ae287ad34d21e9586e9b78e52af0b1b9cbc251f1912e3d3c3b155cf90fa573a903d02923de481a803c8bb0f5248caaf3c6450f9d53062c385550bf2116c44b854b0be554ce45e96c71f864d7c93752438ef2225c7b98f6524855e0ebc193eea2e722ec738886529ed40ceb498c289bcf377c6f3532395ae4c8a76ec7bf0f826042ba8cfc32cba104493b52d19bca4b42a0cd33b2595416e95c905a9d9741843c9931cab8b3d3c43297b2a2c7161c44b9718a0b7416c7385427ae4a5e7a6f8c45b112e3cb27d7c8bb0c923ebab48cbd92d215c46b8897829beb37d46f8910cad23370cb48542b9c3650aa93ac86524ea0c3abf2d33b245d35960fb829323f542561649094a0df133483755e389e2578ac06d18b2ca53b7e277915aaa033c6cb2958178f4a605aadfd70b19a63b6a6afcd5f28293c5e2d58f1711793636a568d8c9e2f16b495c86572b6948ee6ef8de31bcf379c93550db916a21b4772907321b645928f4c67d23d13cb637d93c2aa5f1bd4431952ea33b2b3c784919d1e5945e67849178a1f71bbc42c5179959e292451a93dd233a45e2a28d45121f53aeea5b8b092ff944a619c830ca8832f64a205221a44222d27bbc263122609a2ae1c8b1035a570aa4fc44f293d4c6e98d88b09ae73a446b995551eed4f0e3bc93c2a1072f6c8415753916a42e4aa485f92ea5376e82293da9bb342e4b5a56c1ad8242e26eacdd50c7e22ea6eacdd51bb2376c8c251d9aaa232ec8ec4fa190fe3e82a58c8bd10fe35d2affc2332bfd536e8c587a529b64242939ceff2e1e535cb93528b86f65aaa880d16722024a2cb2c51e98c7e47a275bc7812d8545e64588a4922f23cb2a05ccc30ffe3312857cc35215d5a368cc94d32d195d8677d97611579580e0ee837d057a580a784cacf1e115a46be0969129a7534c5f64ed39162013c76955f1aa9217dc7e94f83a11a187c7ac4fc586ea08fc13355d3889e1de4ae954d98ef25362796d7112752428aba7c4f11175562e29395daad1f47bc7fc4ebf916203a475f51e7a3ce22f277dcefb2e565a3cac592c09e3f22dc05881ad1eb14fbe45a90b52c0150d6a1a93eea1b7552486d545991761914a2c51119e0a507cb875323ae564edc7784d91ae463644a2a4f2b9ba25924795535d8c0a4d72ad5d0610f1a57f2768c0531da13a3e74792b8a97319243b986aea7ef1e349fb4fc78c3216e2734c8b5082e21b4b6f4e639c9a0b84b184e65879e1de4354553b866254ea733c8931cce39947318e691f8e5fb2778cef12e565a3cac597c49e135d7456b968f2ec22af4be25629ac5222e298ad0a32e22432c55e56298c9221b4b149688a36346c498a50dda32e4e4c8db94b721b9477e8ef88b8adef172cb7b518faeba463ab48cc092d215e7e604979ead1b3024b4651bd980e5e7aaa7d54f2379370eaa78bf2a807500c8de5441a8062fcab7ecb3d2df93a967528b14af7f3a9458b51af9d4a46ba8e8d1d116294e4e8e88b16a32f47448d753cda79a465a77fd3cd1dfd428e9e68b129df73bec85151ab9df646aa778cef1214535c66b893929ad358f46b4562fac5e39b2af5c8972bd551162c194449a8f351cbdf56e7adda5b9a6e2cdc52881590623096409b7f36fc6e157f7a9f65fda834d02920d15b86b7088b8a4a3113c928542183fa50826bacd751179588e6ec9622a297452c45b50f388c643ca9e9d3d3116d491611692449f733ee445e56ab83625aaa882c86b22094f9e11f93e6af335e6445d52419ba64902c01d803116d45f637b917ca1e342347ef80d121e146fe15091beab0b1a04ac2544d8d061be4a2653c38cfe4f0ab8dc7a52f0d39860fb941aaf7b4afcbde8a491de2398445891ab23a25c6c5838b15296e46e4b978f09169252e4ad59322a62b46dc98a4e61af7a292477888b11cc20f8c3c991112f7a22c473087930cfe0f8c051809f1e3e1a6cba78f29213622f4a929090a2234444ad588970c3e11a479688b31f8a3f7cb918f83063a225c84d8821117a57c40fc81f528160c54a9293071d6d3e0ebb4974f1f063cdc93994b111793c7e053954b0cfe52d44b68f829cc35ef45248ef1235647440f88e611e3e2c5c8948f9516923aecb978b072ff944a6bde8a491de222c489497bd03e2)) (q (ReplayFast.packedGroup 6 0x4b6477286d51e51570e45e95332b85534695f845b0bf20dd40b38ffd1176530416b918b0ef25344bf9923710ca401c90a91c322b613bc7388e811dbe22cc95f83391f2a53fc18891fd21ae50dc80c83d11ae53b7e3c9867f1dbe3ca26afc67f0ef21d946af94911e6949f645e8ffd23165304459845b117648dcbf9921524ee57a493e86952fe13b7e45d92151dbe3c8a88bc8bb242a49dc8ad91c312ae445c94091729dcb3b942e685c7117a559c747978f2d8d4fa645888b31afa4fa41e88d811b564462a99c7791176462c18595330cfe546c73855c38ef222ecae1867f2a362084b1f55c38ef20b5416b88b129da06b48c595c31da2014c042906921ae4d5cb1896851d4d3ff645d8ffd112e367c7b3909524823d9c19888bb10ca161c7f48e651ffa13c42fb92bf101a19fc8c1889708d253749fc94c6a307460c6b193612b82173c45c83712ce2225c45881ad242e45ac75f8e6f224a3dd4ac1947124ad490645d94c108b63ff492092d49ecf22ec45e94c11ffa4b5422d9240b05715dcc154fe99fd20cc473288bb1ffa19fc848886508b613c440683cf1ece1de492192a10f5e3fac7538e2922b53fa645e88bb0f4a225c4328ffd1fd2515c33f92709ccb399445c94331ff9399673281f7255a4afcaa080a71cca07dca0d88b108d2575c83088bb1ffa3acca6d8e4d1d564f8443284f10bee22f4a60918324d24b142f190e8aa8322ec7fe85872a82543c45c55419cca07dc95f88bb1ffa0a4c116845b23f622c43c983e32a824d34a6d886509e217dc7de8e4d24ea4f849ec926d1f9a49e41e494a8a69b4ab445e4e659ffa22ec7328331269a21942c3880d0ef2586a732cffd117a22ec40687a527c221949ec88bb1ffa2034432858709e217dc82d86cb0cfe39927fecffd117a0cc4848923cb00b4d7c18a56f18b0e511e2fc95209f6322e43779688a47b22ec7fe88bd10ca161c33f877906620c549af961ba442586a92fc87f24be4cec7ff4ffda57e22cc22d867f1ffa48f484787931f62511c95f816502c637aaa23d4472de13ec67fe88b3247a19fc44b908f0f264afc22d88bb10ca161c7d887a5300a22e4a1294c11e52186c9a0831d1d9a1adc32b92f51cc21d9443f97591c02380c74193530daa357482a8f9b1f7a17e43be926d21624254b29905f1fde3a440fa8d630a0a3ab48c694871d8548f644b85871ffa22cc22d88bb247a5a1c38287032c0e605c2fa965aade34e3496896f11bce5f92b03d607257e352c0b281632d6d48f6b03867f257e53040b38d4b0f2648f49c694470d8a4b449354d4bac0e4afc22d8d4b1c2e5fccb7856078b0e19fc6ae887f2c0e0c54bc9858710fe581c95f88bb08b60c5418c830d0cfe4e54a60887f23e222ec44b9425257e05bc0b696b6a72b225cc0288b91f365094a608d5d1bce2194bd9861b0f4a3e5470b921f1ffe5fcc0ca97c71f8250840c781af03463a5c9ca873d21de505c97a8fdf1bf2519c3558349206d4e5645c81af03463a5c3b28dfd20c23eec89c834906be4e54bdb92f3273e0834bcb90f0af274d7cbc98ffe9d8744eca804ffd91664afc4588ffd1d8655ac04c91f902ca058ca80556b9176225ca1292bf11663ff4761908f063a3b3445880891176161c44b967d0cfe116ca6081672ad639041ae8dbb21be02240d680b102fa522ca5688b8a1bf437cb1d9829032e09bc9e290909d8722ec2c388972cfa22c433f92bf08b63b0cb1a96871e76557c45c9245218a4184a0a50c5916206b40448099218a47e494594eb219a099c13080eb260e09cc8138da3061d3b0e45880891176161c44b967d0f4a21942fc877927d2546c803959104ce09dc761926b082259727fec8970b0e22c445988bb257e5094c02887f11723e6c7fe831d2baa3ff42fc88b3211e5eac18e88971176161cc0288b910fe3e6ca6087a510ca19fc22d91050ef2594c1048205040e5be41e596d726f24df480d9201305957560ca97c7069a44d27fec8bb300a22e47b788652f661c0c3828c21257e225ca1294c1157a3bf45258ef1272652dc3d28587232e46dc45888b30cfe405c22d8ca1186a2f448dd8ffd01320654be395d502da05bc7438d4f18be5adcaa78f5b17b23f74620973d19a6471462b932f239a541ca72947d194a475465e8ccb210e3f94780970b1db6331c65b8cb12aba3f0c30c93df0a063eb493392df07824ae27fec8bb298219fc22d87791ffa546cb7cc5f90f4a21942c39221302a5be4ba84ffd91761e9443292bf1f2a385cae1921f25423ff2803c8b9200e38c29a9c04d26a5367e2fb85871b3e495a871d0e328fd47c62bc87930c364e34bac86c51e514a2e19b928aaa77011ca9d54938e0a225cb249270a18f0ddc863527188b6161c38287031e9e49c42aa85252925490e2fb85870ef2490c8f8855524813d1e4588ed1010a3d1a942c0851da1548630c9520adf34cecb1f562da6be5702979d2b725e54d36345830c9d87195c3628ec2a0fb4ae483e58178cfe1e4c7de91050f4a219444b85872d0e605c7978f7b1e520f7c7a784e922b61fbc3e887d51fe53b1ea71940b1d8e4d32be1cbd117ca427cbe157938f264e32b03d09b0672581aae0c7732b8155862e79058af1f3ca440b900a9b272f64b9e5105911e44127e0c31b1f81531e45d880d0a4614949c556e190ca4e2a883cfcf220d) (ReplayFast.packedGroup 6 0x3cae61e9777186954fe313953eaf1b4dc445b8df5116656c40ca917f1fa556c68b68f2126e222dc3c9938d1bea22cc0ca93d311761e94432955d24ee21fc2bf95b121125e343ef87db1e5545b645e916d0d163fe28b6d3711bea22cc45b92bb117222f48b683311f8215fc1b882311e425cfc9b888b7117a05b4790816f2d1e3f52b9fd4a52e7e3abcb4c919b211a06bc051809f2a964b7445d91f70f265574b168fe7117a0dc40a3930a9fcf39ac6a6918d2aae456c7f39096a66340ac774516d86b20b4c1689740abe31e4c227936ca3c3475c8f04df5a6e23c846fa93d51baa3fdca96578d90fe108c87985cb2f1a39b2860d64b1996421c8e394e7239a3294aa88cb72181540e05181ff2a0536c63c78db0a1cb0d0c8725073880e41ca972c5cb243a4b94a9b55e7a79a58026facdf510ce1bbcaf388bd26e222dc19882c921225e54956935f0d1615fc3b994b51d5e57c48b693312b8137d645e82c91be943960d790e49beb22ec45e8df5067e4354345830ca1ab37d486a857f117a0dc481a8505067e42649b888b710ca22e411895e71e42466ca10880d294a0d8484681af03463c2c80e87932c594076278901d1d56425e7dd90969beb22f49b888b710ca22e411895e706e23c843c9833123365e548488ff9294a0d84345908d035e068c2bf8df526e24f542bf88b72bce52940d181af211a22f47fc868b2f2a4d7c45c823106e2466c1b08f210f262194278884310763914bcc8eab25524a5c7dd90972ee937d66fa8849107e58b49cd80a704025cfc7e9905d25ce418c74894751b7236cc74b909322623b8c1915475917a51d4bd297d507be10a48f64df5a6e215fc45b95e7294a068c0d788bd1ff21a2cbca935f117208c41b8919b06be0d84790879310ca13c472297991d563eec6fa82f9201e3a5c9cf910b2262517c74891229beb4dc445b94a5211a4f5445e833106e23c84bba92dd25c23f4a891c5cb2cdd4b7645e92dd2246044481555e7a6e222dc45e816f02da5a3c7ea8f20ac5b212442187af0f5a4e1c3b05775a8ea14147858f231ce20f64bd254979dfa5d7455d92bb149143d621190f49fcf172c7f3517f82da05bc94382d522fd425e84b945e9db34b64a624ee39dc63b62a80c8b702de05b4a808f1b2c3200fc16a949702925dd29eac8b702ce4f528f9c8b702da5292790d37111624aec4598f212afe4dc445b88b1013206b479092bb116622f443392cf21ee15fc0b7954921764b848f9962d2f2946f684f91bca0ef427c8cc4f21a6e222c445b81ad01323c84967816f06b24a1c458907711764dc445b8099259e06b49dd90f72a924aec45984f120ba554c2e385cd0f4a219445984f11d16203433f90632bce0f346fa982b2219579e90a95e7257141de45d88bd06624dc445b88b101324b3c1ac835506b606b40b793bb21ee066479088b9257622cc82e85cf20ee4e4475f92db22d639bc892810d03b6438c8905077a6e222dc45881ad013243dcaa492bb11664b3c9dd90771d2241742e484f12aa62194198834d06b20d6c0b7878d2f2a47cc186935f0d16418ca1f83cd1e8a24b4aa492e11c2a4b2a96dc2bf25b5388661088b929ce38846248c4b2642464c14191112fc55cae8e6972aa6e337c47fe4dbfa3b636fa8c7c219042651ba9dbcef1276e463ab95d2d72e553cee5f2909f23815cae8e9950723b6592c6dfce89199656226e2d1cd2a0e47568e9964b23b6332c7809589a10e469a8d0d1a118aa5622776cc531dd95546aa891d4ae8b554465e547da8fa4752c09cc4318b1472662091c8a36b310462c5197a32e46d28d7d1af236946de8cb91b6a3b733ec8ed51a999f646a28d3ccfb234d4d869b090b930254c069809744a40f0b5c90353b5a76a22ea702ce051165431e19690c6afaf0cd4beb55e38c0a578a94fc455253d3ade75b88b8add35ba445b4f2b9ba63caa7d0cfa11179511630f94449a8f02a46a34dcb9b9637126e0cdc11b7d45e68bc88b0a79b428c9e650f38b1643ca851cefb21454bbe99892eea31f463cb95529da53a4dfa84bd10b201d364e5e88d92a5ff4bfc96551f3866247cc84b9090adcb1de4729521181a2292abb5d76b2e1d5d6e2749164a8870f6425c9442a8c31dd4a30568587965a127fec5f908b63ff4bad85871176225c90887050e06492cac292df0a9e17ca723c6b91c8e5b92badd75b1172161c45e8ffd1e7642742c3975b117222ec43386ef08b617e49b884170eea38c432396d72042386c73884ef0b3d5d6e45d975b1ffa462c43288bd112e375ca499456aeb75d6c45e8897284a22eabadcffd11760d5c1a588b3257e5d6c0ca95eb23f20c7489a51f98b0e4afc7fe82d505ae40ac1ac91f9117a5f1c458861b268222ec43297b30e0a357443f8195031e53041ab834b08b6462c8828f291b4e4b4c74a8073225a497488b8fdf21e257147f687950f160f0490d8e01100a50fa794c7930cfe3ca43628f2325ea58d46ae575b917a5d6ca6888bb10ca5d6c22d927d0b0e22f430d93411aba3ff445d8865231654ccbf987791ffe4854b18915b0d1613a4ae283c530495d6e7fe88bb10ca22f4bd987050bf2225c95f94c106b20b5416b835706a222cc22d8587231622c40d694ed2eb65d4c9b795c3063a3d1c9a98e6b29025eac0428e911ae2530cac39649231a4fa43b8877d0e7a))) (q (q (ReplayFast.packedGroup 6 0x22f48b192e31d2e48c2ae3c8bb1c7222d445c95c7116e4cf40fe823726ba3f2c45e96a925c637bc3bc96dd2fe64e747d98ebd2e314e761588375208e372414896832f6e4e747ba81d9010e02dca2494fb205239dc7f3841121e612dcbe6504786ea0ac445b96a910ca4cf4823914d06960b5c16a8dc704e653ecb9a97b71f163dd47ef808702ea51248148f4d1ce6456cacd84e9253e39b275ec5891d79571e0fe82370bf2116c968861f288a161cb0295c7281e4cf47ca90010a5222cc3bc88bd25c64a547ff88bb1fce2024402886506a250bc15894c91e9e0a4414a97ed1cce387c4388dcd2eae5cd420597fea29b231c813914c9c3f387cba588c6a51b566c773904ea08f4cf40fe8237208e409c94688c7229b0a540cb914ca75b0b249d69047204d5b2694a96c8a08f0d7c8234e399c7222c4b3288b503fa15fc95f80b10ef23f2caaa88bd117621943d2887f10b21d643ab930b294649ee1e592a124f63d0aa51c8bb117a3ffca51909b2c614c2e2e5904520ea5b5271cc8b50c4e599422797f30afe3c2c0fe8fcb1fce22f445d918b10fe485471c4fe783fa3f2c726962d9ffe22f2a9dd3b53001452e45b861922954d769ae88b29c735d64abd8e389f1f102c7c7540d87a24de28eed1dd28195e9e7b797a6a207207c8815333917a405c658964b1996471ca7391cd2aa24ccab58c8bd0fea5ac28d2d33b26893ade45c86ef1d6d604e6148c3d30265e2474c91931dda4692961d24b258545e633f9824a76f22c49ee8a49146a2c449db9178addf19fc1468e4d2dc94cce7ed8ca5117a32c480b93329f233e447c496eea59b22dca7692cc9aa7354ca9d52ddadae3c728decbdb285a46f2b47c2af2f6d59de2278f2ca15b42b478256bba11a5aea6a6c4b92e915df638295e4b0370f64c0d52f985564be2afccd932bf232da75ec78f0df65ea28d0d1a11d7a307c7b78eeca15b3f4477f50c1987a4302942c8b1035a02a494252c38b1e18649614dd1a3a246da6e9cdd31ba2116485654f388b253ca97cc291051d53ce22a8f249e7f164479f4f2b946a3caa8eccacf146a22cc55e92c1275146968d291d8a37b46f4a7953a9ae1e4ea497c4f2b916229249ee96caa1bb093475a578d8362431a88fc2b32c3944dea168c28a9e730d48f291c91b8960664588e7130321094aa694f31f2d3e7e3c083cb2a363f5c34593c8a49f0f849275031994a40c48f19017198d4f4665297452272476c78093d1234d46567e89194a56f16dc7934f339dae3ccc8d94fa58c9220347d252f9946a4be4b8758278f2619fcc134d65845a3592939c95726c54be697c8eff24e6379483851f3a04e56f418a56b7917a1e9441088b10c4e21fcb6250e5a4a2292a6dfd5511b7d44e6a3e91d7202e32ca6dad4951b693f4e9e483192e6d56c645e8cb3291e4752818ccb323c14da68388efea40f12dcb2c5497917a197445e8f2522db22f44108fa0ae474944bb44d5f8ef25736ae68d5e9c3b0f6c70e5761a3565d82a9bcc2111723ceca9b54bba92a5b9a7fcc70322f5497e3d290faaa6f3d6c7ee972aa94b3a94a5b5589996e3a246669588a2ff38fc77854b59c7e5f12b95cc351ede5caabcace3f2eb94e3645c807704ea44c297fc79725fd43ee433857f10fe43ea83bd12b20ed4b965f28bd12c56364c6fa550387b64c02998d1a71e014f56aa490589e4314148444df597b25e7c8f28dc4ae574714b9552bb987a5e9cbc491cf23a9540633f950123164aec9b888b71bea22cc79093d505920b5416b9331117a22ec8158e73006a540c43692e50f26480c9c6921524654b9645b92e527763aba9e9cd8d25b14cc616a82d72661540633f93711bea540445988b7032a4f4c95d8f210afe5e543b994b522fe4044a5288bb26be42347c0921d1ffd52d695d93711bea22cc37788b7032a4f4c2bf87732f2a3c843c994b5271a54dc92f5795a6e237d445988b7032a4f4c2bf92bb10ce1bbca808f21117a5e547fc935f24ca22ec32487731bfa52ec8b7929d1076108c2e594c4aa0322dca8088b2a6634cc445b57db8f26113cbed52bb8cfe4aeaa80d5012e4652940a09090a5774aec8c5916d117208c49b888b71bea22cc0ca8f2127aa0b2416a82d7196222ec650975520565d04a9b90171dd24eec0b7917f243a1e4ca4b938d18be0a5c932920726d20524b189030a57745b445c823126e222dc6fa88b3032a4aec79093d32b623f4c04f954b10fe15fc6f7913921ca22ec432921f2d6e45fc8088fc123e65a641ae8319211a0d7c95b9759055a36c4bdb8fdf1f3d44e66fa88b326e222dcad8916d1bde3f4c04f88b9046206541b6836506aa0d24a52969911762194b5b90111f82385c18c91391d2e4e7c7dd91372aae02e48c6911f027e44ea7e9d371116e56c46fa88b3032a45fc7e955b1a6e237d445988b7032a4f4cad88cb122da3c84bc680a718be1e4c9c6857f1176328480b9497294a423492fd21d24bd525e6698c2126e22d24a4b8df5157a22cc95d8a491de24e4c45b819527a652dcb9790dd1e763f748b688b91ede3c8474395011eb6364c8e38c291e564734bd391d32ef95e369b88df5116622dc0ca93d322da3c847e995370f264eec90e938d24bd56c69b888b722da0dc4ad8833f03ba5e3445d88651a9a027c9094d4d91761e940888d4d2cee0bcab9fc2112265) (ReplayFast.packedGroup 6 0x5baebc190cb2dd62af4af35677916a59dc33f96230bf2161ca9056239176588c45e8821116a59dc7ea88b12ab2552433f87792a3637627a9c8491ba63c926ecc8bd0f4a21942bf887f1bb138e633f87792a365ac485c96b526765b92b11c8b52c4659dc71c867f0ef23d4c1b88b49116e3f5452588b118be22d451a91ab2ab22c1caa48197032247447a882312886466c45d8ca123ee4c4c9418acf2ec2551c61a8f6f213e2f945a48bd1146a46ac5838dd11df24704b159199238a19fc3bc951b23ee08c41648371216a15fc85c96e5279e2034c028cd3157a4abc192832d2b7a3084a028e97055e5f0c9e691712d9a518cb0082e52e4e2c746c98cb32d4a477ab11d35d11754a0e33f955d0afe42e4b724f51a9e222eab3bd6771ea222cc22d92829ea322d4b3b8f51117656142c385f910ca13bcb114f519ea237c4b3b5623ac4660c27c4d1e92b0a562c7c493ff1c0d3d4645a96771ea222ec45a967706e252f4a7885870c3248848cd83610bf24b44159967f08b65814b1d978d25f14b46ac5982711613d4645e8dd5117622f4a5e88651f5a1e947038f510bf222f422d840b2cb21e9443288210b0e4b448168fbd097212ec25e864522ae3ffc963884110125c127a8c8b11ea20dd49cc94b09ea33d447049456acef59dc45e88b5247619fcb3b88bd116a38e47969779116222ec6ea963f082212dc94695492aaa43e4aa6908d2cd958fe45883e32c7e22f2946d65908964a32b1fc8212ee658fc39f951aacef22d4b3b935d117559de11f8f2d2ef222c4b3b8de31bbe0dcc45a82c9233647dc45d84ef2bca3b244248e4d1af2212c45d981d1d7155c651a8c2918563084bf18fa51e0a2af477f56779e5a5de445896770cfe08fc71c8f2d2ef222c41f18373116e22d4164919b2d5255c4a21836122f2104425b92ff2a9a5964aa490f9211a06ac8788e0d20c23f1413791f2a5ff3cb4bbc88b5116212dc20895552dba5962b71c8b107c61e5cb7188bb23d24bfc7a28de1079612e4c0d853d0a8e150c8c39050adc737746f29818a2f30b24bbc88b11e464c2c3c994ccaae353c445d530b9d923ea2796c8b50afe3cb445e930b26824234ab88f58a6173cb445e887f0a06208445a857f11761e9498594a107961de48bc504f884e172ca624f2d916a15fc45d9815116a22ec45b935d10ca15fc79688b5117653c4b6a857f1c720f8c82796e306e232cc4108f9910fe3f7c802867f26015b8e66988b5117653c411b935d059238e45f28b4917a228d48d596e32ec24e4ca5b972f2c5630d41b8919b160e0d7c1b08b112f9e2f646c991e520a622dc05882b31eb2366c06881b104ce09bc8f950538cfe4f7445a90531c72427c5f28b4917a22c7451a91ab116a42d48cb8ef923825b8cbb09393296e5cbcb159199117653c47b791c51942473c5838b112f9e2f646c994d310ca2b3c2bf8a491e565aec78297e32d16592c8eb8c2b187a427c5e88a35157a4abc610919330263bb48cf93189e5b22c405895591eb255546cd8197036242e479192f90cfe21942bf8f2d28da52ac22c9360a5f319fc05894f1046e0b241b882b323360d7c8f98dcf04de4be4bdb946b0ef251247ef8085304a4a7c8f783c52669510e1af83632335413e1f1857f11023ecc3cb91e9254a3cfc9de904f28863d12829c8bb10ca13c4ac1880d2dbe414cad152af8dde094c957980730095b8e45a96e31162189c45d9313218222ec43296e3262622c4313857f2b025ce4b5d8f231ca660443c289250efe191431f92c9205a606c2b7853f0a8a15c492695db264e3972860c8bd296237542818ff70cae558c81683cb303614fc92695db1cd95e9ebd39507186a3dbc8604e9b8afe21fc74d9340a62715fcc0a88baad8733347ed56bba1725524aaa96bb21f153c645c84171d6d54d6a7681ad1eb14cb661a8f6f265938e645a8e392a6a22ec92f94f11f9622f2a9ac8b51c721bbc3c084172a6a22ec37796c324be546411888bd04ee4c4aa6bca6114be535c26697269c7322ec71c88b92b4222d495f935d2cfa5b7485494791faa22c2aabc77921e612dc7f6937909d21a4c3479556a0fb140c313907ca8f30dd411881a928f25dfcaac80ad01525f5c13782732a3e389a854c7791eca219437d8dd32152566c800943b117959f695f96dd0ef2161c7ca967d2c821de437d8ed6ac8308c4b2088b12c160af40d4941d117a577498e850310fe41bcb428215294559062c385f90ef23d94b20965aab4322ec33f88b510ca15fc3bc95a1117a1e9443f923b10b258b4aa684592aaa3d3c85c8ee708ee6092b16d5a1117a1e9445a8e392c5a21942bf87790eca51ec458862722de36343ca915f27bd51ee45e887f2cca22d4432857f2ab2552485c927b27b5568645a8e3929e2599445c82312c5a22dc9ae88650afe0cbc164837103ba601418a981506360c64ad0954d089e48346cd88b103623a5ca3d55a18afe1de43b2876325424184420884926fe57dc2e595a0a9e3219437d94ab29e2374c8f6516f8afe1de422797f322de2104a038fff1f86569cbac5407a80e3c84a9d55a7ab4e49e2b16ce390ef222d42fc845b0af23d94bc8952124961a2c2058f8f1fe24004b6b86932c5938e671c95c7116258dc45d88b908b622d42fc95c7116238e40fe823726ba581499e8f95219e4be4b1d8295275a)) (q (ReplayFast.packedGroup 6 0x5564aa490b9160e60549e791d126fe334ca5b8809101a2014b978abd201258ac77f93cd23325bf497255958afe546c432954921726054c129345078a1eec8f6840b2b0d3e8e3bc867f2a362194aa6845908aa55548f6857f2172605473898251f4611dc7738e6cad9722ec7d896cb2b2a462c3d288bd2c060cbc71288b1061a1a2c3c995d2ab2b22ec72f88652b2a5e1c45e4f659176219493b87791176219420896a1092e3d9431f84cb099222344489106ab2b565445d96cb1f62580c7ea88b0ab2b22ec9ae96cb116e5654b548fb12dd207f445897f3294659360fe92e3045a0ac40ee837d065e4f24b1e9389063606acb265595916e55342279594ad97397c45d971b117a0cbc2bf88652d96462c7128e17061a1a2c7cb95592a92605485c96e4ad97397c45d971b117a22dcb65832f19a62d245e88b1d146a46ac85a91971df2556cbb09393296e5cbca018acf03ba32cc2bf935d1f621de44328ca11e4e4ce49dc82bd2ab25aacafb954903223f7c03f9389160e605485c929f1dea5c9c62f8b112f9e2f646e1968d1bea5ee4782970f296a19fca8d8f5d15793e5e7ea88b0a29322ec3d78cc5279e1ee43db8ff11c9e4e2a9dcc8bb10ca15fc79393392e3622f445897f31faa22c4313832f03ba22ec7d8877910ca0ac40fe822d27724524b1883e31fbe3e5c870874f26fd5b2e72f88bb08b211548f68cd3186a3ec47b78b4917a22c7451a91ab216a465c77c955b2ec24e4ca5b972f2806113c525935d2a9a3d6445882bd2e3622f40ee88650afe3c9c99c95f7018a297c8ce97cf17b2370cb4691c500fe22dc0d881a519663284aaa8b0721725b2c77a8f052f4247949c48c5f1b89556e72f88bb2e3622f42bf935d1f62219445b955b250e462cb12901103f635fc0d68fd5116135fe87c812f247e54d46bf52879cbe22ec4328fb12e3622f42bf88b726ba4d24aad8f27267221d443d928711761de484681ad0286051c9ba88b1224e5fcc9d093b522b64d7c404880d100a50dc9bb940ca50f3d646bf80a9015a4e9ca928111250d35fe7ea88b0a693113c9a4920ca78747a437d93c308b21154acd8d7ead431de4208965f2d42566a988d80526893b061198ec0ae372194b8d555bad32077445b8e25056207f48c5955b26224f247938f5906364ce40d79734a71308b49c481fd04e609bc81393c89a9b35344585127917a077419f9126a94722f443f850329464dee6f2907d8afe41f28a4c57f082212dc21185cb2552452413b937aa6eb22c4785855326e95b063bc83cb2d8249eab3bc3c50d51397e72f88972ced597e6ee8de52cbd38d63ae87512ee5397eb3b88b51cbe210c4238835117613bc8ad8e351c5e24bc8b24e5f916a397c9ae88ba9cbf397cb3b8845267a567499e88b51176397cb3b8843106a58dc4588fb31f964aac45e82c92dc64ef4c0f84e92ce63914347868d205a1d7c9bc559d8ef25b74ace4fcb9cbe59dcb1b88b1267a22d445d883b10863f2cb19902d0ef21e3c3af97f32c425b242529818a67b22d445d94f11cbe59dc45b96a910760dd4118933d0ef25b747ea867f2ba222c4830977f03525eb4aac808928c602b40cb95f704de09cc8148f752d3a431c8f9569d917a140cb4e533d916a22ec72f96772c6e4cf4985928d2a9a19fc45896771076210c45d88bd1042410c81688b5108e20d4b1f84112202552487c908d2cd94a3672f96772c6e22c445a933d11764c2c41d8843117a2084821902d1baa555494684112ed14c2e72f96772c6e22c41f188b529e2211c41a82c926165534b77823106ea466c1b09443059258dc45888b72d5237746f28411096e5974aa490f9211a06ac8788e0d23e641841378fc4a61708c41ba919b06c2510c164963711620f8c45b96a91eb206ac98591f31b9e0aa433f97350f263e4a99ed637116222eca78823106ea22dcb54883b10864cf40fe82b11f964b8c4468891089e1d4445e90471b925a0cbdb94651fbe608272fc8b52626397ab60cf8f1fd93d763bc83cf1eba52ea72fc67f1cbe22ecb609677108e20d4aac9549217248acb3b88352d82211c45b95592a9242e472f88b5117620ec42187792956223444896bf1eb2423491683cb24f6116495389571c2e1ab416494ef27be22f2916c8bb245a39c470b82c92c6548aebee96e505924cec9fb52a78d521a9ca77863f254d5afe45d954d015a02a4b5f4e5f8cfe59dcb6088b511761de44218847106a546c72f88b30c0a5e64278864520b5397e45b8779108e20d4aac9549032e064485c94f1046220ec423951b1ca6397c402922b0592510cc02832d064a56f474b8e85055e45dc4488fdf1db148ae91588bcad7f49ec8148e1724595b0645a9677108a22c4b4b883b1086211c41a96c12d7e22ec3bc844f1fda4a54274915b117639c490a8e45117a0b24c0f56bf91623f543bc96bea3c732948f190312d855afe45a88b12d7e113c94a56bf916a59dc41a8847107622c4b608843108a22ecb5f83c530495afe7389697245a5afc7e581fd117a528c9c78f38ad7f22ec9238e6d09d2456c3f996bf117a0b2499d56c1a5524234b6052078822481a916c8bb245a39c43228e489bfb37f494e536b917a22c43c7844f29564dac75883dd24454dae45e88b10f1e113c3bc86271d6222149b596330a9244bcb645535aa6a22daaf1d3372bc5) (ReplayFast.packedGroup 6 0xc3c19a915106363dd4aba88b5089e5fcc83e557591620af4a3596cd2f2255d4a27826104de09cc74b94c5260a547c6e585cf2225574680088bca8bb22f40ee93a71aee57da925d24b116a5b2c9dd88bb10ca4afc9ae945d2ba257ec843816302ca542ca8688bcaba3517445a88bb257e22e498e945d057a22d445d92bf10ca22e4b6593bb2e3622f40ee95d12a9a116422a91ed1e4e4ce4afb8d77274e4d5aae8c8b51176492cb8d88bd065e4afca2e886511725b2c9dd95d126723c9c8c5830d0d164a84a238b48a54322d445d935d24964afcb6593bb10ca22e4a2e971b2ba24ce4793918b1c2e1de445e832f061a1a2c950836906ee2f4458e8a35235642d48cb8c21194230d47b78fd5233a292c45a971b117a07741978cb3163a28d48d590b5232e334c43287792d964eec5e8928f035a014c9428b491df25f4c34581ff21ae362473b8d87160e605470b83151eaa44249d28f4923a2366499c95cb296e42947938eff279a5cbc3d696fd1e0a500c5ec96912f723f74614978b254259ec95d519daec24e4c75d91bb149632cc6698c5f2e5e500c7ee91c52f3a0c6c18c9405233a4524be793b8aa171e94a85550da1ae0cbc9e490b72a1a5494a76804f1fc604c4a4e5087ad964eec45a88650ef252ac4408f27209e462c3d787ad23da5e2c7f69086a63b0af445a88650ef25b2c9dd890102c60594b01808921ae22f43d28f27267257dc0ec930729da013c98e844f1da54d5e0ee832f057a1de41869525009e52749ab867f2a894ee66e29691293d574645e81dd057a57dc6bb93a7065e1de4b8f830d05965494a76804f293a19fcae886b327714e9e0ff93a6a7734d5c8c857d380a6077419782bd0ef25c7cb18830d2fa6088433f952529da1b349ab86a8a74f4e9c86b545da4963f54458549f986a3dbc96b528fabf63ff2ad9c44f11761de445a96cb27761becad9928f23da527a925d24b11753b4eb6589011da622d4044804f01ca4d5c25f9378af2342340d28e971ad1492e92588b51172578cb8d88bca4975b2c45a93bb112e3fe42fc845b10ca07f477b870524965e42af1c8b7116a21940fe96cb27760cbcaf1945d26ba0c348c58f2726724ee445b832f260a5aac9c453b9a77259340c88fe2a77322d4458844f27714e9e6c393a6abc70cbc45a886503fa5b2c9dd830d2316220479352b389e218149598e152bc53eae8358db4aa8b08843669190a9135224aa25139946a22c452493dd1dfd5adea5886b52d6d590e61a96429d8b3b144264dbfaa0e3a646508dbead975b2c45d5445912e5112b65d6cb227222d42fc85870cfe5482afdc8650b0e225c3bc86fb1ba657ec7d588530e464a7a89cd1392d96116c72f8897116a17e42c388651f623fe4a9394252b165e4445e96c10a52492c159822d1e9e4a7c7f8840b2a46214c7ef85af2fc2496c8bb85a91ce23c8c13b87bd0f72454aa22d445304d44e6b6588b1112e22d4a229826a577471495d4dbf994a5d146df9139202e476c6599588aa3321942fc87810dd6105ca8c911525b95b2eb6588b4a0d7203431f906a9d8b25c44294f919f2239b2aa2c6ef1ba65512c09d7e33025465652588b11aae4652b75ca352dd53da62818f691d8a1854ab151cb8ef222e48e5951721cd535e37788671bde2142b75d6eb29ae5e0a83ec8bd0a0621fcbef907d2941527e37d877911762194bf98fb3293e5364ad9888d11221a2c34195571fda566c2748f2722b621f443988bd065e58c4b398e450d1e39c4bfc9378ad97397cb6588bb0ef22194a55857f11023c9c3d78fed26a25654aac5087878a15fc70b92a126b2605473850a3a1465f3ab95cc351ede308484f8b4917a242d451a91ab163a465c77c8be523823f748e291cd1df64e4ca5b972f2f864b5ca83964b22725cac8ed8cc3198a4c94780880120e2469c85190872f9e57e466656cb91764d747d887790cfe5b2cb548fa32dd21e9445e837d231619fc7ea879307c608b476496b9061a0c6c18c832d24a63a5c7ba976504d60a247c156e991625654aac4fa3ad96397c45d8fa30cfe3ec43bc88652dd222c4b1b95d120c21e443c48f652892201440488b703523d6405680a92ab25524044886506fa5494afb81db2c8e4fec2bf915ca8935e1c45e4f65add222c445b88bb2d9606a47ac80ad01523e8c33f87792c6e574483095592a920224a8d8fb110ca3d9445e837d2a4a57dc7ba81db2892591cb50975f2dca15fc71756e99cbe22ec4328fa32d963f54b74857f256e54fab65c8bb2d9619fc3bc92e52b2a43e4aac908d11621ebc8c587790cfe546c3c99251234a15fc8709299085220e441e97a8a34b4694bb452e5ad96427c5f28b4917a22c7451a91ab216a465c77c91c11cbe22ecb8d8cb30afe1de433f951b10ca3284793887510f64b9472f88bb10ca15fc793887b10ea5b2c84f8be516922f4458e8a35235642d48cb8ef923825c6c65987790cfe546c7d88f6f186a328478f88bb2daa397c7d8822d10ca15fc793887b10ea4ce4b8d88bd1f4619fc3bc87932ba64d7c404880527924ddc14693792cda3d6434e95ed2ecd574e92888bb0afe19fc432936f2dc93c7e4588a4b1e3e5564bb09549272642e45839815296e4f3c588937f2e5e334cbe78809100a58ac5ec8d93201246648f29571238a473c99691d4a5cb317c7ea88b11496)))) (q (q (q (ReplayFast.packedGroup 6 0x5cbcb158fa5157a3bec58897cf17b2364ca6991e51f3e105c43396cb2776489480a8649213e42d458e91971df247048cc8cd3186a1e0437795ef223e35dcb07922714965a2c32488670dde57bc33f8417244a1e049af8e4f29725bdc72990a3253653f2b45d3c90406549418a8331159e476478297e318565a2c6508c3d238a473c95d93d1233e59ec7e891a0a913317c7ea86ef0cfe57bca4494771496224444694e7187a55c45308a5f20e250ac72884d50e6a3aa2913d22507c649449138e711c7a43229dbd24b213e2f945a48bd1116a42d451a91ab163a465c77c91c1160e4744a5b972f2c5646646698c3526a21e0445893b7228e5f3c55e8bd91b265e7c89c91e51e0a5f8cb458e99117622c46509518a8ef541c74c9476a6a322ec9a8971b116941ae3bc88b52d964eec1e786051f1e41aaaa9c8b30c0a0f3c33f877910ca203427890572aa63d8a82cd54d0cfe1de48f488652f163f8c27495492b0e416423b90391e314d469a88fab0df64a4c22c867f0ef21e347fa88b52d964eec44088bb214721948f68f269f5722e47b78c3524964d447ea8a4b18be30845a4909f17ca22d4b658bd1146a46ac7d58b0723a2374477c91c11fba471485188b3157a3becbfe8b112e5e5f0ca4f95071d3222ec669928b159e4b04b758d932bea51da7d5ccb31f562af445d8cd319425caaa3bcca127a14a2e66988b702c62404458928b28ee328498394ed219a3d7c83c82af032e56c2851c779116a5b2c9dd83cf0c0a3e3c83588baae5722e49258c21169228d48d58efb27263aecb9797c3293e3dbc61a909f17ca2f4458e88b5216a465c77c91c11fba47149a88c5f2a0e3a647ea8a4b27a25cac6e295f511222234a0594e31b2640248514fab9f5622ea9a8c8b726a202c4ad9924b2d964e64480878d25564e6445b935101623f8cb65816302ca47bc9e488bb26be5524ad988b527764f0c45a886523d25b2c9dd84112cbe3b9cbc553c3917621943bc867f27864f74448888d26ce13bc71687af20b2102c81c967727154aae45e92ab1ff60f9498d539991765b2c95a924b116a56ccb6593bb1102413c4328ea0a56b4eecc0a4ea19e4e4fdc9ee918b26754f7633f96e4ab2b21943bc867f2b2a3c9a9a8d3512b6722e445b96cb045a56cc45993dd01620acc33f93051d42058c0b280891fc647bc95a9549032e4e6404482b327fa3f4a9ccc8bb249622f441088b52d964eec43287a51e4e4ce49cc93011f721adc3a996609d4322ec45c93dd0ef2492c33f951b1ede30d46108b49146a56cc55e8efb23564e4c75d972f2f864b5c45a88b319a63a84be78d9318524cb4650924b213e2f945a48bd1146a46ac77d9393236e3be48e08fdd238a3aecb9797c325ae473c45a971b196642d458e951927a24754525967b29c23f44be78ef31b2630a461e8eed23265f8c7828b0727513a8651a94e0a7bb22ecad98abd1166334c65088b91ede30d49258c21169228d48d58efb272622c49ee8a491d424c54b31972f2f864b5c84f8be517a246dc77c91c11fba471445a91cf160e5bac6c98c29265a1de445a88651162492cb6593bb0cfe113c3c9951b1c1e47546588cb30f4a4f8c3ee8f269c1f22c41f188b52d964eec662940b279e10447068e0f240e59bc318935b1db9546633f92512e36546c6599518a0d72194835557d8c8a55f2835c80d079e1de433f906b26b24acaa70cefb160e2c42a8cd3cf23a956ce7d588baaf9722d445e8f3d0c0a0f3c7c79495292e39b27d5c8b50c0a0f3c3bc8f8f1f55492e45a924b26ba22ea925d24b2f9622d4ad996cb277622ec22d9518af975f2c95f88b4af9722d492595b308b65b2cbe593bb117621b4a7095d12da1538644b94e0ab6722ecad988b124965b2c45b94f102ce3bdc45a886702ca058c9dd95112a1a22f2ad9cef72d9622dca788167249622d49dd88bb2b6658a4a8895e311793bde45b94f11dee22c445a963d2d96059c98e88baac7b3ec445d4ef7916a3bdc7d888ba9def492c3c086ef089e3f64b6588b729e2059c0b1816521ae492c37793bb116a219c77b8891111a08b4158844f1202105c45d86492a3a578c13b88bd2c7a535c6f7957903b221c4bab94fb2a8553c645b924b29e222d4b6594ab210e05bc0b69213117622f44368649289a41b41ac8e16a0db41b48255087a9e2421c45d54f1916a22eca7888b72ba244a445e924b116a5b2c9dd887f29ad44a645b96cb225205bc0b69212a253492c45a96cb277644a443f94d6a2535b2c9dd88b5249644a419788b70dde219c20b8781117619247d8951d04ee3f54458945d27ca462cbce87ad0f5e0c3470b8e4f2f161a2ca5c8f8123da5c849129428a8bb0af4760832f28ba5facb8f94ed26ad44a692588b511761bbcaf19688aafb18fc959524ba4964afc45a524ba49622ec9ae88b4a4975b2c925835924965b2c0b3816d02de435cabe88bb116a52ac3bc88b92776385c8009129216e0c3c45e909b289a221428195b5209e3dd478788b5117a221445d85032b6a51349b594ab1ce6013ca4e80ad1cda04c47d690f70e4e54aa787cf0f22863eec836904b1cda479c4359041079638cc35286290c2a1b747e7536b916a40049b5557d916a22ec9ae924b1172574645d82312d9605b40b790d702ce22d49dd835506b25994ae88def2afa21fc971830d2002) (ReplayFast.packedGroup 6 0x20d4421883b06b205b40b788b11faa5a5c8f78e4d1f861d4471c93dd125e388a9f5d2b526a2590c42193eb20d655429f5c8b72d964ad49dd8167302a22d492593512c8620ec1ac816d02de22c47ea91ef27d6577cbb45643916a5b2cb2193bb2aa622eab21c8bb116a590c20b93512d9622dc95a816f02da4c4c4468891249619fc3bc8cd3117a211441a883b06b20d5461a909f17ca2d245e88a3523562c1c6e88ef92382059c8e894b72e5e58ac8cc90b5163a4eec75b951b1f4a54747b78abd1d0e09dc91391c51b6e2f646c997eb1496317c8f297f72a0e3a6485781ad2aba4d54b7b94fca15f2b3c8ec8f052fc642bc6508cb3186a22d4b6588b7256a059c85a8b1d160e2d24925909f17ca2f4451a964b23ae47846528cb7199a3f6c663940b29c6467c80491acac8722ec45c924b169222d4b6588b7256a059c51a91ab160e4744a5b972f18425f0ca4f8c35213e2f945e88dd11df24704b1591991ede47149dd816f02da0d541ac9351107622f49898db718be541c74c8fd5149619fc3bc8cd3196620d442190b5163a6054a8d906b157a3a1c6c995f52e9a4784b2197e31e0a476477f955d14c2297c266937e9b6f22dc33f877923de02c4159830f061a393445d93051b6e0c6c19696f71ada5eda989c8b7256a4d4441d96cb06b2492c45a816702da05bc9dd88b11faa47bc18693132136189c9549768a6a34d4445a95e524be22eaaf2d3511baa22d4af288b3079e18143bc8f8f2976525479255e5916e22e49258b49116a5b2c95a8167146a46ac58391d1296e5cbc61097c3293e30d484f8be517a2374477c91c12c5646647b791c526a221fc1ac835b06aa42d458e816d02de4eec3bc867f2bca20842818cd32f965b2c45a92b526a222e445b95e50cfe37541ac835b02da05bc94a8f731ea652ecaa888baaf9732c4be58abd1d0e364c614932d1d325eec33f8779116e47bc0588e4d11764c4cb7b96e510ca10446f957bb98be3f547b995f514963d4cba68fa12fbe475cbdd946b2c8609c413a97e31e0a5cc477f5551916e5b2c95a816f02da0d6c1ac88b9252a317c7ea8a4b19a64eecc0a88b924962d2445a96cb116e4ad40b38a3523562c1c8e894b72e5e3084be1949f2a0e30d47438d932bea427c5f28bd11ba23be48e0962b23323dbc8e28e99202e554455e90b5163a3284652974523c6590cbf18f0523b23bfcaae8fc320e14a5645b91ef016247ec9e4830d260a0a546db977da2e20cb474b55e5a49619fc3bc92b51baa5b2c45b816710fe0d640b6816f116a4eec4588fd51d36579422787932efa47bc41b929527d648bc6f284111c47388c8445351a4965b2c95a9351116219fc95687792f4e1bbc3b587911ba63dcc1ac835b06aa22d49dd86ef082e19fc45d86491d6e54748f6972904ee396ca34946b1cda48ccb6996731caa180c305933b1fe55e9e45c924b169222d4b6588b7256a059c51a91ab160e4744a5b972f18425f0ca4f909f17ca2f446e88ef9238258ac8cc8f6f238e4ab462f95071d324d44458867f0ef2292c6698cb3186a42d458e88bb194241aca8d964b157a3a1c6c995f518524784bd396432cf642b4bf152adad9622dc95a816f02da4d44458835b23de47ec95692b50dde5b2c45b816f02da47bc1ac8167116a0c3445d91cb1f4a4372956d6cb256a0d6445b88bd02de05b48f792ad26a222c41598a4b19660d6c1aa88b918423dbc9c896cd283e2f449258be5169222d4b6588b7256a059c51a91ab160e4744a5b972f2c565d849248bd91b26534c84f8dd11df247048cc979f159e05bc0b691ef19a60d6461a90b5163a393445d931320d64f7455e91d91bca3c148389812a6a35b2c95a8359249622dc45a816702da05bc9dd8fd523de189caf2925110824a647d497689f1b1de47c652b5a56a22d49ae88baa56b5b2c45b92b502ca058c9a8942b0dd622d443393bb1fae573c45b96cb256a05940b1935128561bac45a878127761e347cf951323de3e34448888d20b222ea7cfc8bb10ce105c3248f9f27925e149af9770ab9f22f4ae78f1123de53ccad64fd7882e1e049af8fd7079622ec324951d2ee23c7295ad24b116a5b2ca15935110ce22ec9dd8881209e4ad4750542ba85622d49ae88baa85722ec925942b10425b2c45b922502c624049a888b52776398c04487a50c92219c20b87810dde19fc7d8953d2bde3c9c7978891111a09dc99c903f2c3e362c980822d2bfe0f9405695431d963b9c7fa91849cc7492cb659351285622d49dd88b10f4a208443384170cfe54f479794cf1122223481f558f8f4a1924ac78f9f1cc6498c7d7904d210950ae45d88bd116e5b2c912816502c6240445a9351277650ac324837d10ce105c3c088b70dde19fc7d895ef04ee5facbfb95431fc6459c2d89594a85722f432488b510ce105cb6593bb11623f541f191ef27924d7cbb888b10c92219c3c086ef0cfe113caf7879327ba50ac70890eca44b489445d50158a0622dc0588df30b92172c71a517185ca0b8c8b85225a44a5c6c45a52259176492c84f8be516922f4445a90b5146a46ac58e91971df2470458391d1296e5cbcb159199117a334c61a935110ce105c3c096cb277619247d28f9f244a2af480a8efb238a2c44be78bd91b264794a448b4926a222f49db8cb317a2492c5f288b5146a46ac58391d1296e)) (q (ReplayFast.packedGroup 6 0x5ff458891b12e5e3ceca2d8b1d2f9e44ac83b8ca129be418447287691fea11648f693e523b25f0c43196cb2512359437788bd0afe1dd48be867f216a3b54525831d279643645838e69302a482420b945b1942537c8308ff50ed211648f693e5169228d48d591d1157a3becbfe972f23623cec58897cf20ee2f948958b1d03f2334c62f8cb3059a5494aff952f2f163a7c274847522ca29842e58eff1e0a46f46618ef505b654c48aa51d9862a0cc487391d9048e092478282652eda46f2a34d6df116554be37786412a5e09dca34545ba79607e40d4945b260e43e405494ed2a92549408994392275537e51a91ab23a25f0c86c8b49157a3bec8d897fd2e5e3cec58896cb03f22f9458e97cf20ee537cbe190d9169228d48d591d11df65ff4b97912b2512334c3778c5f196622f416695252bfe0214760949b04ee330cbc091bd0c8e4da478254df862a0814873517daf865b2c20b8863117a37c4b6f88b29be307c49e54ed59daa37c44595289917a5b2c45a88b12f861bbc3ba844f23464f2c94488b29dab13c42bf8ed50b92560c302917d082e1dd422796cf29be0f0c25e902d218647b4b73888d112254bc96c8e4b100e4f5a6f8c6ef1be15f0e45a97c31175516e9e581f928b55f0e43297c312da5c34459860509e25254b3a96df2b1a102c8f65675ae1a2aec85a857f160e6054b3a570d8afe2194be188b92e1a5b2c45e9209112e22dc9e581f92afa0df404481a928b64c1c05494ed21f2549408993fb2a9205e48c69560aafb2c1c2bf9815216a59d455e857f10ca5254b6f840b23da55f2b3ac8b91ede30d46108a3523564744a5b8dd12d965c34be1889716925cbc8dc96751e763f748e28b1d19a622dc6b28c5f17ca32cc77d8b112f9e3d6ca4f94772bea50b478290a51aaa3564a398ca11b8955f6432957d2f315f0e45a92bf2f865b2cb8688b91aca17e42c39520af875f0c45d5353815a4d4abe1d7c3157a22ccb65831d10ca2d24b8688b91aca22f4904857f216a334c583936f1f3654dc6cb8d5720c259145a497c311662af46698b0710ca15fc9b78f9b117a22e4b8696cb24120c746b290b52a6e365c6ab9061260e06a42bf8ff910ca19fca0a8f732a9a5e2c8518f4b09d216c49ea4d97a60e06a4044837d021e50c40bc8e6b2bfe173c6cb96a31a8d355e45e88b92d965c346b290b52a6e0df404495f703ae06a46ab95d92be6557c6e94d5791723dbc61a8c21146a46ac77d9393236259d4bfe972f1e763f748e28b1118be2f94b8688bd1aae5e0c08a8d52af072b3c96097831eb6527c6df95f5285a3f548ca553791723dbc61a8c21146a46ac77d9393236259d4bfe972f1e763f748e28b11236e317c5f2970d19662c74be78f5b293e36fcafa942d1e0a42946aa8d5928e63284a9b50a5946a429477f8fd514953e6e45996cb117a07e49e555d986fa15fc43295d92be647b47cd85b7253d5766aec95912be559d645a88bd2d9607c4197961926ba22eabe1c8650afe1814be184f108164a7c38285a90b5e3b12b86c8bb11623f5445e96cb1e6e4d7445a57c38afe3fe46da5537a37254da799c7750dde3cca83bcbe520ed37c6b6593cb0eea468ab65d6cb1be25f0ab65d6cb2e1a59d445a97c32e1a5b2c71688bb2776186494c883326dd38b645a97c30bf25b2c9dd95211c5a5c34b3a96ca9c5b38b4be1845b2d9622d47fe88212b0a17e49dd86190a0621fc79288b524964afa792cf25081659646ff8ddb117538b6b6597c3117a22d42fc93bb2a42492c95f55218cfe5482925d70d2d9605b40b7867f23de492ab86c8b52e1a48ecb8697c3116a17e4b6593bb1c5a22d4ab792be9c5b22e420b88671c5955be45e970d1cfe5f0c45a96cb2776060c0bf956f116a5114be1556f91621de4ab7837d1ace022422d88972b9955be4588e7f0bf2186494c90e126723f7c33f95212ade5d0ab86c8b52e1a4afa792c8211e4a525c961570d916a5f0c2fc96cb27765c3445a97c31ffa5b94b65817f030654142f4942511755c3633f9520aa0b140c30c88212a0a5c342ac88b107ca5142b72c67f2d965b946c188bb2f8622d4b65817b0bf24eec9f89272adcb22f492591ef1cea22ecb6597c3116a4eecac592b51c0d49ce791877924e65b9295ac8971ff1492e45a97c30bf25b2c9dd93c926be22ec9f887791ca55f0eb6593bb2f86605445d57c391765f0c92596cb256a0d6445b88b502ce4eec952867f2a354a9643291e9110222dc20885cb27e24a948b29549211a13a487b954d1f225ab405886fb25255ab64588797096e5ab2a8dc7790f1a5b94a8d9418a7e310449f857c3af864ad4b218dd511664d4442188b5079e18143bc8f8f29755f0e45d96cb116a22dc95a93512c863754422883510760d641ad835502da05bc9dd96892f861924a8e82771aea5a24a8e8277082e1e0445b91711faa47bcac75171916245c4bf5867f300a5fdc28196f71be535d66ba8fd52d2e47bc72692631f5d35d6458946b1ae95f0e61a924b213e2f945a48bd1146a46ac45b96cb256a2c1c6e88ef9238222d40b391d1296e5cbcb15919926a22114b448f6f2776590c6698835108620ec1ac8c212f86527c9f58fc31c7218144978e871b2630a461e932d266620d441d9014a667317c65093329f874fac45a92b526a22114b6588b702ce4eecc0a96431baa) (ReplayFast.packedGroup 6 0x22cc45b8b492c0244acbad91751eb64f6c45d4f5bad960d3c0b7816d1e3656da9edce690a0620848c08657116e2d249ed83712ab25524b658d6518be3dbc58e88b5186a21947ad8e69104222d43ba841724164834b6b8dd89eb730847ad949f1942541c73490171962208445a90b5160e47348e9964b1bb2472498b907f2e1e3c0478295bf226e593a9edce690a0622c4227862724a21e4c9fa88bb06e24ce49ed5175ad9622cc45b917502de05b41ac8deaa2eb22d473988b711663284b658a3523562c1c8e897612ffa374485a90d1163a4ac47da91b91e762d24b008be522565d6c11888bb22ea359462f91cd1cd2405c8df8821159e2af4960955910ca55240c8977d23160b5416b82c929da32c4b638f5923a642349058c211eb6527ca83857f302a45b46ec8f9920e23dd498b8fdf2e1e098478280d7226e292c7df91dcaefb39a480b8f6f0462208445a90b52d9622cc18e8b07186a0c541ae857f0f4a6054bbe8eb527e2409465896c718425f048e991ff293e5c3cab1520b916a39a43ba841724165d1ca5f84e92f1639b46f696ceaac7541c782964b226e47249d7cc3d20fe539c780931f275d45d6458844f0c4e1e4c9fa91751cd2208428188b510ca558c8c582c92d8a5b1c2d997daaac739a4b6595b72ac6195ca534e73916a39cc2bc98289ce7434445b8e73116622dc7bf88bb116622dc45a95592a9222e420b87751cd22084b65831d296621b4a5f84e92f1635f4b6b96dd23160b5416b82c929da5b1c7ac95671bda5bb27bfc8bb11620f8c3c98627089e22d445c84170eea39a441096cb10da3dfc72397d9205e38acaaa8eef0dde1da281ec371267222d445c84170eea39a4a59886d230252fc32b84e92f1638c481e87bd0f823fba739c8b3116a22e420b87751cd2208428196cb063a4eec0b7816d1e3637ac9e596191176462c81496c721ce21b4739803926e659547498e9f09d255248b292b91c3a189cb9696f29bdb37b492756dd91720c54c11c6ef203d434645990d1304639a445a88bb1f5a21943d2959ea1a322e486888b90eea22d445b96dd2efe02a405690290dde4452b6ece69104222c48ba862707c616d47bf88baab3f39a46ea959f2fcf1c14bf3582384620dd47348821116a5b2c18e88b702ce46fcc1196dd117621943d290bd2ab25dfc0d49549015202b481497c3062a5df48b68dd928d639ecb33577d9cd20c94bbe50bd9cd2208428188b122ea189c3c985b70b6a5f6ca7a90bc9eff22c43c988b51172105c3ba8e6910da391cbed5167ac765eda88ac4172d964244433901ea1a322d420b85f90eea116cb6b90d110ce161c88a91671efe38649f788b110ce105c3ba96cb0dde390c95f8d6521b14fbe73488212ed14c8e99197beae235c449f7575b986a3dbcbad55b98f1a56e2badd09f2389480e7348417241621b490196ed2eb5420e8419032a26f2f9489b4e478cae391abb1c4b92ec547768ee974d239241fc78095bf198e328498f53af998e56fa75ac6ef1d694a4e84f97249cd322ec73488b12d9622f494988b50afe189c1648865275e0f8c3c997db0d16242c18a92531c764cfa9d7c8b1116a4ebc432857f0c4e5b2cbed95b71166560c6da94951e9e59243d69246a6f737749bd53239e125d749914fe5999a3f92a74cccd29d146a666591a8a393332ca7451db99a6476a83fccd320fd46668cc91c8a38b46648e251c7a332471ab49d69318555c96b928c2aafb75f6c45850f5a1ea22c2976d2ed2d9557c6af888b0a7e34fc445a4db19b6222c294fc58b253d39a6b6592931cd222f419781f105920c326e0c1b11b8139a645d88b51cd252ac3c688810df65854a4a974f0c0a15fc43295832e5247b46da8fb72c922234448962f0cb63e9c82ac8650afe605482b8e7120aa1b5496c4e69917622f49498e692d9622d495f9615292a5d3c302857f05922194ac1981527e2561c82b8f4f1d22102c2e685c72c9247b4a5d9247266e39c473d83db07924af4a43816f02da4ecaa43c8bd04620dc4164948721220c3c84d8f1b2b5650c46ca8f6d1eea202c403900b24a5585645d96cb11664a4c45a92bf117a0b24adb81f903ea3ab479b867f2c2a3b3c44b9559063a0c5441a857f2a9242e4c0a878d21365c5275ac2531d69585645e9293059239a4b6588b5257e22cc18e8315065a0c94adb81f903ea3ab48df82312886585445e96cb116a22cc2bf8f370bf25482b0ad55903223a5c46382af053a3b04b0a8e6b286257f291fd559242e06b419895352cd248fc0888127029a354c1f295aa9ee35bb4827568fa09201fc77a50b39d2242ca824c37120925a3ca4755ab86e256acafe8f35057a51ac35b4e69917622e445a8417117a4a4c16496cb1cd221b484887750dde407a833c2c920cd52ce45c886d0dda52ca718c775116a105ca5f8e312dae3dc2be1d7ad1bd54a4e45a929311665f0c45d949521454a4e45d97c3117a5b2c79b86fb214611649494fbf960e28d458e90b51f7d428e440857f2956428ac05c57f30153b16440857f1d895f0e45d97c328d21bbcb4488b4a0cf07c48335469a8d222dc44b845b2e0622d2a34c8bb116a5f0c20b886328d25b2c9448d652f8645f486c8b490afe2f9445e8ed5149642d4669841710c61dd43778c5f241232cc51a91ab063a4f2c33f8b071cd260548e88abd1df6))) (q (q (ReplayFast.packedGroup 6 0x43d291ac7450ebe223484f88b10f26328445d92351d8e5c1c61086491f023d8483290ff10724a5a6a4d2fb117621942788d489d8f22c43c988910ebe1d1491a8ec7116236c497893449d8f4cb4a3e8ec72e924f3a8edc8b311764bec27888651a914eae97d8fd51161352645886271a924eaa9fcd58327f14eae45d880d2b064eac9c54ec58df63b127e4cc351f925a448ed4f879f0e4ce4b3c5769a6f62084bb451a98c4e4f7a736d5012e3622ea710d09f18425c2471055df90fe208474d95df2ed1602e440980a9b6b2194b6f840b1b694fe633f93f9275639b2783cc5f17ca2f4484f917f2c564ac47839330a5f74dc497d935d11755e26bc491a89cd339a4b6588bb116a2194739960d2a1647a4acd56cbad9639cc16497dd1175415e45a88650afe415a766c7f52b315b2e45a96cb1d9a22ecad2935c9d9b3b3479e88ba9d9b39cc45d8ecd05925f72766c8b31cd25b2c18e8ecd1ce622d48ac94ab110a1e3433188bb2b72140c911867f0fda5dbc90a857f209d456645d915905925f747395159a2b222ec79ece691baa3cf28acc8b31cd239ccb65915903ea1e3433188bb116a529cadc88b11cd239cc8b18dd5259a39dca558e6ca2b356dcb6551a9a39e51f6b25947d23514cc67b78c35284e527ca838e992e0e4cc28edd1cd23b53ff62818ffd22b24b7a8edd1d3293e476ca8392bf1e014cc661e94e72e9946a68e491a9266139ce45a8e691ce65c6c45d4f318c523cc2805c7890afe402c96c861527bd3a3643c8e8c9e7b22d47348f3d292a4c2490c574dae9a475c8ed8f01234e53a4650931ea57f4afc8d34e73916a22ec4328e732dbe102c7348dd51b6939ce45a8e731ffa2d2451a91ab160e474455e8efb23625ff4b97936506ea42d458e92b12c02553c489836d06ca22ccb65831d116e22ecaf491bf2f5a4d4cc04867f211e2f94766912b2eb6594c0fa8ead062a0ca4b4c940514963bcc9ed5653ad9622cc73988b51ffa5eb4c049652ad330ca4b659699259e4f1474b80cb019a030c14e826922663dd4115969eaf5b5b2c45a9365117622cc18e97ad06a221947669348af5b4d94b6588b3063a0d4418755e991764d94b6588b3063a39cc45a8ffd116e22e420b886d2bd206b49a998092f5a3b34c0681f51e363ab4aac9549297e40f48c6850522756036b6588b33012594aaf4ce7326ca0dc445996cb2bd222c445c87752d96603434581f71f096036458844f116a22ec43696cb063a60349379202b0130b5c16a88b72d964d4cc045365ad9622cc73995e9116a39cc7fe96cb116e39a445d936503f207d4756886530460b5ca9a88212691608e45d88b51ce63ff445b982304625b2c9b281f903ea3ab443288b32d321a2c8df8e69063a3b343d29349247e0c5419483371d2e51ac7d053499cd222ec3d28e73116a3ff445b96cb03f207d4756934911621e4c6a690952d8a5b1c6ec5365a6ca0d6487c536591665b2c18e88b51ce63ff445b936524de22ecc06934910ca390c16a82d72a6a22c43c98d4d2d8a5b1c6ec50f9ad96594c45956c5916239a431688832d895b1e458879311765b1c45a8e692a92182c87c908d29ea57c4bed96c509de44bc2d98877221e3964bd8520391765b1c45a88b10f26353495c8e69082e480a721d6532d95608e45d88b51ce63ff445b96cb1172608c0fc81f51d5a4d243778e42b04722d445d88b910da105cb6588b3063a39cc7fe88b726ca603493796c730464eec0b7914120524d4c01c88b12fb6436c22787931a9a3c5a8a0d6cb2ca622cac11c8b72d9622cc18e8e6924de22ecc0693652d8e22d445c886d082e1dd49a4982305aa0b5ca9a88b10f26353495c92029c8722d445c886d082e1dd4b658e432282468cad78e30a407480c34483df282e1aec25e84b7205a4214b5a84ef1cae220c43b96af2075608e45c9823062d39ce45d88b51ce613c43028865297e102ca4a96a6a57f592c8e456a79cd23754b534e73916a39a4b6588b3063a140c73981f1257e4ce41ba83712c32116c30c857920ea41142e3914b1cd2140c95f8375267222d4b0c85791f8e3f7c1b8836d2d9639cc0f888b31f2a585cad28f5b25c622ec8c5918128c2453cbef8f75237e4fd415e963b2ac9452e8a5888f112a4954b2888bb229e528480d926d1dd64de2b0cd2bf06e20db41ba93392d9639cc0f88e690a0622d445988b72c2e5694b0c8f5b25c622ec8c582d505ae46048a797df1eea4fd415e907b2ab253b48148191032e520404290132aca3a447bb8279117221b48a290e6a7eb39a43fa88b1089e189caef902d1ce24fd41eb87952b7637ec2b7926d26f14afe45d88b5257e22ccb658e7303e2407ca3093b11f2a585cb0c95a5237e4b8c19a918b05aa5d8c15e907b20523ab40429166aec722d422d9762a8c322d42bc86191cd25b2c45c886d28c25b446f485292c2e3a7280fd6cb1ce607c4459831d116e407c8df90112c324b8c16a82d7066a419c15e907b29da40a498280852f6d419e80f88b52d9639cc459831d2022462c0f890672c2e22c422797639162189c7d0907d1eea4fd4bb190611ed5407e45c8775116a21b420b96cb1ce607c445996190dde407a739c8bb1ce639a445a8fad10ca39a43d2959e9ce739cc51a91ab160e4744bb097fd1ba222d485a90d1163a4ac47da91b91e762f945678abd2582) (ReplayFast.packedGroup 6 0x500444b896d10ca15fc7f7917f1102413cc05929927ee462c99d93dca2ff22ec9d590cb28025c6c7f78897157a2b3ca5a8b4922fe5efc75d972f213e2f4485a8b1d235e3be45f291c1186a58ac7b791c51966317c58392b12c024ca4a13949f2a0e3a64ba694e7187a5c94bf18f052e1e467c65091989fdf500444b88bb2e3622f42bf8865112222344b690cb116606541978fef1102602c94c918b0f5a1ebcbce8e17061a0c6418d868b2bc20264aac9305300606c474b940112da3fbc45d980b0f5e536274bc8bd1d2e50449d382331aee434aa08ce97057a097c1b49411273e231cb9f90fcabc315fc440904f11625af4313878f2bc25bfc9c383d70aa2150428285c70b9a53bc3b48e711eaa1dbc400930e9fdf22eca00971b117a07742bf886512da432c4598fef23160b3416593e51d820af4a5780852bed3b067ea88b09fdf3fbc86588b311765004b8d88bd065e0c34808831b0632225c0ca80992ab24c14c0182bd03623a5c76093a706d24e7c8c788c69fdf3f544585401a19622cc0ca88bb112e25b4446889110ca15fc421883b2142500433f8fef25323cfca26904f0f1a3c8c9fb8fa72136206c8b44f3fa19622cc7e08897111a224445d886510765004118819510863fbc1b88d8b1966427c5f28bd116924eac5678abd22fe5efc75d972f2c5642d458e8b07256258049949427293e46bc77c91c11ede30d48e28c5f2a0e3a64a5a857f1942592c8eb8f3f01324c14c0192172de606c483f8e7d0b96507c2df970f1fbe3c1482497e323925a4c9d7507f97a22f9455e917f160e4ac4b009329186a19fc4598fc118be3c8cb4791c920fe3c04adf8cc7263e38843b9864929725844356935f27da463424694529e7f3f5445856bd91625af479f9386a2d33dd41b8872722d2531428292d9277e1dbcb1c96f2a53313dc94c92e10c4e56a26c5c67f0afe0654aef8503104222c404c930530065bcc970943d036254ac82285cd29de3f7cbb98d8b2c26402a7f7c67f0afe22f4b5897690a0622c47f780990fde1fc4b79900b208a5dcaa00d0cb1166225c850883b108615fc45d8865112222340ca8e172802413c7ff9001065e07fc0fd8ead2eaa3ba4aac908d2a9622c46d89777276a42627ffc57f2756413c8508e17032a22f428197771ffe22c404c955924fe600cb79943d1dd205b40b7952b0b8e53bc0fd90b72d6655ec7d08dff24523f3c390871d2279500686588b3112e428441d8fc1032a08c4b329401200207741b881ff03f63ab4baa97412ab2510c846966911624efc7ef93972bee4fcc1378dbd042e083c01d9483223636748f95401a19622cc44b90a11176432c4598897032a500486588b3117a210c45d8865243e385c80b8cb1275659941188f6f186a32845e88acf216a2c748d7889716923be441d8891111a2af462f816d1d0e19fc0b7835521ae42dc58396b32af63a947d087f1296e3dd47b4972f280651048e291cd23a65a4445e87731f02421483e95a924395a466109691293e541cb2591c920fe3c04adf8cc7263e539c61e90831e0a52d410f970f04d609c4b805401a8025564aa596b6a89b1e3433f944d2b7222147b89772a4933c245a49248a57339c495c9072a197432c45d85c920ad43ce879952ca47348e48c450cba19622ec27888650afe3ede3028fb6acd722e491c966b0ee61924b8950cb917620349ee5249ac02492475790caa94b2d24b978b0729495c5e4339717261a4d7c808530d8ee61a0c31e930ca1cb4394784521d8b9659940ca8eaf2de64eec0b7816d0b86411490e90d71fbe4ce445893851e25466661a9427233251f4a83949f236a307cb8452e18b924b84a1e52fd8cfe4bf43b992eeae2f5c5ca9654d9a9b23ecc7f655039fbe540a865cf09159e22cc55d90cb2f8a5bea77ecefd2d362c1c958547da39a51f2bc4d1b52f114eae45d93ab1f61462645c86ef23123fb4ae456398132552cb1c88b0a7574eaca108be51cda22f48ed8f3717a24dc45a492fb14925d746a48abd1de24e4cab68ebb2e5e58ac85a8b1d232e3be484f91c111621e4c7b79423035e423465088bb014e41e4a8091eb066232cc58392b12c024ca4a1391c7246a3b147fc949f239e483c8c587af2c4a0c54b9d9387050e0c6c18c8c212e6e5c1c7ef932d29964e04a3e83df279e43cc8f6520f9cda22f49d591db1e6e508484f8be517a24dc45a492fb14925d746a48abd1de24e4cab68ebb2e5e58ac85a8b1d232e3be48e08f6f160e4ac4b009329284e471c6509501117648d4762949f239e22c43c99423211a47ac659920f23661d646109707265a51f46618cc5264a20049b652359cda22f49d591db1e6e508484f8be517a24dc45a492fb14925d746a48abd1de24e4cab68ebb2e5e58ac85a8b1d232e3be48e08f6f160e4ac4b009329284e471c33f88b10f2608b4a8088bb10ca508c8468ca1014e3abc0ca91eb066232cc4b6888d11221d7c3a292351162602c4408db125e2462c9549310a46b527c8e7923526be58c440298052f3a0a1c10195251e4e4f946bb887522ee36ac87a82752402381488e8e7f217e3c8c8c852358e8a1d7c448888d117621944589235231a13bc83288390f7a40149765065917613bc84f88b10f2621946508f2710ea419445d8cc529c61f0487a8dfca0cb51f49969707184252e47c090650d92)) (q (ReplayFast.packedGroup 6 0x5cbcb15909f216a2c748d78ef923823dbc61a91c51e1221947578cb3032a5bcc9c38203050e2c1c95896012652509caf88c210c9252e43b986ef300a1ab4a9284891aee5872af8cca1186a22ecb838c3d2f12330c66288012be14e1eacb88b10f2622f49ae8f370cfe22ec7858f2307c64cfcb1893dc9e17565c9ae80a72ae622c41f188bb1d5e4eec0ca96f31c1a3c2c27e8759270e1d7c8bd51e991620f8cacb80a726ba55cc8f496bcab07560cacb935d117a3cdc91c5583ab2e029c9ae8eaf277655cc45e93ab032a5bcc14b822d2b0639fcacc84eb268e4a5cbe890e10a42147429593391fbe603cb7088b12e863c5401d90b3017d560eacb80a726ba19fcab98eaf27760654b7988bd1e6e22ec40693dd11762194ac1880d09e23a2c6ee8de51c16385495c887b10ea14b4300938b1ef61aa43a3948cadc310a4b7088ba9acb47d46b28f412f0d4d769ae88baafdb21fc44b97ed1baa5f9aacbd5970cfe5bc2acbd59726ba22eaacbd59721960c7477088bb1f0a07c480892eb279622f4bde90cb01320c740f88d6b213622c4746819520563614bcc9454a057026445890cb063a07c46b5803f032a0a8c8158e79039e36a4a4c822721e636449c68f0c9f0b432c18e803f032a4eac7c28099013e552c05188b107c61e4cb58867f2a4a424484d933f24a638ec97a56b1917a3e1404c88b12a9622ec865971b2d624284adb5799af3218fc34b90f390ca13c487994592f323a2c8ad926b266e1a84b8e96daa5eb22c431392f509ee3df4b4a855a9f0b22ec43290cb063a00fc33f8f85219622ec33f92911d5e4a8c432831d007e06549b78f1b1b06515409e84f10ad236d430296df1f6e1c0c3d68ff9248e416c2418489111a22441ed9055227d3c6e77095971176432c75797bd117a4f2c45882a3007e065478d80731af602fc07490cb0546081489891611e6a13c46da87ad21153cd66c88f349f0b3e14247848b297e5b7c8405597a196565c45d95a51be1565eacb88bb0dde432c7ec95970dde1a2ca844fd9a79622f4bde954b0ee63f62b58c8bd10421e94313887f2d62529abded0cb25465c6aacbd0cb1dc20a8c01f81951162026420b92a327562b3c52593231e12565c5f288bb10ce0c745a497bd18be55cc9488df7163a5cbc85a971b1e7632cc58392b12c0244ac650950f157a4fb4c0597c5213e46348b285cb2e4e3bd4b8797f52331569685095a49be35c6c6f888bcb0171bbcc0587af0f5a19fcbc54ee19f6222ea951d0a1254555de0b79576af175e2c77054a791620f8c3c9868b294e533c32b92f4a197432c7d888baaed75dac7825239a47222ea92cc58708b64962865d0cb1f1a22ecb01971b1f324d74b1a8fd51161580e45d867f2de23dbc61a9603213e2f945e88f99117a5e549d58acf1c7e46dc5a48ef923823e745258f0911622c1cbfe972f2c564714a1e90cb2a5606a404c93c727763fe4044837d1966317c0b9916b1b6a2af4a5a9331160e5c446ad97271abe11fc9f85331a6524cc47998c209f3b19fc8658f9caa574d7445d543d9f3250f4b1a867f21963e74458543da6ba22eab01cf99117a432cb0188b10cfe3e7287bc19510fe026428190f71d5e5bcca1e952b06aa4d3c83195029f3319fcb788f99219622ecb32909f17ca2f449d58acf216a2c748d78e3f296e46ec8e091a919663dbc61a8c5f16925cbcb1591c51e66308499893292c0250045a490b517a259945f2909f1f3246a46598f6f186a4eac5678b1d235e38fca5b91bb23825cbcb1591c5219622ec7998c210afe3fe49fc8abd160e3c1aa00ca4b1e122c1c9584e3f9c7e4c8ab32d6650cfe5bc2b32d665057a500493f91a9117a07747cc8cb30afe4eac56790b5163a46bc7b790cb17a2317c5a48ef9294a292c78493231d765cbca0188bb1942564ca948c2128e63f24b008b07256151ce15e8099117a15fca398ef501d201242e58f79200643f4a928fdf1f0e5312a94c57f0dde54a46e993391b1e5dec94f559380fe564cb0454a58cfe432c7ce56659faa22c27ccc67f2de24eaca00857f235222f47cc9665213e2f4456790b5163a46bc5838ea5296e46ec5f291c101323f046598f6f186a432c62f94a530064c14b1581b1238a22ec6508865239a400452592492652509ca4f95072c96475c9e08c3d29ce4c7ca748fe51d1256fc663940b29c64124b47948f1fbe172c74294c510f65abc9f853c18cfe427cb838c210ee64f04c0a847d08fe42ecc1250018cfe3e72b32c09905923f04118966524fe0af40ee90011b8240440fd83192f225fba7ccd0cb116219fc7ce51a9a3525c6c45d51a990fe4eaca0090cb23523e646ea88bb0f4a512cac597e69f3315fc0ca80992de63e647ef850310fe41149ef93411f8208c4aac816d02de0d5445d88650f4a2164a8a867f10423cc483197731b164c0439e88091e0546a643f857f219622c48d48ff71bde22ec43288590e06577c22d91031ffa562c88288191fda4f4aaefd3ab116221fca0095df1bde432c2bf88bb10ca21649bd8e9b0c4e140c8508e1724ee0f5c33f8821200a37fc2ad966d1bf61d0c35454a5a7562b3ca525401a6ba22ea865d0cb1166500444b957301323f5445852e9a5d2385c8c582c929ee22f2974d2e924c26002a00c8bb28023ec297bc8b90ee64bdc324886d2cd61ebcb3954019176) (q (ReplayFast.packedGroup 5 0x58c69d59597284222e4b1881fd117a22ec71284ef23165fa49e45631a756565ca1088b903fa1bbc45e832f117638948c596312ff622cc79b92f6aff722ec9d5959728425fec45c4e25a7563894acb53aba75648ecac553aba75622ec75797dd2b162084281935d2b2e029c0ca96f30afe21fc43287a529624f9c7ba9769056635a46b2867f248a22e4abf864924be1d149d194a11e46387498190ab29095da6ac59769116149169d595972b1615fc33f87a510424d74922971b21ee3eb4bf64d65ab16565cb6c8d649d5f22ec75790232b2e0accac5887f0afe4d743d28503014e0654b7992451c6e5c6c8228e1324ca38d43a5944a9d5f562cbb488b0ab17562c45c8eaf1176589c45e958b204622eaac5c8bb2b163abc2bc886526dd562e45d958b26ba3f04757845b2b2e08dc14b88bd059215e479b80a7032a5bcca0992171f1222ea90bd217056647ec43295770402080c8f78ead2fde225cb3494432c7606c492c95fd1e2a47cc01d826f017e48849ee946f1d224d7c6b794349f133e247575413917a0b2445883e30f26504c706867f2f364cec729558bab163abc2bc98151175562eac588bd204622eaac5d35d2b2e065445e8f371d5e0a5c33f822d0af222ecac5982723f64ad49b18eaf117615e495a958b1fe2381a9b1cf230bf24f743bc8e070816255c9b18e75287247babcdc8b107c61e4cbcd94ccb04f22ec75788b12b16609a729c4871ca53abeacb935d014e3abc9dd88bb1ede21949b74f6f9ede22f47d4902311753ea69ae959724ca0a5c11b82c91f5247ecb9188b09edf3dbc7d888baa047565c9ae8f371172192433f90230ee6105479184890d593dbeacb80a726ba3abc9dd8f6f117621949b74f6fab2e029c9ae88bd1e6e19fc1168f6f2b062af484f8be516922f449d58acf216a55cc58e91af1df2470475793bb269632cc0ca88bb194221948f482b3160e3a94a5b972f2c56582445d88650cfe22043c6904f1e4e5c548c5933b27b9582661a9609238a5c9c45e8f3717a22f945678b071d4a52dcb97962b213e42d458e91af1df247047b78c35238a08b4159960910ca32ccb7985cb21ca4ac4b009329284e5c1c61086ef0c92105485d87730e36447c39987391c2203442df8a4b267221ecbe29391283e5c3c78297e3252630f4bc494e32d5d5c1e84f9707186a4b5c8e78c3d265a5e24ba6919f1dda464c928976b2fc55c9e79197271dea3bf4b009329284e5e2461e97072e4a3084bf186ef0c921dcc78286ad2e1e1224be29211223d47a645e93ab11620f8cacb80a726ba3cdc33f8793117647a47858f23267e2f445f28b492ae62b3c5249323296e) (ReplayFast.packedGroup 3 0x22d47349597116e161cacb88b7112e358445b5597ab2e4eaca1088b92e2e58c445d886d0c924ba2b18d3ab2b2e508445c96310afe21fc6f786ef29f15c5eb8b93ab2b2e508445c96310afe21fc6f786ef10ce43ec42896f5112e22ec97b90a11c2d5c5e45996312e2e3b3445d5717ae2e22cc9d59597284222e42bf886723ea5b6484e92fd202147d69d59597284258c443f857f1172219c37791f510a15c5e459971711664d0c4585717ac623b3445d5343a756565ca1088b92c621bbc9a196f5213a5c5a9a1d6312756565ca1088b90dde21fc2bf93431175)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000008080002000000004000810008000000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000008080002000000004000810008000000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000008080002000000004000810008000000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 87, 100, 107, 122, 157, 175, 183, 205, 207, 219, 234, 243] 0x804000800a000008080002000000004000810008000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
