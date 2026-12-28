import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x148689510)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1ae15c23817) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x161ebc576)) (leaf 0x16e29c4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da394668ad)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x148860)) (leaf 0x1762d459893)) (.fork (leaf 0xf617c2d853) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3646b857)) (.fork (leaf 0x2022043f87d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ca334628c3)) (.fork (leaf 0x102169) (leaf 0x11b806))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1d239c63867)) (.fork (leaf 0x1822844f821) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61cc29833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1e638c69873)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 43 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14d693524)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x202304588a1)) (.fork (leaf 0xf21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x168eca592)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45582b) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14a8e4)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742d855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13224444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1548f8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14b68f28a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x112a23))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394718c5)) (.fork (leaf 0x17e2844f89b) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1656c3298)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19e27c4888f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1498e2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x5a034))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee35c63857)) (.fork (leaf 0x20220438861) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1528f4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x150e9a28c)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b21642a849) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c71867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14f86e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619431843) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f636c6585b)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1da3746684d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15eeb6294)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15687c)) (leaf 0x10e1bd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023846e8a1)) (.fork (leaf 0x1422644a889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14968b514)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee3cc6b877))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2b9)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x10d1e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c8e8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b633c6588b)) (.fork (leaf 0x10a16d) (leaf 0x120890))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345686d)) (.fork (leaf 0x1722a453889) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x156ea6290)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ae34c63857)) (.fork (leaf 0x2022043e879) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ca354648c5)) (.fork (leaf 0xf61b435863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1141a1) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee65ca)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xca18c22825) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 43 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x1822c4568a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba3544a855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c631461883)) (.fork (leaf 0xe21a433849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14e8ec)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a224446889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762bc558a3) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15deb4294)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19226444809) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1558fa)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 49 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c691520)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x14d8ea)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842f851) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x15a6ad292)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x72064))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18622c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca1d434865) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 48 5 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x152e9e28e)) (leaf 0x16e2d459893)) (.fork (leaf 0xf61742d853) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227c4c821) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc39833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x160eba296)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2d81f) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15787e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 50 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x148e8a512)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2b5)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433827) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1181d9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b63346588b)) (.fork (leaf 0xda1942682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3945686d)) (.fork (leaf 0x15229c52889) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x155ea4290)) (leaf 0x1762d459833)) (.fork (leaf 0x1b617c2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043f861) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61cc29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 43 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1468dc)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b849) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x18e31461883)) (.fork (leaf 0xd219c32829) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1696cb594)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f636c698cb)) (.fork (leaf 0x14224446889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762b45588b) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15d6b3294)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c23646b899)) (.fork (leaf 0x19224444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2b452825) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x181efc2a8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x111197) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14be9051e)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x118a2f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea394718c5)) (.fork (leaf 0x14227c4b81f) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x165ec4298)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x10aa13) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de39c678af)) (.fork (leaf 0x1d22c454889) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b616c2581b) (leaf 0x5d03a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c4b857)) (.fork (leaf 0x12622c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17aeee2a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 44 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 51 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1478de)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf617c2e85b) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43d875) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1822844f899) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16f6d729e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xe61ac33863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625449883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x14b8e6)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfa1742681d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c23646a899)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x109145) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc2b837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c23827) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe15c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e2444788b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622a452889) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x157ea8290)) (leaf 0x1762dc59893)) (.fork (leaf 0xb614c2581b) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043c861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1662ac51883) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1776e75cc)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1ca19431825) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14fe9828c)) (leaf 0x1622b454831)) (.fork (leaf 0xc21642a849) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16c6d129c)) (leaf 0x1722d454839)) (.fork (leaf 0xd619431843) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19a3144684d)) (.fork (leaf 0x108a0f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1762bc5582b) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15e6b5294)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21742681d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1857032aa)) (leaf 0x17a2d45683d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ce92522)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1686c9590)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e859) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0xae15429843) (leaf 0x114a27)) (.fork (leaf 0x1762bc568ab) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15b6af292)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742d81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x18624c41803) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e31c61847)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17e6f52a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1a233c66891)) (.fork (leaf 0x102175) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 52 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x153ea028e)) (leaf 0x16e2d459833)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a432829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1c22844f891) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1508f0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16626c49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1616bb296)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc217c2b81f) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd219c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15e29c4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x148e8a288)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1626bd296)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xfe17c2d857) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19a2b44680d) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3946686d)) (.fork (leaf 0x1131a7) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1488e0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f879) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca354628c3)) (.fork (leaf 0x104169) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c53867)) (.fork (leaf 0x1c22844f821) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x173ee02a0)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac31823) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2644a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2b44682d) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 43 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14685c)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b849) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b23544a855)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c32849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1696cb29a)) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c32863) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762b4558a3) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15ceb2294)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15224444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda19422825) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 49 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14be9028a)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4d81f) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x10815f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1596ab292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5b036))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae31c4b857)) (.fork (leaf 0x20220430841) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee39c63867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439855) (leaf 0x12589a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc558a7) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14785e)) (leaf 0x1622b448831)) (.fork (leaf 0xf21642a819) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10c17b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21e434867) (leaf 0x11a804))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14f8ee)) (leaf 0x1f22e45a839)) (.fork (leaf 0xe619431823) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15eeb656a)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ba1742a81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13623c45883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1568fc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x102145) (leaf 0x2023846c8d1)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 49 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x149e8c288)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2bb)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1646c1580)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a453889) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1576a7290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x87))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2022043e841) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1c629c51883) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca19431845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 51 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14f69752c)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642b819) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16bed029c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe61ac32863) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f636c6985b)) (.fork (leaf 0x16228448889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15deb4566)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21742a81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1922a444809) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e23a472869)) (.fork (leaf 0x1111a5) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca19422825) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 49 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14ce9228a)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3a472865)) (.fork (leaf 0x17e27c4d81f) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1686c929a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f821) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a23346284d)) (.fork (leaf 0x1de1bc35867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15aeae292)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x104139) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x14624c41803) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd618c2582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd219422825) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622bc5582f) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15369f28e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b61742d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a432849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1822844f891) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x150870)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622b45288d) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x160eba572)) (leaf 0x1722dc4b837)) (.fork (leaf 0xc217c2b84f) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b235464859)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 50 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14968b288)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x14c868)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be3746d8d3)) (.fork (leaf 0x11218d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b633c658c3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120810))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1622a453889) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1566a5290)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf617c2d81b) (leaf 0x85))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043f841) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1121a1) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 43 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14ee9628c)) (leaf 0x1e22c457831)) (.fork (leaf 0xf21642b819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a433865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x14e86c)) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1b634c6585b)) (.fork (leaf 0x16224446889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da374668c5)) (.fork (leaf 0xde19c2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63d479873)) (.fork (leaf 0x1762b45582b) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15d6b3564)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646b859)) (.fork (leaf 0x15226444809) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d452825) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x15587a)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be36c6789f)) (.fork (leaf 0x114197) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e2bc558a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 49 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14c69128a)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023045f8bd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x165ec4586)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842f859) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1d22e454889) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x159eac556)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x14622c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac2582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x153876)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc5588f) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 51 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15269d28e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844f899) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16fed829e)) (leaf 0x1171b9)) (.fork (leaf 0xd619c31843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2b45582d) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1606b9296)) (leaf 0x1722dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c23646a859)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d234464889)) (.fork (leaf 0x1da1b435865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x10c145) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc33857) (leaf 0x12781e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 46 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 50 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14585a)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239471865)) (.fork (leaf 0x14227c4d897) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x164ec2582)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2b81f) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4888f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da374668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x149862)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b616c2984b) (leaf 0x5602c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c841) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1de39c53867)) (.fork (leaf 0x1c62ac51883) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x152874)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xea1b434865) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15069928c)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642a819) (leaf 0x1f636c5d87b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c631c61883)) (.fork (leaf 0xf21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c718c7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x16ced229c)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c436869) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1622b45588d) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15e6b5568)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23646b859)) (.fork (leaf 0x13623445883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x185703604)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e2344668c9)) (.fork (leaf 0xee1cc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3945a875)) (.fork (leaf 0x1de2fc578ab) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 49 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 60 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14d69328a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239452865)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x168eca29a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e2b45588b) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14a864)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1b235c6a899)) (.fork (leaf 0x18628c41803) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2fc588af) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1546a128e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c63857)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14227c48821) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x10813f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61dc39833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2c45688d) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x161ebc296)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xc217c2781f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2bc53827) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaf65078adf15810ae648188d6856f285c0c042b5832a1822143cc55055a0a1a159c28718a90aae4be893f136d0a8e251856285370cac192817e8533061412d895513a1020e04186cb18ad0a5e62c84ef09ee00fc2918182848f0ccc1234291989e1a0440b87ce851f301c443428b8316211c3ab875085132f745e3427b905220bc12442798ef2201213bc28719520a0213ac419082a060a139cc1f17ae2e1c61c427197aa2fcc132426f98a227644ed886510da2f5c5ea8c65114e09b6452825a84d731443ab886504d323a44758c6484cf273468889d084cb2f3468f8bc884c72c0c582818084b727744eb818484b3315430f8219035609f212bc68113ba26ea12ac4a50b8d092652d824884a32b2c5628c64849f0554519824994be0612123c32f02fd01fe03f8864848b203c67a88088487045c08c8182848325245af8b24847f0ee41db817e82ab315c5178155146508de2e98864846b3134237807d01d908c6626846f010603b2117c3ad075605fa116c37d0706060a114d1012221071e0e38f448447071c7a14221838e3d0210fc1c71e7d06660cc8e588427066472b420b83323952104c1991ca5081e0cc8e50835306a4725420583523922101c1a91c8d08060d48e4483ff06a472141b3836638b20fec1b31c5507ce0d98e2883e306cc71341ef836638920f6c1c11b9907ae0e08dca83cf07046e441e58382371a0eec0771b5506ee0dd8d9a83b706ec6cc41bd837a36320e1c1bd1b1506c66be81c3036235ba0ecc1c31ad5075e62282ee82df31240b741d38652159a0e8c80f19ba20320e7c7071856237a0e6c3b302fd072e409875d0f99072639d873d18c900ee01d817e838f3ce40008f3a838b38bc3b28e30837f225444b8899113606144f989f518c906e60c48a031436315c0dbc07d00f106ce710818b1c4506a671f8e410efd067672d8e5d03371e8462741999c9a063c72740f981f237da005c00b1c0e37dc0cd800b036a070470381991b7a37346ef800b1c12379c6f8419b9ba2322c6e941999bee36cc63f8db4801707140ce81c11b9e06d46e081bf1b6206ec6d081b9033606a40d981b70332002c887910d1a61002e0058d3e833306646a641b7836e355a0d9c1b31ac906a60d48d748337066c6c241b98372364a0cec1c1036a01dc0dd81bd1bc637946e98dcd1b7a36fc6da8dad1b3636340e381b1033a35b46b78d691aba02146ad41c79afa1c5c6bc41c59bce37d20e1c1c31ab2061c6ad41c3833a35720e0cdc3031a37120dac077037e36ba03bc1c1038606d40d8819d1afe36046bc8d6d1ade35a46ae80771ab5070e0de8d8e838306ec6ce41bf837e06f40dc8d90837f06ec6cf41bd9b0e000c6c441bb9b2a06246cb41b9833606d46c1419b8352066c6b941a9836606a46b141b3836e06cc6aa41b7836e06e4886910b1a5d06e60058d3c836f06646a541b5833606c46b8419b8352066c6b041a9836606a46a941b3836606d488591091a5906d60058d3a836706646a441b1833606746af419b8352066c6a841a9835206c488491071a5506c60058d38835306646a3419d8336353c0ce81a9220a440c69341a9801634d20cec1991a85066e0cd819d220e4414694419d801634da0cdcd45033331246a0400b988a34ca004c00919aa002a0cbc00919a6002a0cac00919a2002a0c9c009199e002a0c8c009198a002a003c009195e002a002c00518ea001a0c7c00518e6001a0c6c00518e2001a001c00518de001a000c00118da000a0c5c00118d6000a0c4c00118d2000a0c3c00118ce000a0c2cc4b188e31820c1cc49188a317a0c0cc47189631720bfcc451892316a0bec00b188600220bdc00b188200220bcc00b187e00220bbc00b187a00220bacc1b001505ce579800a82db25e4003415f92ee001a0aec975000d055e4b9800682ab25c4003415392de001a0a8c96d000d053e4b58006829b25a4003414b92ce001a0a4c92f0005051e4958002828724a4001413f924a000a09ec797000d04ee3ca800682731e4c00341378f22001a09ac78f000d04ce3c5800682131e2400341078f0e001a082c785000d03fe3a6800281fb1d2c00140fb8df6001a074c6f9000d039637b800681c71bd400340e18de6001a06fc6f1000d0376377800681b71bb400340d98dd6001a06bc6e9000d035635e8002815f1ae400140ab8d6e000a054c6b50005029e3598002814b1abc00340a38d5a001a050c6a9000d027e3538006813b1a94003409b8d46001a04cc6a1000d025e34f8006811f19dc00140858cde000a03bc66d000501d6003866b000901ce0038669000901c60038667000901be0038665000901ae0038663000901a600386610009019e001865f00010196001865d0001018e001865b0001018600186590001017e00186570001017600186550001016e302800880b316bc0044057893a002202ac3210009012618d8004808f0c5c0024043858a0022020c185000900fe0c08004807b05ec002403b827a000201bc139000100d6054800480630294002402b81360012014c0770001009e0398000804b0194002402380c20012010c05b0009007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1bf22d1ca3518ad16765188c5682df1dfc0b7459180020b5a2c6ca3318ad161600186b08b07064457b44ef89de31622c0c18b02810f6e1ed8c5687bf0f7c62b43e187c2315a1f2c3e518ad12860c884a087c70f8c62b457f831e1e622bec18900f103ae0758c4c81eb03d462640ed81da3132077c0ef189903ce0798c4c8af7061c0164323800a0c8a27bc4f718b101b6001806c8aeb062c3a8456f965231622aac7cb189d154e3e28c4e8a9b1f34627454b8f8e313a2a4cb2b18b1151e46d8c548a8b219462845439642316229ec28318a90a161428c5484ef09dc62a453b83121b02297c8d718a914a6004863e89f714a42978c6283e7225c16a41e79a2a26ea0dec683189d02de0f980b71c2a385c7068e0b1bce313408f8df71bf637ac0de8dd10e12374a05bc1e71bee13ec6268de71bd606f46e880b71ba514e662a88d519fa2362287c339067e05fa065c5fd02d606d2063c0cb018e05fa286cab71a2a2af2285ce8f10363a42160c2c118b11426573897f13a1141e257817e8a0b002430d863e8a07061c4c086990cf1140653a8a7d18c913fe2b28cbd0ac5121e2438d7a83cf079c6ff42fd85fa435227ec2fd21a513ee0f38e0088c311846d3444d889a36da27ccc51113221a21c2cfa9070a3eaa27acee1113a3b8a279cc51112e1d7443644f18d362e3c40244ed93160cec55c44eb9e3e243c78e44e99dde3b847718caa89cf3ea44ef8faa89b729dc63244cd8dc2024c44344cb9206234a264c001073a1122263c70711a51316185851a893f12e424ec5990921126e3648ad50887096c221818489332f5c5ea8c64892f31645ee8be118ae0ba4277449385ca31945ea8bca8923159465c855c8913297452c8c64851f1b7c14743fb8cfe26da0f5c21b043205fa0eec6df0e4d027604e80a31369070662c84ab0ae613ba0dac5a707f506ce0c3867883531dd444b888a83332814500818081f3105c2098c6281a73ea41c78faa80ef2aec68c8ab6801712242488199035206ec71e81b303d607740058077036a070470e8e0b1c3e37446f380f91ba2382c6d180d3189903e66d58dbf01f2374c706870f1b6903e66e68dbb1b9637846f880f91c0507760ee8ddb1bce37ba0f5cde703d637c4702800b1c3d12460ce8e66891339e473441fd833a39920ddc1fd0912079c70281bb03d637ca244ce1b03ce37fc6fb8e191c1a323470541e78376379c6f741bd8362375a0ddc1b103ba37720d8c1e7091212440dd81bd090e06c2248c4611b5112262268db8890f35dc34e8d7888ff3cac0038f2c88f33d940028f6688ef3dcc4c58f7488eb40cc577903488db11b462c90a91706429a236d0a70aee42a217ec2fd21a20f6486742fd85fa3162233d0f1032e43ca0f6d0f9001243ea0f5c1dd1bc207b422681b51b7907760f5846708c20772233c44d1b7511866d18c511b4a020c626445d9eb20c347ab445b98b2128c14b445798a22f6c228c76310c911366d986e11b69112e0c2818d03051126182833905ad111e62c815102962c82221c945137d11064dc89bf0d02052c0c2443b9132225c12d432d80020cb421d443f93c210ca21dc2dd05ad10e6628876318a22f6c476886a886f21ac62844358ec621aa219c9e70309054e62c815f02a62c92218cc5117ba219a083c809020e02940c240e998b22c9c6868b2881bb03740748728885b106c45382ce884728b462b441d90c63142083c805020e202220dc8ab115e096a200c9090eee20121ffcff91ff60cf453f8c56839b0ebc0e641d38b2e074a1fdc30b0a210fae3e48c4e87b32fbc62843d78a4614940c143d5817202f40bf43d3898613040bf43d193e227dc0c240d98e56036439343c9945e315a1e0c5d10956171a1ddcb2318b10eb68438b6321110ea61248407074b29ec540818487272afc6758ac08723159465d855e871b0c0c29183878a36324c28a438395b22b94632437d906220bc63242b794320ada1bcc983030100be0178c4c85fb433c86882fd17be315a1b9c59706e50dde74a8eaa86eb2b9c561437386160dea1b8c6d311190db662a879d11b90da625a85970ab90d9e51b8c5686cb2e5c1a7436392c22e541634361896a0d6e2cc855c85db242436c885305d90b965fb82e484ff09fc62a43518eb21d421a7c55d1992158218bc597062d0d2606b80df0e59064e85d819321790d1e653827e868325fc55f433d9ff2106c7fd4335830a251451b432197ee3004167431f9f9a3f8218ed0410322410a18dd0db06350bde17b90e486370bdc87143138626315a18cc79b0ef20a2a18ac15702be26d210ec21d06323142175c2eb06290c6644b8890862f128c2ae4315929e31620ebccb118b2253c0eb431387c232c41f14311902a206463242ff83260bfa187d0870a4e422217fc56b0a3e162c2d842fda19e176486842fb9736157217cc9d319ba274217bd0df032a4382179c983142e24e449b42ef84c62f12176cc050efa221a172cc0118c90b8e4bf82bc85c31ddc0c042d998aa084413e42d59122341444442d397022e2462c84ab0abd0b464028cf9100d0b3e4ec89db18c90b3662787c719f21f12165cbf517fe3192164c95913910b1e4e58d1313910b165c08b8905463162161cc4f0f8a26e409c825a8583252c5ec8b2285030a0462a424f849e315a13ec27d18a90afe28b8cb70a31)) (q (ReplayFast.packedGroup 6 0x1b2e09e8133111d0cd6627875d0bb6225a050c9b7014226fa127cc57049e092436483348d8b1b6c29d46c1834a157235fcc55051a0a7c13b46bd834a16842ae46bb98aa0a3414e853c843b1dc410e43d997e20f6462b467598ae1b2433a46b98a8a038421b467198b2198c33846b798b2313c3b18b850add16a613385a886db1a8420240bf91c60db205dc0bb017e05fa219c433115a22c435b4433915222c445988ad0866319235bc9e90309085610b82150ca11ad6447888d0ee21b4c12d46b38ec22dd42a146b18bde17fc5e246af8eea223a16ac511080a1dfc37082d48d5b1b8404887268d57238c3ce88de8cbb174432e46a998ae0b9c20a83e48d4f166c2cb89c88d4b06ac0d681cc826325242a1412f826204bc63146a38f561ea40c046a18dc20254393469f927a25442dd468b890a02d422c4687971e20644044107939227340a681068d0b19fc0d946838952129c0bf467d82ce16022d4c16b0bfa032c4e889cd061a16a4288467998ae1b1c5f686748cef036c072872c8ceb315c4a586488ce7061412d895713a519c662c85490ade251c3b0818482af15bc0ab83ba8cdf10ec12d866d8ec21732335cafb15fa0602334c9410b75199e62b86c90ba603ec2c6465b8ae6196a332c6d31132224467b888c83f30f642e88bca83eb07d40fc8274828308340a0466396be2d840c246618976128c25a8c590cbf2f6c5e3465d87b22f1a32dc55f193e159a283c4ad0a0d196616d85908caf0c242c8465585be164225fc4bf097a05fa066c0cd090a11622ecc9ab13620eea1ecc3d90bb23162329c033034e15ea239c47315aa315a328c343068a05fa327caff16020602326c83b18a1192e57f89590b75192662b8ac90791191e62a879d11c6151a322c5730946074a139c5210bca146a0cbcacd032e23ac13940f5989a03d463d80ee8c8715cc19485628c8317f40b485108c7f02040784221a0aa40a4110462f9ffe404a2a0cfd51fdd12567ea8fe888ff3ebc7e244799f0a3e62101cf851f3d07960f2820288ef3b9c77e446d845e3b42233cebb1da1112e75d8ed6840f081c75543999cde3a1a0cec19d1d010e567378e80853708bc23f8ed2845f08bc23c8ebc845f081c23b8eac840f07fc1038e9683ff06740ff8e82836f0624009822f036d06760f7819d1ce100b6007800d030e013c14d802c80f3062405c807d041e01e217ec39913ca27ac1ca844a85eb125417a41d98c5e15020d8c1b11bf607642368e1283df06c40f784671bf9064e0c982fc88eb11d417e44fd832613f231ec47509f918ee84190968c73421484a4637a106425231ad05d20e518ce82e90708c63407c226462d9fea4032313cff72015185e7fa900a8c2b3f347f146139f4a3eea307cfa71f7518367d38fbc8c17087c7c841c79e12071a304cf0b038d181e76f8ef28c0b3b7477946039dbe3bd2109ceb31d8d002e0058ea28363084c0d88dd8842737546f641eda1d207b2102d0e703d907f687490ec83b7439c87640b7816e3a2a005c0b700163a320ddc1db1ce502de30181fd0426081405b81bb1c75180e0ed8e768c03076c73a41eda1d607b217bd0dd05ed0bf686682fc89fb432c17e44eba19213f2243d0c709f9064e852819288eb428c0c94461a13e118222ed09b08b91136818844c844740bc111431da05a0c7423a903a863b0c74824421f9eaa087a105cf53041508267a8820884073d3410141c79e36071a100cf19040107c678b81f083cb3c4c0f2447f9d7211e675484779d26081e73f81ff833a39b20f7ce1103b10676236819d040e07fc7198e0f03dd06760ce8e5e88db37e4233cdd51bd1070e6b481c28453359c0e141ed845207b423390f683db07b487f4229845211b423390f488db07b487e4193832642e423690ae8327064c861446188c242dc23690ac88c3064c860445d88ba42d423690aa88bb064c85f444d889a11d481f444d863a4132111c22308ea40f2111c31d2095088611084752071088618e9046843f087c110845d1ec5088623c8f70843f11dc7bf420b8416087c22e8f60843f11e47b7420b88ee3df2104c209041611747af420b88f23db2104c4771ef5080e101820908ba3d72104c4791ed5080e23b8f78838f071c10184eb1e51080e23f8f368403088c10084eb1e4d080623f8f3483e308840f884eb1e4907c623f8f3283cb087c0f284eb1e45079623f8f3083b7076c10580b71c6e080a0edc19d1cc507660ec8209040207c471a41d9833a39820e1c1e5089a11840ed81c303b2121a2fcd0b10b3642ca0b2cb010eb6211c2ba403b985630b462a85610ace06b401d4141831606840b2814089b73fe47fd83ff09b517ce000898712b624da263cc551206131a2f6c5ef098911260008448892f2f6c24b435183160d422f4c189012601e216bc00105ba129c16b45e7831201f41d0807885e70004179421d842208720e5c1cb189d178e5ed8aff178d0c560ab815f03ce0c5201ac40b196e1032015c02b006a10222eecab919d22b02141cc5504fe327414145db98a221b466f886a801324440048b9915da30ea18ccb05063102b60c680ac8ba721a462845cd90ce31422e0c86d18a116fe00389228b7b1f3c62743dd87ba315a2ddc001126d16e65928c58832b065460e45b3800a25ea2d8c1970c7103c60788c4c8b5f235462a45ad831a) (q (ReplayFast.packedGroup 6 0x193c3f848d3959e2b241ee48d18302098c4af89830b75191e3238c54919b243c44748c995f2300c5e842f392a20bca323c8fd0c8d05762738fb2814326fc050815d03091b1638086c487df23ec1f748c78736030424087f49187123404a840491830ba462c48bd8efe1df428a48bb823604746314659873a0c2432c48b992061aaa3fcc0930bcd1de6314861f178d1be660282ee83df06c40f787f91bed18c634b868487b7315c1ed8cc107b9182e5738707156d0ae638382b8831f063c0c24601971e276c3c245f98bf21be223ac5f908e911ce239863084431de4239822088bb17e422e431d88e60c720e2c1c50c0107963b581e484131dac104420b8ed6082a236c76b0c1506ee0e281ba816f071405b41c3838a070c236429b838a070c14d419d838607140ce4207838a070c10341ff838a070c0ff41ef838a070c0f741b1838a070c0d8422f838a070c1178ed68427002c109463d8bf218f20c9c5f9032513f62fc84fc88c317e423046358ef218d2319c7790c65088e2398222889b11cc810844c916f1de482c48b58ef2416a175c94d05d6315a459c1690b0122c63808a19156d068e0cf81a302fd22b662b82e908be0e6c1ee44cb89963152444cc570302222449f83c8915306ac0d6817e9147158c65085669143256c3c5489f8b3a34242c648899412282c0c047d597b21f5243dcc4f0b7a33bc1f542fd9f520bf47d548738b42069c2ae44278d362e544e4441f883e109c631486d81063142435cc050efa223a434cc5708c60c4a433c903101d218e57c86630add216e327818112862cb242bc64f105e060242acc55034a0a94142484fa10e208c844484d838607140ff850b06ed0e062af8ccd0ac10dfe1bf838118c5212e4c2884595922ae2344c6890cf606ca1c2c3851f3a3e047c44841911233fc443483f92fa26040c0483d907a3142419c8990da6222a418c70901e920be62c8bd912860eea005c1c51cd220bc0054779a09e12ec82841c5989e0714628476b8ed61de462b447388e63132417c1bb016d20b638086d90a7520a638286950d09209e2858e6a904b0c2c2cb8510808b0a541148544805f0114017857a90472dd45b981849043314444c88210f5513e6628889909f2208606b888c902311ac2388c62901b2b3c23185dc900b1c0436c87308d531e84354818290072bbc571840e8d671acc62c48018e0a1a540d947fb9272254c2dd47f99c1a047c70547f7989a149429183d7048600bc07a47f588c611623f9cc590ec21fc64a083ba8fdf02a404281808fd71c0438281808eab1d5462b472d959e118c55f40998e5a026439347e9980e17fc20746e58da61b923f3c5990ad119b662888970cd91f9662888970ec210da3f1c96116b115de5c185768ba7313c5c08763059915de2bb8c58826b151409a85d2860f0c1c2c847e190261dcc40347df86fa161238dc3d7057d1786043871a8b9317842e485c68fbb1cdc39a8c648e97037c3a547db90261dc4407470384b61c0c0c247d990261dc40e8475184b61d423ebc25b030a251c4df47d595f22f223e9cc050d5d1f3e3bf81d08e9f1d3c4df47cd8b3627323e5c9dd0f051f261c481828f8f17c42e341cb989e204c3ae81cb19ae16f206dc0df01b61eaa3e2c56b18c51c3e62a82a50e1d036e06d80e50e511f0e5ee85d28f83204c0c243ef902a20221f6c3ef07da0e1a3dec93b0b75037e06f80d70e511ee683e908c8f6f058429282be8f67314444c86c90f551eb67f690028f5731442e68ced0ba50dc612d843b06e11ea636c88868363379c0d84747837a03b2114c74718a1070e11481bd03851e9e7c48f9c805703c4076802b0046060a3d2d08716ea42223d1c0f1004603b23d0cc5701021064189442b9ff210ac7fd4799a0d241f2178cc57129a3114178479783b608123caceb71d7d1e4e15682808f131dfc5ab830d0f110e967fc83a51ff51e4607d80e10b191e3e628875d11d210da071c36701c60f223c6c3090a211e2e49f85ba8f13179429085148f0f0834107817e811302240564785939a343c4e747838d022e24374478199ba0a623bdcc51112e1d0a37cd075061e18dc83f90910df11de67a382eb1e9111ce811847320491dae7a3894d1e911bde29086f68ed3252c596476785260a3463147538ea615d23adcc070dbe0a3c084888c8e3f225438f4755928a26fc0ae83668ea3061422189450e9f335c4de474d95de1a6c4e6474b81ba16323a4c813101e201c0cd82fa8d5f225c35747478ec6313a21acc4f052a10d46284745810603b23a1cc51052a10dc3ae8c4e824f38347058127025a060a397c57503011c961848386826f04dc21b4723855e16962d285288e430614124895514ad1c7e44d8c648e3b3fc4803471b80f615f238bc33b0d791c3e0d2827c8e1b165c2b342d9854e0b62385c25b030a25544e94703928e26ea37fc54b013e153237ec77f110d1bee67683ea8df318f423082f7090e076c18d82048def147c63146f58136028c394421d84221b3c672821c8de722640c246f1855e318a377c79b0f3e0602376cebf1da91bae4ee806900d60be434989cd1736159c6278b8908811ba64dc8d0913751b9e2cc86c086c71a6c1b146e591322232371c6c91471176e08285da8b27147c2c985188dab226436b888c8da32bac36f869b0e4d1b3e3b88897111d) (ReplayFast.packedGroup 6 0x2752518c8b71f4128be0bf80930809108e62b84231a321672473cc5715920d9a414c9851051109654f8aaf0e4d0e5e2b984ab1145048609083970941063e2128a7b031d0b9e62c818305ce0a5a191c8e704ea0c8c0c148c3861617f44614a2d8832022c01a432387ae0c8a513c7650b81288604a8406943f07c47758f00940f0e740bf4407880a3304203476b940e2f121f2c3dd00620f920f8c76b03e107963b581e484031dac10046098ed618220e3c76b038d2876603883b1789286e18582f89417315c5ee83c8940f340c5e74a018bee03e20c7c18f030527fe436853b109231423e6c5970f9927ee62a82a504f927de573810693e3315430f885493d724243be86d31081279e2dc8157027a061228ec16b0a3927962f785ff1799272e22f839b08b1271e15b818b1141270613386930ce526f65ee89fd179126be19d85a1069d0a2650182888f2b3bbc27484f50f2923361408347119926b621583a500060f5a221c25b08861a0437449ab8a6a14dc0c1480b8d26202a074c5770ae603a242acc5510aa321438749579312255a4d3c5770ae6150a472c53711c904ee37f813b0a991b4648486d08d33262434c89c8817f20d462a88fd0c8e33ac05f49a595c6267a4d1c9090efa224a069cfa91f56034c3e446eb8dd61d424cfc7eb0302261455f45bd8b7a335c2a647658eca31422a2cc510d8e21242a2499d8d26205c40448b99856210c45c48e58a6a23924cdc03d0a3513de2cb851c807f00fc27b4999902e19ec2aa499390261552397c05f00c61e6c3ac87770e5d263e0b58900923b30ac48e498d908e21240c043d19f520f447d549818eba225c409857e8ed73c3c4768f0c816f1dac05b897b1d0902de05b8e9c92f73a3c7488ca51cf90e8e7e08fbf0746281c62b497998a22f6c2a2472f8c9e1cba39fcc590ec6252c39cc5431a420eea07fc7390e7e061206ac0d501fe060202ac6df0131012602a804907c51c3625a870c8b7331642dc8d0b0add25de6288bdd10761eaa4bac1b50b4e0c2c6638512896707ac259858092e7401c4ae890492e3243c34d8808868f31541a3828085b30b6462a45bb927e06642dd488f980a20ec35786f3111d253e38482b7156d253662788130ebe15320fdc3a31406315a0fbc1f703f609d238bca0f15c62ada303c6250e2d180e30386031dc23b8c76c8cab1d9522d662c8bdb07751eee6288bdb0d7119be5e38d05179d18d63148c2b04fd04c662c8819102a1eec4098251030a2db40984335866a31421b6c5f506d918ce3378c50889b113431a4209889a18ca0f8c1f104111dae05b8e9e8c6b22d431a431d916a41ba10fc31d1ffe4062105c20b0ed6087c7c9491584163e3a45bc20b1f190c7618e88b68447407411140cf819e253a476cc4f11da3142325c13f0c95216e5ec885a897f01ac4a64089802a12fa00fc01f01112286287817f0a0e2452431c86318b1215e42b8c58843b20f410e46678cce3142362c9f90d8e1b12414c79f1051152e5cd84a30acd0a564be88a084530a54114854a8e9b12043a646b78ae61ada32dc0bf18a91956509864a8ca70ccc32944a7894e0c2432a44bd8662196a120c24118b106de00681b6875712f41d54659865e12dc32c48db94221b12281ca1711b512b633f850285bf12b41ce82df08910a161428c548cfb12e433e489f913e315a4b7c20f019e0ecc2f4432d894e0ebc184832c85e3167c157850483af075c1784399838a0e624b6c90f11fe09da31fc63f189925ae3148bca92d3300c5e7496797ba2f2a4b2c4b7097205fa4b1c7c110f5030e55f83930502030c626495f8ae6157a4aed01b044525364a68c5880a301442bd44bf897e0c1a4abc699020d253e068817e929b198c3b085b89017205c40547538eda1d4a49ec2110f8d23c641d88f081d703cc64280ea896712c4259817e883b314420e8544819331444768763083a0112062c0c5019205fa239c4730c6524ee8018937916e405c18e493596d64222276cac909d91f0640b87c09267289451383ba827704ec0c24931803e00740938c4c8c5f3ea465f8faa844318bc1104379930a0de2497cae7125b1a6c4e646238c4630bc62a492b95ce1c9a494c88d19e6222a1ecc3d918a1107667f841c824b1bdc092812b07ad249e5dd8bc10bb9249676584f512473b5477543898b32145c65b88f483df31346f381ee86bb3ea47d580d306ba0e240c18275010e00d2044c2430111248662c875f0775247e62888970f55244e50886dd0a750eae1d582db064a0c1a081cc4d0166040c07a44fb835a003419980331225046e08d811d09f6090a48ec707122d1f162b887c489d33bc42748ecb1da9246e6288bdd0d92107248cc39f0bea0f02142c285190a09f248bca0f15c6143248ac305073a1952422ca031089195e25b8656922705fc1ea857a8a071e7c281490b818a241a15cc2b918a91d963b28c4e920f02442be4905916a41b2321c5a10c8524062cc851091eb166428c48f398ae0b9c1ef467d834219f2478cc0717a123be2058cb308110f7e62b83e518f60f7a023c0470716060a473c2e7030515262a48c5890db21b462648e59046000c0c145498b7233bc2a448e1800610940c148df97ba151246ec95f0b75236e57f88d691b32ce459648d7930619a229ccc551086238c29c48d5837a0b323f8cc590302)))) (q (q (ReplayFast.packedGroup 6 0x26141fd4159828a056400b407795ce262403b40bb8176119422c47b9a0ea0c3c3dc4b4d832a31925a5c3790141069e2bb85668343069c0d0482b905612225a4c11d0941118684c846086fb0df41f54935926a421a095c689030101b6095806c968b17bc4124b439a3228140cc837907f52af65ad8b5d15792d065648379157d248e75f8923153d2cfe1cc850b145d2cf65c28566834306840bf4b39890211622a3c84311c6151a14acb03052916be5e58d25178d151e2d78ce70a8d2bf645b8afc965f07bc597488d8dbe223259bcfb708592cd652084f518a1070e62881c309ea2902597c399145d2cae4a589b6866f0cdc1824b299f2a139c1d14b2793c2278a200c8fd0e0e1a6c2008a5512052c961988a8c9647034c0c683d0924b3afc492447fa0c231643138ff308fd2c8641d89bc88ff11cc23f4b1f8d3624aa4b9c091006907f6369889083db07f40f64649927e192223fc97308fd2c762fa823f0b8d0dd6615837496371c2405986d0960f096c583436395d60d8a58bc69b01b110c6436843095231b245484b1581ba037c44f4a5181c602841b343758e0e0dd2111d0030445240e4818ae714a12c365738426961324547d04b078d26273a52fc771112e2c1a426c3d310991b8e52f86e28e17096c38586930f0919ae33588d7030108163848ae7157d076e0ed820494ab29544954b0791223394367481f9c1a03fc705481d903a207c6324b0583620e5257ecfa115ef3edc5394af58fd61b42509c0ff0de61a44394412f9c1a04bc70548e7873e03e420547bf9fe6401a397c30d070d192e10184e71599185656488e719be168a259d08711ca4222098c68f1011027e3df809f0261005e00b8013096516ee4c180670b75051e0a38a130c95182603388510e5d13ee008800f09f5082e304820a838f071c105446d8c1211b217bc1c708d907f617b81fc83b70bdc0ed442d885a185253ac42d1fbd29ce2168fdc816f02dc53a47c39d3629ca041cc510afa179c04187c318ad17a63c385e8950b340c54247918f22315a53dca7b18ad132e2658c548ebf1d7c6274a9d953a315a45cc70711712b4625d86290ac912fe03884be8ea710642fe839b09020234185841081130044044401f803a007a253ca0515a10e763cd8752817f02fc62a40d5873a129a047c08f01a92bb67068e0b15da049a2edc1090bb52bce4ee869313a90dde1bb844a8327118422e819294ff303c36f89090efa21023d6c7ad0445199e7da8a7e864f1884193415589ea3baa09acc5102aa2a1409a8666860f17f41858481060e0cdc0e64af184b624ba53dc94514f6239a1e4c3d90ba20f2223bc6650d5e06120d4cce10351079623b81e495db001407f427798aa0a1413b80bd03d510ce77084331dc52ba618e907e864f12041938a9488ef13ac23b4ae592b6109a570cac50e3d05760ae8a7e95bb3e7456644299ff23fec210c4210852318a56ac39b01f200d2207c39b01f2103a525c15f149504a6094812484033c1410049aba10e26ac8444a2f9d3229ca0e6c1cd145d2b4e15382b2860f0c2c0e68307145d2b463638838959b3ecc53f4abd8392198a0f8ceeb03e1241e56485dc907320e441641f19f3a3c040f88f888eeb1dd45b08761112e15fa063c0c7120d2ae61bb8ec089d70ddc233418f9ff23fec215818e863713ac18d4a819f163e720c7ca81031d2aae49b8f8920063e74554cfed154b3ecc53f8fd895473fb449d4a9f9e0207c22c8c3771d823b52182c3050b212a764a58bd901c51d7e409875f0aa9194e1db865688370134058865284db106c136484d909a05fa54dc6c702a92a561d8846501821162297cbeb17ce3192265c9030996340429743a388f20e8a549c14f02960d9a3c8cc510d921e443d54837906e20e40c04a9194be227a228cc5117da1142021c27d008609fa333c6670309254e20f80ac8f7b254c3de4a8d8762119434545758eee15d23cbc90f0509064e0c984eb0f2d23867fc8ffb085623841d24a4b82a2292a543c1550f220612542c84710922222541c69b0801270612d89c09497273c66d89d2946b27e456f8abe93c7226444b871f13c606123cbc2f706361e5a426c23f0891121e243831a8bf32b8c55f44e9949628d4426447f89d217e21d1c3a308fd18561d18614863f0e8c18f41c3946a292c0e1429b946a292c14d419d946a0672103ca351496081a0ffca3503fd06c651a81b086ef292c1bb422f949628d411742139496084a005ca4b00163acc76442f789d20bda18dc4e9063529fe1d18fc894eb292c7584a7394963aba216c3a31f9509b6216826d059d1bce44b86f282b7056c2c04a7191da0d1a011c02500461282537c9ab031a208a536c77f10490086010837a94d709d462b498f8bfa263a534c69b01b2041a533c50f062d29962fb838c94c30c242044a5b891614a252ac6d91311294606c89f6949f252c47349679406259a526c62f1f2913a686b85ff21b107de76d84e883eb07d40fb80f8826f04f409b4a4b9d4a20f47534a49954e2a4c1b34a47920a41fa4c4c98713120602522c25106cd070662c82e90381290623b81e480f3024c1d080788bd305fc1ea823f0bd1141e28388a90abd088624a8220881b1034640840e947b20f46838c550c52215251dc5770ac128de255861d097907be0f78a359ba21c246e94a3395ce) (q (ReplayFast.packedGroup 6 0x27bc62b44559686315a1bec37d189d081e1bc868480a32f5c62a4011802201420aac20702a9114e0358b068843188454a440d976e3162205cc2b1089101657d8668879b2bec42941598a8e3152007c00f02b10ee65488c56840b0304102436d949e315a00bc00f002d0bbe5e68d1d178d0a560408b9a84f30ee410d80b90bc109be50c882c83470edc0d1426b94ba315a0e6ca09052906be03085ba82eb2cfc62740ed837a03b2057c5fd0719023e33b834916ed00d65fd845508a60d141a18bfd0f0e1c3c19d898b0d362b9c01a80af189a01840328ae70d36023c1a2834317fa1e1c4c58175061a1a9c281827918b22b242518c5700f20bba0baca1700c20194573869b011e2ff41a28343088a114c227845513160db4353850304f2316456484a318ae190403c8650815f02bc01a85fd08aa114c1a2834317fa1114227830d02ea06ac45481cd141e28fc44f8c4c82eb0c34573869b0f0e2f5c13e890f17f22e4a057c9cf058e14245cc89d713ba02bc4ee89d713b22b9c34d87870e1e06bc4548c4f031225bc414868510da05d4436890f11f614f44768c510eae2634135417584de0a9c0ba80d90eda0612137c53d11da0f32057cbd704fa0d1c4878b9301b2061420288ed0312029c0578651097222cc3b2826e880b313c573869b10521bbc0c0876d02e90f366288757131a09ba135c49910c905d648782a701b22fa201ac08f17fa0d141a1844508a6113c22a8a990e021c145568c4d006a09e4186836c806b31346278aad0e0a1c0454c869b08aa114c1a2834317fa1e1c3878445089e1fac377818b0ca2024c4b787f910da314462b8a8514161d5c0cb8bdd0c461eac4a287910b1a23b447481750f8214f448789710d0e2e64244826b14ee00d21b6c13f12b21e1c35d85fd081a07340d584b90c820d1c2c5829318a2165407c84210c2a315a13cc06715ce1a6c1a2834317fa1e1c22a898b0d4e140c62c84a304f20bbe32888a902d222cc27f84d3057d09e64b787f910da314462b8bdd1111023e5fe833b068a0d0c2228453089e11544c58363011e17d419d834506862ff43c3844508a6113c22a898b04f20cec1a28343088a262c26181cd061a2c3213cc5c704f222a46278189012625bc20583cd18ae280c14a8b9f18a109e63c3827d121e1a6c5738427061a256c0e6836d03161faa047c69b15ce109c186895b1812243c20287870e1e2e5434d8ae7084e256c604890f054e09e42ff86a10e021c145568ab5011e0bba350c0d913821f84627427995ce27dc13c87eb01b110160e6840503161fac3504c098f0e09f44548c4f03122e7c6284bfd97fa31546158c4f0a7231425fec70718a92fee62888b9189d2fe63508a530809227e4b78079113e315c5ee8c5097e7316457c8bdb0ce12fc62b988a297df15cc283435b978e12ec1ad41a183420d825f5c8e318a12fa63e081d097cf348c5e24be5813206125f1c8a90ab92f8628d8c950a2d2f7e4ee858494272f0c09d412992aa0b1a092c8971425048e092812902460f5a37fcc4f18a21d8c41d88ed08721bfc3794bd9822e18fa5ebc2a70f0e09f2393c41907c10c2603e890a85af0c2416b411f8e4e047c3994bd595de12042864bc398b21d8c5ed8156977b2f6c5e44bb78ec62f6c2b7487d9a0a21f421b4bb1985e3152228c45118a12eae2bb855e9743066c2af4af192fe2bc24d2c50f06d1266e4cd851091bb162c2ca88ba80bb018402e805f1349214e4a088dc905b214c4164b9f90520c640c04b63907a08441324a9d90763014132411996c6060a01ccc4d00720464077415582aa2a7a490cc57159231645ec8b81149e2a7449042c995be0b2246fd005126d010602082428c47237c628460b8f4609d2263c4c718a1094e628861f18aa1874311884312fe182c50b8252973b1d8c45a48d1941e234247fc71f169923265ed864f17a1131e42188e308ad094e57388b1098d09365ed88c8803f007c126825318c5232650788c8898f131c62a46a391fe2102263c6a3098d29163bf888a93df122452241378d7204dc0c249ed98a22fb42a2864e889325fc22141bf93de27b40df41a389821122028c1a300a11e5675f8edb0f291a160c087eb0d092e6e20c808b022e02b25cbc2e907cd2e4e34d892a9723187c4b5422f897627920aac1ef038a3a145178ec1045e05546284b8d861212dc4c74b8b989e1e740e5489f90da01f444f4b898b1e15825c3c4bb09562f22162c59905892ca625185990ac928167c08b288cf3315c502867888d311a4626466992b619a25c2c4b512012e0e2858c4e96ff09d41ef4b7d980a1b4c4494b7798a22f6c2e649cf93b62e3c4e74b4d89322d3239fc73f18b127be38f89ef037d2dd65c08b2a96c70f5c180851a8f932f643e44b4f834a2d3a3e4c64f178d0e3e1c787c896c32b241bc85dc807f00fc27746ad808200f40f440b1816215ea1d7c6ad0bcd0cde1d7833696bf0c7c30b4b599702215a294c2bb0a51114636384508de30a7c3784b439686294252ec9f917c629745274b559c1a1d047054b53902e1552127cbdd049d24864a58bd91656028433f864f12410df652e837c8e7f2fb439f4b5197021d8c160473f98b22e0439f4b4f8c4a15823accbdd0b5d15a662c8b810eb22c041604533834a18942b444598a6614b4631437d94b20924340837c87f7) (ReplayFast.packedGroup 6 0x315c046818d0616313c3e08817102625141d48a0315920d9c5ee8c5092df0cec18584a3141a165c312896f114620ac2688337115100c6240808d09460c2c2fe803108222b6c3128a2e95b7313c62a88b918a128be352882a935f25bc45448279572209c1cc41c18eca1d8c62c85d1038125ee32883608f8718944d741ef83de28bc3e1897b072929d66288a1f09e9191e41a864694e72b6c5638ac2942339a42334a0d8b2e2f823b4cb810ed122be22487510fa22e6a2cecc5717da1672276c8af0e3d0dee2768bd506f5194e47685d28a0314043e044238ca62f3207dc39509d5038607080fb0845278e59386f2927b252c56489be915f27a44f148a795be284452b470b95be1c2a298c7070a6106c60d88a2f0f8625ec582458398123a143e18b3f1cd62c121c1cc4f1cd2142c59741c78426071a072c8a701ca03ec4578c650706160a48acfb914e5231e7dc8a74885b3ee421648b7922a3e8a306c8b70c19230645b8fa28a8f151c76148918a8e3b12005c547001502de05b8ec290cb02dc76244e9816e002a225c4e90895119e2748466873313a476041ef83de0e620e2c1ef038906c60d883988fa315dc2cd8566842b01c43e8417d997a08520bcc6250d4a2ce20bbc17902ee05f4167897f0e9d20de310893c8aeb20dc2ba485380ce2bea3c5c0670f150a2e3cd828a8c930cec46346158e0218522ddc39b11210c965ee88c085bb0c9416e452b873e14aa229cbd918990ac615888528657219462c401186560042184c3a10611101650785ba876701a422940eb81d6313200ac3b30029067e4be8404801f067c007419998ae20a40cc864903010f364c18a0d07991f463e0875d0fa1187630e8b24966b12ec373423184621eaa595caf91539071e3018b2a82eb313c45c81ef038a02dc77c8b35038e08040e280b71d6a3b0c3ca81751cd12cae59581c6981306c40e2497582d625d2535cecb09ea29aa07bc117010203da5fec0b700163b143014b358016180c75a8ec28603128c18048458b92211214dc29b166924f61d8893c8b7b16f4627480b972a202a10ac2150f8d2fee34089b8944f21b45134415882a315a5fcc7fb0de523ce12d874e882b10544794845908a1f142b24a91937626e417588d29123118c54844ef91d216fa1f5c8a9050904f6099813d11210a4662787c10f3a238c0e581850d020a441f587650aee13ba5bfcc57073e2dfa5f9c3b104a92fa62bb8573137d274e2cd859713a5282e436807d1416314225fcc5917b62be45f981851a1612fa385c97f0e152f8e25d84909233094c48c4bd78bfe17bc5e44a3f8b3228fa2bac1810eae15d25e6c61f17c5199e12984b50b8d11e65668667149a11e25e3c1ad06d12ede4848777051d273638086d9163d264657181dc8813262c19d8672810f021c204467384b6099c5ca86930ce50d065738340818f26444d089cc802b005400980c6968b1dfc3be8515896a2d1206ac34301a9058e0b185250a292e764b28824918f18944634b9b933a33cc4054b9391da238c29e4b6d83b618a40f6428b8eee0a2a315cc550d7e0a7c5e3862b050129de7fc8a771ff52d0e15b86f8911b301c4464b3f9cfa142c56e4b2b8f2a080239bc7370b592c362c5859518c52c1e57388b08c2b286430a43018602148c5f048c3941e07ec461460f873e05fc0f583088c1b18343078a4d1f412bee573895b1312272254fc5a113810e560f7839488d71b7c5758732885f315c040842f08d60f8a045c11701160452492cc551df2249454f4add9d0a28ba54acc5701f20f7a548c0350d15047e626811f01e10a7614e82a918c51ce639c8c58950b1e74627437592fe0dd253cc197059d210648486df108129ae76c8eee92232da45b78c6491f723ec4888c6494bb1dc44c04a4f9f2a139c56e41dd921207721bdc40718ad08b6116837a920730ac38b482b8b2e0cec2ae47e198a2210c21b45318d36240a295c5d104a909ee13187e082b709ec4154145828a056a08dcb810a85042608d852b0a6222ea082c10502111cbe0cd855c8d53315c2e886a88e4f315c04087268213042421b472b93a2099c39740d981b21cac05181848aeb1bbc2ba48c198ae0f645ed88c107b528fe25184fe854715cc1514a1b8b16147c5f04a098fd60de455d43058b2e12d42f642dd85ba0c1212ac5ef04a9037634d80dc935f06944d749ef82ce0afa3cbc67f16e90916347881704891a8e35187971081273e28786bc9383143c2ae4011817a00cc008497183d6171a4b4ca0f0fc124961088c511d6a24922d8c2930b6106565f6889b14f22db40ca493786061054204489f921e23f414048878aee166c2b246d58daa096a439c39f178d0bbe3278bdb05dd14ce198853290cb2e043fc4853891e1412422c58f0b3e318a305c60b07c11f2650187c8907f2b24595482d861a286a38dc4a30e351a3657582f88453313407880f3037a08a20d9c67b0d1a06ca3c5c83f0f151fe65ce8c588fc3300c4b48d0317891e462cd89c88edb1fe445044ad80c2017c3f584ad189d1c3e49b833d20051b3662a878710a91b0e1cd87f48d432ef462c46858efe05ac4434677867e21ca334c599096a1592311c4b90ab9185636186cd0a751786185864089d313a462745bb803a00640fd8a0314d623ba2c3c2530781151e05b81bb1cd112662bb85868913))) (q (ReplayFast.packedGroup 6 0x2fcc41e810712fa12d4000815904aa314417d81a102b20ec42f7800104a612d44b880d117e6095417d8c51107a041c009897d019a285c23481df02b2094c1d880cd08d200045f982550bde12d44b8848500261a740be8c4c83bf077c12983b1019a118c62641df98ae24fc5ee8c4d01c6313c16984430ee21dec44f82d083431a6c4848ae7125a10ec35a8ba3189e0b4406d877104b505f6068857b0fea06f462b8c4f05a60aaa0accc4f017e314209cc4b5106e31546288c4f0f3a05646158c54820f08ac25a8013189e17bc4be825300ca04e42db85d118a2315c626883b140624fc0be830d0f162eec08381a51652133c1c481e3050a23f438386aa82fb24041c381df099e2ca209cc3b1000204e425a8c4f0002094c1d885ef02fa315447e8bf3107a25f4628864711c603841138ba7175e13e412d81a115321d3a0d0c2eb128224e4148417d896a1b9c1a28970820f174462b83d918aa041c62787b304b62b243a74139896a094c0be87c7042e0682083cc4f18a21d7447187e102721e742de40e1989e238c5c540678aee2ca2009c253066215cc25a80e10476152c00982e918ae280c175806500ce314441d8bdd189a2a34210898915de1d3434d8909139205244a8825d12122a645658ac5152e03645e8877118022fdc083425d81c62e844fb4107903a201a070cc4f189a28dc198825318aa1e742b9854b06622a3420040138026313462b85d1074e117c1ee8331096a094c000807d01c222a44af40e198a220ec62b85d1074e117c1ee886d07ca15cc25a8c55189e2fac0e084c709e610742e082971752226400182f30309004e6268253096a0cc42b98013146e2e842a5898701c2187429840e198aa257c00082550a55004e2b98331096a094c009859b0acd004e627806500ce262400980bf18a1004e198825300261e746268573096a08ec30e853080270cc425a8253000231540838253066215cc62a854b189a000400983bd0176261c5778c4f01c204fc34d89c8820f22a44af40e184a612d4198857304762e841de8001002602ec57789870436152c12e89091406041c07180e1151a2a641a48976820f1a6c083425d87b22fca12ac21b115108ee0d287e684732e043f842039f16080a119c23f04a908ae5ca80650d36214a113cc551086196a0dcc3a1140d067625d85990921064662a80b30f2504d662a82b3194214f208bc5fb056103be2cc851c81cf250432a40d3a10e2dc484440cf83de2cfc73540ad861617f42468a20811b39f42c1407b95ee24545268f9c80af00440bf403198a222e462740258632315c5ee8199173e21b400089ae804323b4471827e803317f418585970946286c2f08a0d04e601ec018801909021894451831712de15c426886a5035a0cdc183878702fe033c507809302f21044234805706ea0a7429e80e718990066626803100f60c2c2518a0d00320f5c00185970bfa20943bf897504e6286c0568c571592280c01080ad18ae2b244bf8de7011900861b788a300421a6c2bb8571068225fc1ba8205189e1c142ee8c2d184a1cbc18b8025121e0aa411c829d04ba0744278874902460ea4628819101de2054297849b0b190096627820518ae31445ee80d311da072c01240d38a7a08ca017c1ad005d02b6018807b0616128c506801907ae165c2f082df00f20f54454802f114102362fe89751cfa12346fb85831122128c18581630b2e0c04093819d104e07dc0058603091611ec577900f006201ec00c80d3170609cc50685e10bba2afc1c9909906de228c61687091df23e0426884d50f8a0c5c17b82011cd21aec0d6860d02aa083c10887871f123ad445090c50cae22dc14d8fcf07d22cdc7fc847e8063165c25185e100f6143c01880b9189900c62fe84a3104a08ec185859709461784506801907ae01ec28785fd0616000c19d809306720cfc3c383291316313403c81b918ae00c456485dd0682313c61687050a7a09f44768c510336072c5ee80258ea21b2409a4021804a008203dcc550e0e30ac54284cb18a1006600c8c550e0e30ac54284cb18a100c661587071316240c1bd40198032313c45c8c50803300642fe85970616128c50685e1104a058c03d857100620b7c13a8117011a186c6268081024602b41154117822e22a403c8c4c822f270403c8c4c80630dbc7c08ef90bfa25d473e800b022e37dc2c188910c060bdc03d8c4f0a1639a45828ab903ee08043068fcf063e00c462b8ac90616128c50684d509a2403c84c808d0b2e17842028c4d0856165c13c8226885743146f3842b0c5225fc2ee442b9f0224c421581551f1222dc23f8eb50535108e19f8bc6883f084448c42278a1e108a03dc5fd00620c2c2518a0d0b2e17844128a1b11460ce419f850f189a17f404684051146262c2f083d500f601e462b8ac90bba30b43c38227052614f411d42278f0e1aec046841f0552089c0918952883f02342fe8a5b0246107c056822a88ff3e0432582031fb2245423f436f8946165c1948bf0822f165c251848d189a02cc153808d022e04541b78c4d01660a9c433859718a2313c25185e1091a023408b8115009e1db41858a0d0a4e15dc2fe818d104a1dfc4a2436f86de228a4a2cc571592260422448678bfa128c41282328ea702041ed4031890217f44ba869b094620943bf803112de315454288670ea6) (q (ReplayFast.packedGroup 6 0x12441b082850b9e262c48782af053e20ec02c83e90a6620ec62a81a5011e187c142829f055e243c1b0898b0cd215dc62b839f0bde199c2e7858715ce2f6c3b18bbb175e055c195840d0dca1b2c175842b0b3d016608d8bc117660fb440680c1068609fc21c8045087621b40c98059009203e424c83e303ae16220c9c8f50e561a1434b86d90c9d046e1f4883b18aa0694047861f050a0a7c1578361131619a42bb8c57073e17bc33385cb0b9e161c5738bdb0ec6055c195840d05d6046c296845901f2204421783e311ca21b40c9411b87d231540d2861f050a243c29985990bde167c08d877b04fd064e44c8b7682371c9428c816707a9023e2f783e918aa20f465482190436089c0d2866912f625fc2bb8ae7011e2b245018bdd124e081455f8ac10f662ebc1ba88970ef623343bf876f170a1fac18681ae811f0fa462a8ca9044e086c10c81a512f626946f385b70b8a3be41088eb50b1a02dc53582011f023e5451884f51d96084c105860d09ce2cdc8078669096a166484c883d0bde41d462b8fd1067a0ddc313811b18ae0fa462a8ca9032e16dc2e282190436069457386690aee12d44bf897b0b32084441e876317b60e1c1f6832b0ade0c04175819107be1064047896d03261b2c44b878f16d22ebc5da82e5158e17720c9cc570b6e17141f48c55195208641c3821b034a25ec25a897f134a2b9c1f6832b05d60f7c20c8bdb060206443b186690aee055c2b78211107a17bc4b683f30b3d046e62c9061061e046c1d487b70ae211cc7348637024e07bc49283491fb21efc4ae8a472122064c3dc906912763fb42a08fe5140a1b7c6038a4108ce37dc05982ad091e1afc54a84d111ea2424342408f8bde0fa462a870907aa1c943c68b6b16e223943bf808f10660bd45d78bb514e50fce2d288e487db2f045dd8b0115fe1fac55b438798ae31540d28669096a17bc1d4857109ca13541ef8725070e0fb41f983d507ea1c8c35f88e68b4b036c3fe81fc8b3f23d43bf81fd04b6167c0c2430198b21d8c1f48c5519520694334857707760bac0ab856f18ae0e7c10c821b134a2b9c25a822712fe20f42f788ed086a0c0414b843b159e2fea2cfc6910e55163e1578a948b1b06ec73445839cd207ba04dc09b027a2f92180cc5711da032409b886d00061a441f182750a6e05841c38301057d026e44c809a849b2634126442b8856239217ac8f9121a31920ebc2f503ad15ee3f5850c8a7b288c48f80a08a67315410889f08a631c14318452f86e21e12294c1bd01d504ae3f5812a844f0694113451d948214166f38466891f123c2d240a5814a2a4227ec5d1172d13e60df874e86bf0dac1af8b4889e313441ef437d836239a20adcc4f06fa1d740ad85bc89d3117c0ed44a9a0d212a2265cf9509ce184a263ca2914561d3a10fd003043d0c7618e8638897f241431c44a9920a4202252cff3201112767f8862c89373fc4804448b89d21812005c00b0c09084e1098604890f13a4301447f8016180a238d0c50c7911a686284fc88bf4314243441d8c16315a10ac07504290e4e2ca8392880b261c202417b883a31620bbc17b02ed0e9e30883a6805f0cfc017444b8732112a22ec19b17c500464248614801b003400841a183420aaa1ccc1ef07310e162518599070911263d987508523198c148818488670c7c313441192b21042215c42f08b10d267c08348883b25245b9854288232bac4e8425d981e097436a440595be25644ea44018146278a1ffc3d90fc90fa645c8c4e87cb284c35b43c982a20be21deca2b07c50ed62bb8564875315ac2c78564822f167c08b43a78ae2175c23885b0872717dc282408b891a014c045438d83d614aa1c2c5730a650aa62b9857706e903be25185fd0606148c07741c98de62df20c7c3ff14ee063c34089dd0fbd034e49a80d303920aa21bdc2b711910dde7c08f9509ce2bf21bacac908910d267c48a4e866f123c294431b8866290216dc2db10990aae7ca8b0905550c1e341878c86030c343c842f3895227ba169c2b70d6107ee0fd887285730ec41da866e82bb3e2c7ce815c856701cc03a83d085631e8438d42ab89ce2bda00fc081003d088662b8fd1067a088204dc3490b99025e04d809713690aa68439089126a213c5b887dc83fb22640fe429d8d3e061214bc5b902ae04da148c947165909f623c8fd884bb303c3574105820a1ae40c2424f959a231a09ccc5713fa04e20d0cb09034101ee7c4807a84772ae41bb407b916e01ea113c4b50939039613680e4842f0c6c84c845c83c701ac0388075097d039e4be80e683bf24fc46841a195ee0e1448a417d8bd6177c6314159835a31540cd815918560ae20acc1ad18aa313c4718c508273093c62b412d8b321c6a08dc4a50719041e0968c4c81c729ac75b879481a33e2446040bf887e0be205ac11b18b100561cf8586802702fc1ec85d118ae280c49f80150d3624240098b151516038a009cc4f189a314400980c10e12089a009c013017e174462b8c4d18a216dc1ec810704a6313c49f897d107602d462780e118aa1f643bd819b04fd02d612d8ac90e9d005600980bf0ba2315c49f8a03189a31442db83d912fa000456483c901c621b400a80b504a6313c3a7825b01c23154454883b0ef609fa05fc3b10bde000412984b501a20d144b88c51017e313a068c13904a6) (ReplayFast.packedGroup 6 0x644007864d0b32313c5ee8c07137a259c25d8ad1092215dc0c9440f8b32313c0078bdd1406069441d840f1592280c31486250c71103e32385ff189e103c0d283e9032220ec5ee8bad0c7a128c62c804514560caa207cac907d206940c8828d052623b415d800f107616646278bdd140619841ad8491131611442ee83a9088a103c573882d0ef61ecc12d464792ce2f2425d8ad10aee06942cc849107d2064441d8bdd0325190e31486250c61182e3d3860a8c7b0fa40d28191107616645ee84910aca15dc0c9463b88fa04520c9c77b0325178e21a826d1279114662c85690bc611443cb81808c7325fc2ee463195920b8a18dc31b098112fe11184be89830e642398aa5098206d2316cf9502ba2a0422c83990c41189e4248a151791123e2fd848e8c4311cc23044bf841206d652384bf0369117e19e8fe5049e167c4ae844d154a117a274cf9516121812238c8490cbd11a6239846888c318dc23043ad89520eb2234c6370b3e1186238895d0c422db222fcfed1276076c1fa845e863b0c740dac5fb08d206d21d6c461061e0eb224cc2ab00d1117e574863b08e2117c0f6427184e223ea230c31d09d1076e574863b08e2076c22fc45f0bf6118424c87988c43188422f44e988e217ec2744623972a24ba310ca470bf511fe2c1847e8c33151c23f4617912211fa2c1c5831121185611d8a748b3b167462b460b849e01a2302c4e70bd512c6310832d071909361e6824c8637248c3d342b3954a05747d582b3063509f6101827c85bb12c41db82dc8c07287c555415d9f2a05722b3c8ab16ca15fa247c4750f322db4846821687cb313c62c85670e5e2cf41f24399867a0e6216bc6f3030a1dc44494073876e0b5a034c59f12b9018e034807280bf017c03142bb857617dc2474461a1261182234d09108d117ee84884608bdb41ac83e4471a13211c223ad09908e9127659b849c863f0c7c24e45eb966e185a216c42d0c2d0e66216862683ef0e640fb45e5957207da23cc479118d177e23c8fda8baf2b347ed409b81363142298c9850a61173e10584ca838f071c26545cd887e27a438f45c997a62fd45e845b7931216da2e2c53b030116764a1859c8b8306b40d5865903721e1c48588a88b6f0b240c045b5931a0e722d8c83b1779077634a81dc8ac32f7441d81d68a032e6c52e818486ab301c41d856e818b205440c8500805b0ca42cb848d11520cd42b080c502fe013c016835506e5007600e801b02c204b2116c48d00a60ca411645ab8b320694251849086ff07242f2837e843317f404a804d0431097647b825c8b4f2f6c32782648b4b235c2ba458d867e1634287459f9fca0cf438e458d806e2e72110cfe5044115be2b78bc48b13283c60383f517ce089a2c3c6f5030916065208eb501f5136e26d871c8adf348c5e5455387323b52299c5fd067e143c0b48b9c8a5b0e844b9451397b62caa0e4c30b0b4e144a039c07310760722033c1a500cd146636b88991251138e2e585df0ccd06a641d8c0503521f4a261cfe5067a1eb20efc1df131907263be890903910eb61d68c58898311644ae4499861e417a23bc5410e1d116619e87be866f166430c85f7066d10be3488bde8857128c32143f58c522ec21c3c5a1034a0e1a1f9c0b7090d018e03188510df10f8645483878a1e0d3a1b0c851176d03ee73e80fa8693287c03d40fb989e39a428580fa82bb05747ec4339972a1df416843358356188a191c6ef0fb100266008008860f1df45ca869b12120b42180caf10ee20b420d7c0d51151033e0e280ce830706bc0c14283942e178a115ca0f1439089e5078c0712d5075e60381d68437301c4de421982fe06e453041e1860e05fa0ebc9fd179507563f5892a8237204408d41b588be2db20d7c3030645029662a820d13f501b63f5871680b3058429b82be808f06fc4bb400f801e313a011c909163d003e1f48c5500b2069430f8533035e075c2d0800f0e7e2b243e184ab069e19dc1c8897f067215dc0f58285121e301441d8a0317ba065c2ee8c2500462b241c68754804711dc3c181bf10d5003e1f4853300b2003c4c181b4801f0fa462a81a50c3e0864142890f18ae0e7c0d7853300b220ec332800f097612ac26084c30b6a0cac62c83d517b6342c3b18283004219c4064868110da02942a9400f87d231540eb8219034a187c142800f00b214cc62c8af9072215dc3b188b5128206d2007c1a50c3e0e4414f82af18ae0e7c1d485d1074e1724113821b102203e4393847b09c60f8403e89cf001e1604354804703c20754011806c8437315c1cf861f034a0ea42e883a7152908660eb83e918aa187c10c821b0b86273a113c4ab1089075e1f480590a6608ac0dac2ed173d06be1f48c550c3e089a0abc56d171101565718054811f16ac0ab405980b22f74501808f07d231540d2861f0b3212d424886690dce15dc4c5883b15920814010833503271ecc1ba4059896a01620abc2af14b5016662b808f0bde016400a8c58823703e423d838b094101661f48c5500b2169c08d898b02ad046e02c80cb107617bc0da877f0b4e17b41f48c5517b6315c1cf808f034a187c2c386670c922e0414285cf121e0abc14f81fd02362b9c1f6411b8ec60eec08d840c82af187c360411b85d610aa02cc3e918aa2f6c62b839f011e17bc57381a50c3e16642c386670cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x148415a822480db02cc45d863b0ecd007e62c84a3003d014e1768b42803f003c00f883b000a0c6417688291685007e62c86290b563f942078fd1067a13d476583e90c523ad41098e69037602dc5358ef90402173c5af8c59001e41840028f8106ee167c104801f15420e6c24283e9034a064414688ed075220ec0028c05074e103c37382bb01f221a456a886d0dc213cc49488990811007e2738f95201e07bc4ae86ed0c060eb2002cc4f034a001400780af003e10ac62c8058808326cc4ca8ac0800b003c0578a0f000a12ec2518c59006d001600f80af00da001201bcc070b6100165c0800f17b61d8c0cb8a0f00a6166405982ad034a0fa4603883b0b120d54142819112fe309447680c908720b3443681bf037a1a0433f86f30b4e00144a38189137e273c567803701e607a4020838880db007c62c801900d902c65af80b0811702cc15681a5050a02941078a9e80db02bc1f481a50116064400f86070c5201b208ac45908661882045c28d015e31641d3801f0c0e02cc15681a5091a0e4c045862900d9022e2cc830b04e6014c0a0848d01160e441d487c51176204407c84a1022a0e2c08c406d9076301c4bf836112120a3c036869b14be0dc43ff84048233100c08c40af803e014c2cc80b3055a06941f4883b01160c2c05781910c520484215822d18b20584356814117b608bc0e4412187d2069405781910c52007c324800f107607c41f481a5015e0644314801f0c92003c41d826105060482130c01f061e003c1f480ad0c9241d42078fd11df2418475a80f71cd107c662c8283024105062cc81610d5a0e22090c609034103de7c084f5201e3b2c19e8fe50376122c17b80b714d60804306804516be11a2057c2ad003e12341c9830b0166022c0298599034a0a4c14680af065208b41b981610d5a0dfa057c01f015a39a40dd8eb5016e29ac1f983e91df2080410588ed09ea19248078ecb01660ab4045800f10760cf47f29075081e3f447c0860d16be02bc251830f01ee18a4022859f12ba11340da906117b6032430485d3050619fc3f782b715ce143207bc6bd051a0a4c156848d07260c2c2cc81a504e60ea43b380f910220d7a057ceb518b2417c3b187bb08e612cc0da838312ba1bb41a4859e808b01ec0f88a1e803f313c00f800f034a01140578c5900b102d63d38a31098102be207801f015e16ac30d80b3034a0fa420d84a30b3215cc2b1832f0f0e0a1c14684a3074e05ac20d85990bfa01e40f08121028102c6239871d08c102be022883b180e02a202cc83b180e283c2c4819d0b61007e00f800f107613d40228ecb1f023e5483a840f1fa206941f48ef9015e0114476804d18b2003c02288ed009a41847ca8f8107d23be473481bb1d6a02dc53582011462103c7e88377051a0a4c603883b0a3213d47659075034a128c18780590c4a0e6c19b83a901f221a443684f30e161ffc42040af832218942c481c518b241841878eb5016e29ac10083771462016473440a992fe210448487ff0ee20dc4497405989ce3e547c081bb07e60bdc309900f03de0c6a026cc07107614644bf8adf17b61f942e9870b0d021e02022cc4f003e02d42518c59001e016431286290c1220ec14181a0803f05ac5c6800f1076166405982ad034a0fa400f816b022e20ec05988ed0526011414682930bfa05ac08b84a30b26263c1c480f9061a148437b881108fa2d2434d89df0a11011662c8bdb008a174c323886d037a19fc25d864f16020adc1c480a9021203cc56784630681007e0c881350c4a18a43088787030e013457381e9103602c408b81a50b3205ac156804d03d207d404a85fd0166128c3db80af0b260e24121811508fa007c3fb40b198b21d8c5c0828304c2156433080b1143206f407b426192fe263c186869b160e0684163864f0dde1ffc1a840f78dde155205ac0590c4a18a4007883b05ce06940598261081e016405a85990f6e15cc07b856285cf3164141860903410a5650f849881ef11bc1a9834d01ee00e40c1426180b21894314800f10760a541f4840f00b218a4312800f107641d47e88ef9061e098214acc590c120a0c0d042619fca0cf42738f951f0213d476581c509160bdc3098b5f201e3ad405b8a6b04020ddc2cf895d089a06d48308609050606864bf8b071052060205ac625201e184430d84f51d96003c41d833d1fca3e5483a8fd107d23be44768261051a39a41848eb50376084c05b8a6b0402173c5af80b5083619640bf867d0eca048462c905f17b610d43dd8473113a0a5425981b512ba167c0d08a1f03e307bc376412188de16643db857305d20bcc37b84d709be11f420981210ea60b9a05ad00f1f2a3e0427381ef14621bb40f8845e80b320ec0d283e9032223b402c84bb094631645ed864680b33f942078fd1067a13d476581a501660fa475a82131cd206ec05b8a6b1df208042e78b5f032223b415d800f10763e542cc86e7092215944c58f8106ee15dc518859f0c8631643b18bdb008a10d42e987e50d7221b40de86810fae1bcc56789a9000a03cc05a80590485191e62c87630ba62e0434082968c8706942cc849109ce3e043738eb5051a0a4c4768f9520ea0ea418780f908ae1e9c50f81ef0dd9115e7e8845f154a403c261844f10d2113443681b508ae418231ec7eb00ed11463f58340881f103c32183e9034a) (q (ReplayFast.packedGroup 6 0x3de01484a306de16640d2818900fa0e8407b85630aee313c09a90610c9e2c6427084e5045504d602f836f1f0213d40028df718123b2c24583e91df20bdc07b8e690362219407182010c1a06942cc834f0c520c3c007900f20ea07d44bf813483eb07d44bf822483eb3f9419e8ef91fa22d7c23981b512ba167c03d8a1f1d6a1bb207bc3a100fa0624014805f0b320c2c25182730f6e0dbc0d2898b01ee193c5898b1903ea2c645898ad1045d07d611282610c36313c1d0807d01720e9c33f83fb13762b3c18987a104ea104c0fa838f0f460bfc3b342618aca08ba07bc98b074213d40028df707d23be402f836f094616643db830f20ea003c830813506ba03dc7f28c091d96122c77c836f1f020bdc2cc830b094609cc3db830f074e0cf48079075034a18a41d48e69025e3ad40d880b701c61bb41008a1f0c1a03442f58473036a25742cf824f03f6080a07bc2251fa23ad407b8e68845f13842728c4f0457234c1fd41fb8a0a290209ac3a100fa02e40c4802900be128c2cc87b7074e0c2c41d900f141e301c6f380fd044a20340fc8313083a0fc41fc8413051a0bc437b851a81fb017c1b78f8109ea00146fb8c091d96122c1f48ef905ee3ad405b8a6b0402183436f8ae3001e301c50785990616128c13987b7061e0e9c19e883b20ea06943148c2515a22e941d48577189e39a40d886ed143e034409784671482080c23c839908e606d44ae87bf04fa3f4456487b3008e210407e81810292050c29e8a56825f049c532812e8053017c251830b001e20ec2cc81a5026a00a40fd906117b609942ff858d0a3613542b141fb80be0b7c09a802903f6128c007883b0b3206946038b210456099431483d90dce15941f0858d05e60fe411741fb9fca13d40028df718123b2c24583e91df20dbc7c082f7061e0cf4007883b201e41d40fd84a3061e0dbc41d90750c52347c3738e690b1a2f5c75a8bdd1fa203da0fdc2891fa239a40d8886501c608043068b5f08e606d44ae859f00f6287c75a86ec805313d40028df718123b2c24583e91df2017c1b78f8105ee0c3c251830b067a003c41d900f0b3241d40d28eb5016e29ac100860d04c204d4014807d00be128c2cc830b001e20ec0d2898b03f641845ed82650bfe146c57384d509ba136459488d3189e18a455d828b05061faa0fdc05f06de0fa477c81351d6a009c187830b001e20ec83a81fb04f607ec09a8eb5004e00a403e80b900be166418584a304e61edc187836f001e20ec83a81a507d23be43148d1f075239a407b8fd117ba2f5c04788ef078a09d420987670f4509ee1448fd101ee39ac1b58407051620a41694261869e158c3148e6904560a240d88fe51fa21bb45af8a1f00f6167c4ae844d036a41845ed84d513ca146a0fdc05f06de3e0427a80051bee3024765848b07d23be417b81351d6a02dc53582010c1a00a425185990f6e0c3c19e800f1076403c83a8c07164209946f38fd107b239a420a81b1024e1bb42338a1f022b290403d827d022904d616f805f09460e9c185800f107616641f4827b0c52186c144826120c22f6c4f281fb104a146c0b3851f09ba13641ea8a95051a0a7c09a4261801e20ec13d8629051209847e8805f061e0dbc007907507d23be475a8e6901ed046e14f811b0de10a1e2ff8a6c84f7017c2cc830b094609cc16f83a7034a003c1f482850aca0ea414f82af0de2204407c847b04f620ec03e83a10fd20c4c5ee826484f70f8417984d30cf9098602f84a3074e0c2c007883b0b3206941f48c070dbe2c8411582650c520f64142856507521a8c14f82af0efe03e44128517045f0ff4278422d954e2ac432f40c38c52347c06142259406241a10ccc03137a1b14131406d922e1c1450789170e0209ea02fc00f00da18943148ae700be285c4bf8b07173e313a02fcc050ed6017c2868b030fd501b6007851318b201b403c83e910aa08341c38ae712fe086444b883b044a1b64116895b173e313a116c387084d089660289a28433018c5ca8af083e320ec0f8406d92fe01b46274213921221aa107c97f107606a45ee87b315921d420f8c31900a50646627883b05da20a44848b9f0efa098c43587fb153a217c430888f0d020b3205ac377016905866278b8105861a043eb40479592065c33f83fb0dd228ac023414189520c3c18e40699f2a18642a3900f067a3f947c084e7038a0bdc3098add16be1e54239820100d10486501875880d306d41bb806882330c945138496814b20ec5ee81928117210434d89090ffe1dc42974005800a313a00fcc05172a06a44f58af0800b001400f83630232007c0028319001e283c6018079022e2b8c045896916061fac286408b8166069400783e90c5228f4052808b070e12ec3504119803e29fc00241178c4a16ea00fc005001e007c289403b97b61d8c4148b81056e11c43f8401f800a0c6462c801f0b42192416f811700f2048466484af0a1e00ec08c412187d2045c00f8649000a0c640458629023320a415b8b9512fe2b9c34d81a10bba2c0c4ad85f3132e275208bc00512fe01b2029c82900a501b65ca8319035220a4176869b00c6096c0c0895b1465007e62c84a307d2001400f806d0c4a18a418c80af92fe2b9c57281a080db316405982ad034a0a140c880a507520a3462c83a7022e03e403c8095055a17f410c806d0baa) (ReplayFast.packedGroup 6 0xa627a80051bee3024765848b07d23be473481b110ca038c100800d0b9e313c0078de709ce3e5419e883b201e017c83a8a31005212ec251832b18b2417c4a58bdb1fa2099457b8c070866016a014c3e91df200146fb8c091cd206c443280e3040200347ca8a3109ea3b2c24585cf189e003c6f384e7067a403c02f859920ea0694014805720be022c02c84911fca18a42f580471fa2016a045c05720be00a41f48ef9000a37dc6048e69036221940718201001a3e5451884f51d96122c2e78c4f001e379c273897f067a403c02f9075011e25fc41d8c070115023e7f285eb00b63f442b4811a80b711cc57b845f0b3e1e9c4ae8a1f036a154c84390890f4a2dcc40f405780520fa477c80051bee302473481b110ca038c100800d1f2a28c427a8ecb0916173c00784e712fe0cf441d900f00be41d402b86290b1208947f28fd10bd6117c3d38a1f1d6a1bb202bc3a7189e00a43b18b81001e2f6c1f48ef9000a37dc6048e69036221940718201001a3e5451884f51d96122c2e781971bce139c4bf833d1076403c02f859920ea06942488b29075213541c4877f00ae13942708b8112fe2b9c007883b141e301c36f803701ce20cc4458b011632225c3f5825705320aa4396869707b627fc2d340579fca012c2f58553143e1e9c22f8fd114062b24253822512961e5c5ba893d068205dc61285a70c9e06f421d89d713b2178c5fb82e50ed220c417a82690e8207f409d87af0b7d012e3db804a80530fa477c80051bee302473481b110ca038c100800d1f2a28c427a8ecb0916173c0078de709ce25fc19e900f00be166483a81a518b241841d3830f0f6e00a47e882250c520ea402b883b180e022a02bcfe50bd611cc0da895d0b3e093c3d38a1f0aa6012e093812f060609ca014c05f061e0fa477c80051bee30240d8886501c60804518833d001e20ec27a8ecb20ea2bdc21984c108e61e9c0da8a1f12ba154c2cf8e0d1c1624c45768c070dbe041c0968897148900360078029189e00343148c5910760a0c30481a0808f280c2b484a716c100360148c59189e1d8c02381a5058a39a4007811517b620ec2cc83e90dce0e0419a84bb096e0f54132832b058217fc175808f00963e042378157001a015c2bc81b900fa0f741f1805b08261d9c0b3404b9fa2017c1f48ef9000a37dc60481b110ca038c100833d09ea3b2c83a800f1d6a012a0b3c6f10501045641d8a0f006e162425d86e6808f011c287805f031600a462c800f10762f6c19f896502ce20942ff826515fe1fac08a8fd114062b241a0411580be0ca47c084f5000a37dc6048ecb07d23be475a80b714d6080408a800f00520cf483a804b1cd6001462c876317b624244e680fc823731643b18b811592129c3cb8856822b0014023850f031600a462c800f10762f6c02f833f12ca059c41285ff04ca2bfc3f588410ffa2642023ceb507d2017c007802918b2011c07b8005131608947e8818909ea37dc6048ecb1df20ca47c08bdb067a41d405b8a6b0402012c735876301fb31645c0860910521fc2025cc0909160bdc30681b120be316480786ed143e012a07bca0f06a9011e0c4800f0052316419e8d1f184a011c25d803701ed011e3148c25031200a419e8599034a0ed40238005001e06240148c591076301c57185a70e0a077207bcc59189e2e04023c3291f0213d40028df718123b2c24583e91df20bdc75a80b714d60804306898b20be3164807805f20ea003c6278e6903621bb450f80f718b21d8c2b4804710ad03de7e8804b826a421c84487a50a6e2c8c7f281b10dda287c0688c0909160bdc30685eb20be3164807813508be1e941018aed03f500a602f830b001e20ec2cc81a509460b7c01480f700962c0407e84a30b32069419f850f05e6059c26a882515a217fc2b789c71052313a07ec34f0ac618a426a82f30a3605fc2ff8187056e15ba025c00f07d23be40028df700be41d419e9061034a1664025834f1cd20e9c25187b7061609cc2b1856b025e03f460481b110ca038c100862909ea3b2c807811512fe089208ac36f1f02302424582f70c1a39a40d8830f067a3f4409a8a1f1d6a1bb207ec36f1f0213d46048ecb09160bdc0d8886501c608043068629061e403c2b08de71fa2154c75a8a1f14220452025d06101ee13d40028df718123b2c24583e91df2017c1b78f8105ee128c187833d201e41d4007898b0a1e059c75a8825016e29ac100860d0096017c1b78f8109ea00146fb8c091d96122c1f48ef905ee03dc2878eb5016e29ac100860d074e166417984a302ce20942fb81230316262c014830f067a403c83a81a5001e30945688577189e39a40d886ed143e03f41fe81351fa22b2425383c3008e0efc0c081430a5226da07ec05f06de3e041f48ef9000a37dc60480f70a1e3ad405b8a6b040213d4765800f1cd206c43768a1f01a21664179848b05ee18341d384a30f6e0c2c139851f025e0c3c19e900f20ea046c02f859901ee143c17981a500522b4426884cf0946059c412898b1076403c1fc8de707be1b1407e411b9fca379c2338a41040611e42168468809708947e8837d0dda287c09a83fd074e017c2cc82f30946059c41285f7024617fc28f830b04e6003c41d81a5141e1b7c4068bcb0562012c08d81e9189e2104494881b0fda218442f85bc826b3f945af807b08d1))) (q (ReplayFast.packedGroup 6 0x316462b82df115206240cd8c4f1a3e00145d2800e810f2a745818b9e810b31642cb84a31a3e18a418b8565131615dc0c8406780ce06ec56e8eb50dd9019e50f8c5720ea39a40dd8e7d189e142c56e886501c608048308fd1201e3e0427a8ecb00160bdc306833d026a301c02d405f904a0afc1fe83f909a2133c1ef405b9076315c73481bb1cfa313c2858add10ca038c1008fd1201e3e0427a8ecb00160bdc30681350a32242402d86cf07a1016e7c08e7d09ea3b2c00582f71cd206ec627850b15ba219407182010c1a3f4462b900f00f603442608581040500760dd8add1d6a1bb2007c31906f220ec4848b9f042609145fc400d88e606d2002c00518ae0694006800f0c4a00740ce838516a2313a017c49b097d0076002800d001e00bc33c8045189d003e006800f000a315c0258c4f034a0074006800518ae06745a8800f001a00740028c570b56012e41d805a803b003c002800d0cf2315c5018bdd0cea0db400e8c4f008b315c501856906f2248200ecac91296280c41d8bdd003a18a43bc87c9162626144258085136d00765ee84a31592252c2cc883b034a2ca44bf83b501422fa462783fb112e1d843c78173032e193c2d3876916d20b92006cc59001a007431284a3097900760028c57008a18a400e404598b216ac006cc59001a00be2518c4f000a315c5ee883b0f66065c4bf8ac91406030431281a507d22ca437380670ae21f2c1548035087a1d5405286f30f1e247c3a2828110da06f410782af01e226e4091832107121dfc466400d800a315c0068629003b2b245018638801b001462b8ac9140625fc1028c591cd2128c4bf81a51652313c2b883a9061e00347f290611f020fa477c8eb503760fcc17b80b70aee403c27a80051f9e315c0d2800f014a1f2c0f7834705021e541078ecb053e0abc1009075008a10a430680b0801b001462b8a03159225fc0178c59189e019c0028c57034a0fa400e8c59189e019c4bf800c805f1c242fc401d814a0d1a006c00518ae2f7450183b9159220ec0d283e9014a110c1408897121e2232002c599001a18940d2802f066228ec627800f070a2cd420683e90182193462c8bdb04ca1d8c5e18b4f092212dc002801d13962bbc025800d001e0fa406081a50c4a19340178331166a0e1462c8bdb04ca272c2418aef0b32124425b8c4f0ec6007451d87f9178610345a7857902ae001468f8ab507360bac326846300be0a04315890f01f2026c43c87ab10da0ef2025c35b155a0d5c0438c5911da10e40258296810f0a04487809b10f208c202fc8ed087204dc025c87910e20262017cc4f009600bc002876317b6011a017c00d07362e04312846300be16640d283a7094628fc1d4834f01aa021c27084e5088a0d14179802f02fe0a7c157807d01f20f9a025c0051bee302473481b117fa0fa477c8f8105ee2194006862500be166483a81a5001e316483083a70f86128c18783a9069e3e541a1834509ce1b343098ecb01c613d41008a310096003462c87c307d218940d28599069e0d0c1a286cd0c9a301c054404b9fca0cf402585eb1d6a1bb450f87a7049e167c10481b50986175c28e8a04810f003431281a50b320d3c227844509460ea40338a3f074e133c2688087005e2b2414f858e810f003431281a50b320d3c2278445094625fc1d48067147e0e9c3268463099e1344017829f055e03e454a808717ba1f2c436891f0891021e26784d107cd00be31283e9018206941408393051a029454a400d801a313a00ec1a5033a127c13283d514e221f2006c01d001e20ec006805f010e2e043b1800f17b620ec02f816b000a01e42fe801901962e740e484bb030e02f401782650b720a2c3f88ae71212221453787010131021e573869b171a021c31482830051021e4bf876317b620ec0d283e910aa1b3405e834711da10e443e843b16c612ec2d4401d80be3164251800d02d616640d2801d085616ac151862913160ccc573869b00f217f40f085a90316021a00ec0051bee302473481b117fa219402f8c59061e4184006900f20ea003c1f48ef91f020bdc00e80051bee302473481b117fa0fa477c8f8105ee2194627805f18b20c3c2519061001e20ec27a800d02d60a94807859920ea069457182bf0a4a148c093808b00be316400c800c81173e544bf84e71bce184c0fb820114623ad42258a1f0f4e093c2608fd117ba2b2411282270186019c0c9401d9fca0cf40778019003a3e5409384e71bce184c0ff81f71706080451885eb08e606d44ae859f049e1e9c75a8614810f22c44d08a09142e177202dc4a714062f6c314877905062c0431e40598832021a02bca050bad011e48489cd01f900a630481a0801b16640d28c4f00523e0402b80291f0219642378c4f000a003c573883b06a60ccc00684bb094612e44b2832b18b20f5403e894717b603cc11a8265087221e44388124801b00a47c0834d1cd200346278de709ce25fc573900f0b3206942488629044a22c40238c5917b61d8c07e4057854631645ed876300ae18a468f8b35065617644a083410e0a1c042ba4057989e25fc57388b101f9011e7e884f5000a37dc6048ecb09160fa477c81b110ca038c10085cf1f2a0cf402f859920ea0694007830f0f6e3ad43768a1f16120aac219804708ce29043168a8120c2016422f40479c1a382c49881070305) (q (ReplayFast.packedGroup 6 0x150c5dd831502da19fc3f880cf0b06038c100860d025e3f4409a8a1f1d6a1bb2097cac90d8e28e2096c9090f51049e4548390824b06144a383f51776021c596815f02a225fc3eb8a8905f1048e5ed8b810ec60fd457c82910d02045409180870a25048e17680fc822b25fc12d867301cb2a244dc40e197021d8c2e9855503360082050c185128e111c2a1882302be0c1417c405d92121f6200fc0e101660392007cc4f07ea017400780051026007c45f88c51196233c08a401f801e0fd400f805d17ba347c0028ac912fe081441d89090ef602843ec41158bb60742072c2a704220b645c9819b039502ae273807a8143066c1a3405d989e001400780a1003e2b2462c897f15be28d405584a3024a003c050801f18b2309460f8115094600144bf8ac9146a02ac2fe89f915be2f7402e869b0c02048c3a886c90dc624fc4c680e50f55049609c85fd02471a6c4ee8681102e1f2c2c2882d0f9a1594388851103361f3a055cadf12fe25845ca81cd0632300c2568af30302092405588a68237139c127411593f22b2420f80190632017410c884903bd03be2cd82d08143313c4bf800f014233ac20540a181423f3c002850b12fe3f9400f800f1592418462c8f811cfa3be40e28b3f11222ff473482f7072a1794100860d022a2f743be81cd01de110c3a880b71015045600c84a306ee0c7c2fe830f20ea25fc7f2900f15ce032c5dd800d12ba1c741d288e113ba20b40b140cb9052129c4bf8ac9051615d4054893f11e502de37787b10f6a1512050c0050a16139c00f800f20c231647c0900f1cfa107c6158c1f184a07140508ef9167e3e544488bfd05ee184c05b80ef019502de83a830f1cd20e542f28201146201ec3d38eb50c2902a65ee86c900220662046cbdd011a2c0c08380a90aee02da083cac9130624fc52840ef90762f743d940a9811a24244c187bd048a0612050cbdd0032107c54e8b03011901ee7f2824f093a00344ae859f09363f3c554401f801e313c68f8c1f184a02d462c80a920ea3e040028e7d09ea3b2c0058e690376313c2858add10ca038c2368c2b1df20804306800f003e3f3c8078fe5072a164450f807b063e03bc050810712ba126c7f6827d14823ad404740ef98b20c3c830900f08e618dc6158ef9189e142c73e8e6903762b741ca8591143e3e0438e895d148e17ec23a8b6d042e42343cc893b1fda03bc13e410798b20c3c83a9061201e11cc31b8c2b1df2313c2858e7d1cd206ec56e83950b22287c2738f81148e00342fd830508ea3e545b687a7042e2a948468fed0f32237c24a83a301df290475a808e8153003c6278c1f184a02a205bc19b072102a618c883b1592129c1098b9f06f202a2050c52714ba26b200fc629001e30ac68f8c1f184a007c62c80a1061e41d47c080051cfa13d4765800b1cd206ec627850b15ba2194071846d18563be4100860d20c2403c19e80b71fca03bc0508c59016e3f9419e830f20ea3e040028e7d09ea3b2c0058e690376313c2858add10ca038c2368c2b1df208043069061201e18bc1ca8591143e03442f5800d12ba167c127820314823ad404740ef9f2a139c1ca8a310b2217ac50f860b0019007e7c080051cfa13d4765800b1cd206ec627850b15ba2194071846d1df20804306906118b2403c19e80ef010e007a077d075061e021c2958f95124a3ad4273839514621e9c275824f14820e6450284730bbe18dc22c895d148e17ec23a8b6d042e42343cc893b1fda02d47f240cb92fe19cc1ba825b15b22dec263871f12ed030e3678a5d0bfe149c28d40b7989e309460f8d1f001e02d62538c0710762b241b08ae30dbe0de44cf8929015324fc27c40a1989e003c5ee8a9d1606023204dc8970ef62332046c4a7173d003e6158005001e023460f809b0152033c73e8b8320ea31641879061014102c67f2833d154502a662c841f18ad029675a86148143139c7ca8f811df211fc17b86130b063f4462b900f1d6a1e541008377146213043d38615072a39a204dc0050d36315c62c841f15ce25fc13389db13b22e545728427168e2d5c627882905a22634138408d801e18a462b8c59010b128c16f80790bfa0c2c4548a67072208340b488b309a613da007c6291856307c612800f17762ebc04684e71f02001427a8ecb00163be417b8f950c26071462c8fd118ae4184807833d010a3f945af8473003e41d4187852b0c6e3ad42a38a6b04020ddc2cf895d148e17ec23a8b6d042e42343cc893b1fda2a943d38925167e313a047ce7d189e39a4285839509d502164bf883b15be021483a8c57067a139c7c0800509ea3b2c0058ef905ee3e543098c591fa24184807830f0a563ad42a38a6b04020ddc21984730c6e3f4477c8e7d0a8e29ac1008377038a3e5427a8ecb18ae3e048078c4f1cd2142c59f8395124a13ac3d382b314821164502895d08ee291c24740858a321df45ca89610ce602143f1408d801e316462b8629010d022e0d681ab0c1d021e16f84230719021617c8b6504ba0b3a007c00509ea30ac77c906118b2003c00f9075061e139c7c08e7d1d96002c17b8f950c2607147e88c57201e313c734850b167e0e5443280e30b22080450f80b480cf023473e8c4f1cd2142c5828590801f31640028e7d09ea3b2c6158ef9061e313c734850b00ce31646278c5705be02144548189010e) (ReplayFast.packedGroup 6 0x39f404b800f002201546128c1f102601c4035876307ea1dcc33185670afe2294042897f059e188a04bd07500323e540e28b3f012e3f4404c83951cd1026619e8fe509ce3e0477c861705ee184c5af88910a16403c2f282011462117c3d38eb50c2901a604b8c5680bf078c0229075013201a40f185fd00f201c403585970a660cd4414805f097625944f387f3017a05644c68743068d01a64bf80691fa22b244a5856916a224f42a1817717721e5c3f889d904da2dbc363826910dd01a677c905f0a163ad4034405f8b2e017c4e086b311520bac264409997b6309460f8d1f00e201ac5c0876317762efc4f3840d0fe60e743c78911158e114204bc0050d3625fc414800f17b6309460f8d1f00222e043b18ac9129624f41a0817713b21c04327876902662dbc13488fb129a0b4437789c30a0501be5ed8c1f1a3e2e043b1800517762efc20f839d18ae19e41b6837915921da449e879702662dbc5b481730302140c47d869b13860b4202ac011001e2f6c68f876300de00145ed883b14ba128c5878bd700a901be3b8890901fa07cc053883880bf165c26240558c12204c3ba806b00e229744118771105224240f986d906f21694186851b0b36165c49789c505a10046007805500222f6c3b181268023003c02f805500de347c5ed867510520044327841f006d01be037800f17b601543b1812680df347c0078bdb00aa19d46158c25183e017c002841f00de003c68f80550022067c5cf406fa0ea00647ca84e71f023be473e81c5167e185c17b8613112225fc5ed8675067a3f945c087630a16403c73483950bca080451885eb1d6a18543d3845f1fa22b244a586c9127a05dc51c817304da29f4134891a80ab30ac1fa800f00be025c0228099013a205c340806f17b6301c02a8b6315fe2e043b185d30aaa23b40cd86ef068e1b740598709004502760078097008a02645ed8b810ec606144a38bc3088e150c5d68b0102da0c5433f87f10db6229a022c6790089026604b800f013a026405280cf17020dd2067cfd120ea00140078609102e1a04037833d20be30ac77c8bdb184a307c02f8b810ec6142c1fa8f81201e39f473485d30aaa06ec6f388ed03361e7c59f858308fe0e541a387f105ee179405982011bee1834347881f1212055440280d30269029604c809d20ea025c82f8c2b001e2f6c68f8b810ec63e048078185109e251c5e1854302da0c5433f864f025e3f447348ef9000a39f423f82f70b06033c19e850b072a1794100860d014a04d204cc05f012e003c5c083f5177608445e1832b030a1f044a0868101c202cc384868f10521a042ba89090db2201421280990146039204ec097001e2f6c6128c1f1a3e017c5c08763000a2be44318739081a1a0440b82eb12822d745ad8115013a2d6c5ae88170d020c6403c8c25183e30ac3b183f5177e08441cf85f5034603844548b9f0d1e2af43f580b3017a0a142c283d3121e27cc2e3873104d2029c11b409d90521a3c55e898d0b0a2f244f98b3b166623ec1684097801e2f6c6128c1f1a3e2e0408f809707ea047c007805f024604b204bcc570cf209ac083836d1592252c3778a590492025c04e815b04d20c4434089f50b0904b62518b81010a1c2c4bf8adf06ea096c2cd8cdd05f220b414c844117c2000c56784dd09b21d4c1eb412397b630ac5c0876307ea2be460183cd05222d8c340881701c202cc384855515c62e7c0cd86db050a243c04c411f801e2e0408f837518ad047e19e805f083e3f941e88c2b1df2003c5c080050a163e048078e7d0a2641d400c8f95038a0dd459f8fd11cd2224430b839505ee1794309820116be28c422f87a71d6a185205ac68116a501560c287c10d02038405987091212015202fc05f001e1d8c5ed8127001e128c092405f801e18245ed8d1f1702048c08f805f016a1a0441d8bdb0ec603f448488db111a21742e94127802203f2092c60910762f6c5c0876310522424008818103fa1b943278503128217fc1868b2d0a4e22f205ac8170d02301c41d8c25183e347c5c087630aaa1e7c05a8b811a3e2f6c304812314fe04e205ac0370b4e2c6436e8929037e079c4da405f801e2e0468f8bdb0c12048c08f8c071076309460f8763030a251c096800f1702347c5ed86090246047c3b1805f1702049202fc513006e2bfc68f8c071076003c5ed8b870c12309460f83f5016a20a448486df10821fac0c0888d0a761dfc0c4885d009a165c16f805f024d04b62238543062a2d9c0b6867f0fe21b744948a5715ae1c7a091cc570cf20db4564894b1695047e68f800f026e047c09b800f0246307c5c083f50272205c340883b17b62e043b1882902ae128c2cb830b0aaa066c1c884d50a360afc2ff877f025a169a0abcaf112fe095c2178b8f16321cf439d82e504c9047e3408bdb0ec603f4484868f04de1b64380886d12fe011c573872d0166047c329413989461a0400185ef0ba225fc1ba825b04ae1a4c4dc82eb15122dfc41687cd133504de007812320ea0cf47c0800509ea3b2c0058c2b1df20bdc3048bdb1a3e2e043b1900f030a213c4a38137000a003c3b18b8117b6048c0929075067a3f941e88f811cfa13d4765800b18563be417b850b1cd206ec59f8583072a038c2c88201143e183406885eb06ea0f447c0900f1fa2117c1018a411d6a023a09bd05f116a)))) (q (q (ReplayFast.packedGroup 6 0x166c2a5882d051612441998511033206ac45482550efe21b411f8072812f315c1fa8096803705d477c80051cfa39a40dd8b3f0996242434d833920ea2b9c62b84a71076142c5018bdd0036002c0028c5710762f740538c5912121a6c251819b0922166c3d982d10ee22bc2053c05d18b2242434d83390946315c3d9809c8037029402e868700360d8436f8c07111a146410d81d713121c8444a889b183e309409581430911006e7e78c571fca2244535820109ea3b2c501900f1592065c4bf8225072a0d0461285910e26287c155831f00ca257438e88e10036063a052c00b000a3164484869b09462b9c62b84a703361e6c24889890b361f3416887710152096a04ec5ef15ce1a6c4848a03159225fc112825b06822ebc41687cd0e321bf4288409985a205343b880d8812f25fc11240878ec6315c5ee86790471021683a806480eb41847f28fcf063e11cc62c830f1f2a315c540815d01563fb483a84a5172a2a744ae8b31168e0eb452e893b074a25fc1d9404f809e13ea039c4cd0af901c640b813080df06b419982fb030e13ec34e82d10eee16da036c32f00e501ae627875d1325003e3bf871a8017002c62b8a031592003c4bf85dc80b7313c34088170df601a201dc04518b1002e005891d0016003c01d806d00b60844005803b001e313c035891918b101ae414824c80b7002c53f803ba0ea3be4005800f1f02403c0028e7d189e39a428581bb15ba224430b82f710520e542f282010c1a016c0358c5920c20c3c27386311fa201bc005800f0076313c02d882900d6006462c406f9f2a0ddc51884c10f4e3ad430a406b922e1c04177898d028e140a02dc00f001600ec20f89170e02313c4148a0f18b22f6c3b18b810c9e1fc41dd8847119217245ff805b12fe0b8c34d8ac71352180413485d280b7211c3cd83510efe145201dc06b061e20ec002800b180e283c00784f51d9641d477c8e7d189e39a428581bb15ba245c1b0803b12121d6c414870106f223245b0839520c2164450f806f00b6187c043405b867a016a037c9090d360dc4208406b8016283c0078c5917b623c457f8b01007501a605a8c4e80772b8c2bd400b8076002c18c8c4e801701a4005803b001e313c41482b70ed63012034c0691052313a034c03b16061fac00782b715ce1432005c06918b2107c0054069807601a40078c4f0ec62e0418c882915f22f6c15b85af179e21244c6866b12822362034c03b189e002c20f8bdb17021d8c39c8941001e0c640d0403b80d200ec0e280051cfa160c24384e71f2a41d40078f81189e39a42858b3f072a1794236861312fe0cf47f2900f044a22e47e88ef916be08041bb859f12ba019441d8283005101a6005800f083e313c62c876304220e7c2fe866707b225fc58380fc8077002c03c800f189e20a401d801918b2165c18585330bfa08441cf84b50a2a187c3338bc70e5e2f34320877f109a00040b283c70fd60adc401850c8077006462c876310522f6c18585fd0c1203f401d82b70e0212ec5ea8825047a101a032cc5920c20c3c006405383fa0a1c372400b989e22e40298253001e002c0328c4e80173e040028ef900a6094c0078c5920c2002c627805304a6003c0f8400b9cfa13d4765800b1cd206ec627850b15ba2244071846d040218340358a1f1d6a1bb2029cc4f1172014c6278069001e019641d82830051014e0028e7d1cd206ec627850b15ba22440718ef904023e0427a8ecb00d20e542c88a1f01a2014c83a800b08da183419e8fe5001e403c75a84eb1482080c23c842d0b3e2574226806503762b741ca8591143e3e0475a84eb1482080c19e8fe5201e0c3c0438637140a25fc2ef8fed12762ba42fd847503da085c84685ed044a0882032cbdb0ec603f4032802880d3014c83a8f81000a39f427a8ecb001639a40dd8c4f0a162b7444880e308da3be4100860d001e3164830806f18b20c3c8308f811cfa13d4765800b1cd206ec627850b15ba2244071846d1df20804306833d1fca403c2958087124a3ad47ca84e901a2023c3d384731482046c31b8a050b3e177c4ae8fed148e24ec034406f80de39f473481bb189e142c56e8eb50dd901be50f806b861e41d419e900f026a3f444bf822480d317ec3cc847500d5014e41d8c4f001e0c6460280530ec62e045ed8af917a2286450b82b700de1bbc33f8555102e0a4444c892901ae2dda029cc4f063220ec007805318b2313c18c800f00d101ae846821703d901a604380ae80bf2b9c58b400f801e313a00fc99106c21faa008c9090d9d003e0078b810ec60044035807100be347c60f8c2517b6007c034800f175a2ee402f80111052193c36d805480d3279c20680e717b620a44c6839d08a22b1c3c7891080ab01d4038806b12120b5a00fc05f001e01a4073897f0022015400f8bdb183e347c414869b131a1804042800f00222c3c52e408584ca0e742288ac7059622943c7406f970201bc377867f0ebd01a602a800f0022017c034801880df16d40c0401f98560fd45dd8bbf0422007c2f8839d1052039c34d87eb0302062433c86db078224ac1db890f07d501a65ed8d1f102601c40358b810ec62be43b98c03079a198c2bf806f1792189c4c688590dde19fc10a405f80aa003c00887a517021d8c1fa80051cfa30ac60f8c2517b6017c034800f002201540378c2b000a) (q (ReplayFast.packedGroup 6 0x1a6c01f8c25183e347c1fa800b1972262c00b8c070dbe0154028888d0dca024c5738c25183e2bfc56887eb0f9a10042354093806e12d424880658f9a10fc276405192121a6c197833300a22b9c199898b00f2091c4b2818b0922166c35382c914a60752020c0db13ed00fe01f8c4f1076019401f8c4f0016005c197804119421d8c5ed8333014a0e340234065850600a2020c00b000a313c01f883b13162c1c0208609121220ec3b18bdb0d360cbc199898b0c3e07ac25a849104fe008421c86b90b3627dc168879f10ea0dea020c283005100fe005832f002e3be401f8ca1115201f40058c5905d20cbc199846f107602ac5078c0703f20e342b083da807f00140058017189e316405382e920c22b9c65c898b1f2a39f473481bb0a162b744488ef902ea403c27a883b060e41d4251830f00ca283c2b08c070dbe0af47e88bcb03f201546f38497007e0bf457683950eca184c2f28201012602bc1978333013a23b402040af9bee055458482ab0c5a3ad414d40939f2a3b2c2c88a1f1d6a2c2415581e50c59019662c8005189e0c1c25190750016005c053832f066632e473e8e690376142c56e889108de3be48078fe5067a023c3c380790bfa091c0b488b31d6a1d943ca81c7040202546fb8b05047629d4274806512ba167c15580931fa102ae62c800b065e0ccc1c68079011d02563c3883b054e027404a824b11da2274054c119086d023e0028c4f1cfa39a40dd850b15ba22440ba8ecb14d608042658c4f060e13d47ca8e7d1cd206ec2858add1d6a1bb450f8b09011d029e19783330c3e0e32052c01700160cbc0454041808226c4166409d8f0e2b4a047c4e720c231647ca900f20ea0c3c03d8a8114823ad40474097a0c2403c2398c590b3e25740a080b102ba3f440908084812725fc1124017802e313a034c763094e242430488570d2a19ec3ed8184803712ec0e9401780d2002c00b8c5706de2d44005801706de2c0400d40838f82061409981d080d3002c00b836f18b1005e4bf8c57002e0fd4112404b9212220c168401b98b220a4043401798ae2f74253804b0ec603f400280170d3620ec62b84a7009618240058bdd15ce242400d805d00d101c64a4815307921522025cc5710762f743d980050016315c62c8bdd002e1a6c573883b094e242400d805d009615cc0418071102e152c407898b11061ddc09582650292096c17c4083800a017462b869b14062f740c28ac904b62a4c284407f97ee1f72039c8e911d6124a00dc4a30ae61bbc5d0801b00020ccc3c3404b800a0c1c251800b0ae6242462b84a710762b9c34d801717ba084400d805d0d0e1ecc0258ced0eae26244fb859b1732152c2488333065e06ac0bf807307aa05fc108883b18ae280c5ee85e9047e024c436808300fe2a1a025c0050d362424343805d001615cc04b818b0eee2a0c0e88b990a96205c199832f0096091a04bcc57094e2624002869b12121a1c02e83070946002c2b989f70b362e642a5849106660cbc0d588a900e6012a03fc89511360942039c003102e203c3bf82790e35012e41d8c5714062f742f4886d00fe10c454388eb15c1006e251819b0f361bbc24882851312166c35387cd054e0b444a887b311021dc42c3401798ae002c00d80170ec6129c5ee836f01f9005e00d8c57002e094c025401798ae006c30484a715ce280c00b87091681005e62b801b094e1d8c5ee801701f9007e5ee84a70ec6007c194860912120dbc039876312122f7457c877d048a090444740738e1a12d42bb88570d2a1f6c039899900ef20ec029818480e705ec182401f8c120dbc3cf8b58802f001462b801b0d36129c304801f14062424036800b15ce128c03b800518ae006c25386091312007c0058ae7002e01ca03bc07500ba01a203ac609131220ec0cd879f0dde124432785a70d3e166c3e682d10ee221fc2c3406d95ce1a6c06f805f01ba16743f5401f98ae006c253876317ba03f40028c570036182425389090d362b9c4c4801f00da0174034c9890d361d8c62b8a0317ba2e044148675040e01a4327829c80db128c00580050c121d8c41d8bdd03361e7c24885a70b361a9c2ff82d1061a21d445e852710b61ed421b401f800a242434d800b18ae129c00d8ae70c12262400b805d0672128c41d8bdd0f66027200bc9090d36128c2b9819b17421244199832f0b361a9c0f585ef05a20c343bf88bd09be136400b82328037002c62c836f18b2001448484f51d96315c77c81751cfa1a6c19c90751cd206ec59f889114d608042658097003602cc58d8df700ce287c03680a50d0e379c03a401b800a39f477c8c571d9613d441d89090d360ce483a8e6903762cfc4488a6b040205d4265809715ce280c00d8df700ce287c00f80050016025c00d8077001631640028c5717ba20ec484869b0946025c0cd84910b360b443b887b315e101de0398c58803f029402e86871bce007c03a406d817a1c2405c80b309462b9c34d800b0ae62424253883b00da0f544548507031612444c580770d4e1f345d7814d0d9e036203acf9516123f3c1558ecb0a16315c5ee900f1fca01d418f81c300ca065c4bf822516aa257461284da803f007c36f8c070a3225644c387210dea1a32039c9090d360ce403685ef00ba128c573857318ae129c41d8a0317ba2c54564897f044a27dc12d8927175e) (ReplayFast.packedGroup 6 0x285c3f5402795ce1a6c2ae82fb17561a9c4fb87f9027e1bba011c4b50c3e1964295825512bd003627a8001002e00e40028e7d1cd206ec627850b15ba224477c802300c20034627802318b21d8c5ed800512121a6c41d800b002e11bc0288027189e316441d803e804f0d1c04e88ed0192061c01984fb10fa21b40758101139a169a006cecb14d60804025800d143e3ad4376400d801605d42658577000a313c62c86090ec62f6c183907512122b9c41d804d001a3f4450184a710ae009c4c4879f0e0a1a2455f8933144a12ec5d689a705f61b945258082801b0cf47f28f951612181462c876317b6417c4848ae70d36403c155859f032e25fc07e895d0db21c04583800d0e66309406940618046313c00b803900960e04026cc5917b6313c3b1800b0cb222a40c480fc8097316441d83f5050600a201fc3f5050600a2011c005189e0c1c4848ae70d3620ec27a8001007239f473481bb0a162b7444880171df2002c0ba900f0ae6128c451859b05a21ddc02680050d362424627800b0ae600e425188a30b360b443b8877f002e2b9c01f883b0002196419e8fe51f2a39f473481bb0a162b74448846f1df205d402885fd00f2012c3c38881070205fc1fa81451166259c2738aed0eca3ad404a8fd10c261e546fb8023139a2d7c1008b050e0a379c30a85a705360aac04b404d9d9629ac10084cb009a001434d8909189e002c2b984a31146166c168877715ce00fc32c8061189e20ec1fa8283005101865f78ba10312262409289f6809b0184253804d13120fd460f8c250f9a1a9c5d0814d07de2674404868713ee1bcc06286e50da61b2439b82e4809b2b9c25382890c7a26240264061867a3f947e88b5f1d6a02143768294809b0524353403f8ae60ba4237803306b225fc4ef87cc804f215c030863c80030014627800b000231642b98039004e32842a5819b1736005c603883b15be002c34d86df121204a416b80510dc9009e005800118b215cc01c83810d36002c01c800118b20fd4151859b15be031c17140018016005c037804d096a00fc6278609180e20ec0d68adf141e1b4457a869b0e021c14000898712b223243538026809b01bc30f804d189e2f6c01c8347050209fc487883d043a170c60382fb10421c2a037c04d17b6283c01c800b002e11bc002883b180e03dc1138037183e309403d819b035a06ac047806f00f6002c028801680df1464049883b180e146462788e90c121d8c56f885d00ea24a403780a30dba25544c482f9148627840af8b4c812720ec0028c4f0c1203dc0538a0f006e309460f8bdb044e1d8c56f8b770cda029400581bd046a19640bf408f80f6066c6278609141e00dc57f8af501ee309460f883b180e0134005801708de023c28c883b189e1d8c5ed8979086e01d444d8092814f26245578912814b313c3b1806f01461c7c4aa80be814712ec62787630f8215543e88b0b0a01024e166887b16162c4440b83110f82278c4aa8a630b65023e41d8c4f0ec6005c005897910da170203dca0f006e12ec5ed883b044e301c0268039068e004417d85190e1501d643680ec80df313c5bc88190aa9014603c865911510136627876317b6283c01c8017001623b4149828d1076301c06484350f762e4444e804d00a200fc25a886d11da11bc1c0855d175615b42ca82cd037a03cc08e88dd021205f42e584170569014600284b510762f6c5078c071722313c304876315be002c3688af50d362424380800115fe261c4ac806f071a1a9c1f2404d97b620ec4768c4f0ec61eec3f280c910da283c6038b910c12002c01b84bb15fe2bd402885c10099014617d870a807f19640454039807e309460f83f500160cbc199898b189e005c77c80050d3600e40cd855b0aae22a40c4890900ba1a1c01380ab00f200ae1b08050804f001462783070d36066c484868700ba20ec454807d031206ac6128c1f1a3e002c2378bdb0c1201e40dc805100ca097c01380ed1002193c5eb893700560c3432785a48057266c015406580fa0624573869b189e0c242f383af0dc21c143f587290c9e1a7c07f80f101e6036c47681bd12c50146484883b15ce301c44686e50e3e10fc17c895512b204ac3794039800a1a6c01f83f500160cbc1998cb9189e005c2378ef90072316441d8909094612442cd82d100ca0014484869b189e002c01f83f50072316425184910b360b443bb898b15ce1f34353814d1076005c60386df0592014437282d70fd6028c235406581560e34123808f041a22cc43b80210eca02a201ccae7000a1a6c01f8c25183e0fd4005832f0666262c627801717b620ec484809d007207ac25a8baf0c6a124400886e500ca10d201ccf951df2001473e8e690376313c2858add1122002c00b8333007e0fd434d8bdb107624241838093013a29ac10084f51d96007450f8b0902ea132c83a876315ce309460f8d1f131611bc80780a70b3615443e686a705a205343b88eb500ea0294476845300720a04150811301f601ec2c585950aa211bc1d3878911ba03d41a580f916922c3203dc1031356290482f834b15023ea403d40a590762f6c3dd80a5086d01d6484883b17b62b9c34d89cd01b601d44fb40a7989e002c199803f07ea2f6c3b18491094625940c480fc814b1734082409d868e01e421a896510ee03bc2484093989e1824484883b15ce))) (q (ReplayFast.packedGroup 6 0x115a005c0010046035419e86250946000c014897f189e065c1879075000a39f4734850b005a06ec56e86171df2080410584cb107613d46fb8ae7160a005c019803d1732221c0058ecb003a3ad450f84eb004e3f445ee801106e9009e27a8a41140a3e547c087a7121227341bb8433056611642a08223089a076c0da821f20c212540138fe4807f24244bf883b1026297444b813d0d9e030c38a8bf7105a13bc53c4011912e00443c7891f0642131a01ec69b12120c02019c69b121220ec44c805f0da6037406f8ab5155a1ca439b80090e6a124a00bc97f171e276c4974003804600cc0d580050336313c0008003002a005c32881890071005e002819b004600cc0018c4f18ae000400a84a30c4a005a01ccc57159225fc484869b00ba2b9c065875104b6205c17c81d102921ddc103402b959225fc4574017959225fc02e8ae70dd5005662b8bdd10761eca007cc571592280c5ee897f12121a6c253805d15ce14c40658b150ea2096c40b82f903a205241704003804600cc4bf8ef9000a39f47348c4f0a1600b41008f951f0228c427380010d4a066c187907503762b7430b820b099613d40608463067a035400b88a91d9601f401e8485002a0c242a7855704be3ad43a386ed143e1e9c12783990006000403e8463107603040c6890903fa1e8c0074003807241840c4897f032e139c484869b00ba1a1c4fb8b9900563f94516852d005e3fb45528fd115920f3c1e580030ea100f6000802301aa22a40c480171d960cf4019897f189e065c77c80051cfa39a4285802d04023e547c08a3109ce066c18784a320ea06ec56e86170416132c27a8df712121a6c573805d160a019c3438a1f0f4e093c1cc803d189e14c434d897f0c122e043278125040e0adc02d829c807b418401b8af1173200ac7f2802f1fda175c5028a411d6a13aa001c00308b500e66278b8100b601ac38140378d36242441d889901ba037c36986e50b5a300403f403380021a940d58005033620ec3128465066215cc19680bb019a152c4548aef0312242434d8a83131229a44e489f70fd62a6455a8aad027e037406f81491416168c32e8289115900b60dd8add11223ad43ca40298662257a011cc4f000231640148331008a39a40028e7d18b200040148331072a313c5c084e71f02262c5ed8ef91076142c7ca84f50182118c19e8033022e3b2c75a84eb148228140118fd10f6624f40c9802d107d008e82f80051cfa39a40dd8c4f0a162b744488c59072a17941008a3109ea164450f87a7049e185c17b86130732175c22c82090002118c5c08bdb0ec641d40608541044606d484390890a6a14dc0938243004612ca019cc5917b6313c3b18046805b01d43194029989e316400080c10c4a00a424286c3005a18240228465019a00cc3cf80868067313c41d8c590ec62f6c62b80450f66000431283810aee280c002803309760bec2ae8b9b007231645ed8c4f0ec620ec00086250182227c01b88ed12ce1bfc4f68aa1088e1a6201cc7d9030a2524223854302be05b41b38a491516274a019c00108ca313c62c87630aee00cc5018bdb000a182441d862501820ae413280e9178608b455a8037007231645ed883b0f6500e609d87c1010623b42aa81d1036601d443f85c4806f21c421a889e8067316457f882e805b00040608625090a1b0c62c801508ca0112014cc4f18b22f6c3b18046801b3164501869b12122f6c3b18609139a2624573806d001a215c4fb880105f601a425d8070803f118c34d80c1075e2ab4032401b867605e200bc079035d005631286a5019900363cf879b10ad002e3128079006a22a417d4001800222e462740018016005c6278001001a006c00a800d0c3e002c0008329002e01e40148368802b007c016839f0c3e0ca4237857309560b742af82551152005405c807d036e0fdc27e402d98b22f6c62781c105da03f200fc83b073e187c005832908de001428a830506de165c3868369075612d45e3830b0bde00f462c83350ada00a40f5805902de01f42718171003e24240ec804900a6239429f4029835a06ac16d88a88037002c00b800d0c3e00041948369075622a403c8c07168a2102006c00d000a0c1c627400d8002313c005801708de0dbc2cb8c5917b620ec01980b30052006c00580010066013c1b78c59002e02b446180370976003200dc03900160dbc62c8597141e00dc25d801b08ba002c627883b12120a3c3bf857906de31645c080b30b2e11bc32c802d104a0afc03e85f7021208a201cc48d06161964016807d012214b420384170bfe17dc132801b08ba2e042bc856d117608a2014c00100160fd441d836f18b2313c14180288067313c005800106de31643b18bdb008d009e41d8c0715c6169c38281dc8047020431f80f311da2352006c5970cb201e42f0817e800300040598ae7000a1a6c05e87090172313c00b800b1212259432c83d51152062c52a800d001602cc34d8ae70e12242432c83d5031629541fa8829129d0036248859b0d4e02643e64001801a12d400085ef0c3e005c00586590072008c04583810aba15e42b68595004e13ec088810f021609dc14688e6804f022c30f860f03d60964021810d0226239a011c00512122b9c34d8c4f0016008c62c860917b612d430f883b0cb211bc06d89cd13120fb4013819b1152095402e83af00ca) (q (ReplayFast.packedGroup 5 0x3341a18345071a07ac4b88c5900420ffa003c00108c6000c00485ef076220ec25a8c4f0c4a03040038cf9002a1874066897f06860d141c681eb12e2316413f802101c20f643b18b81086a1eec340800e800f00042318003001217bc1d8883b096a313c31280c1000a005c30e80cd12fe0d0c1a28007071a07ac4b88c5904fe00841ec8763170210d43dd800e802f000400185ef076220ec25a8c4f0c4a0014484869b15ce005c48489cd0d3620ec198802905f631645418bdb1312010200bc017003a1b9406d821107b21f1a00acc4f0002000c48489cd0dde004c62c876317b603f2007c0a115160582004c0050336313c02e8003001e315c0d58005033612d462780010c4a002400a802b0ca2062401c40098006315c5018bdd189e00043128005066218742108aef1212129c00f802317762ecc0048013072e166c4ab8a83030100260048c4f0d36242434384a717ba316430487630c9e2bfc4c487051002255c0958ac30fa20614562809f0a9a06541344023894e1a6c484828b131227dc2cd87d1072e2f0c3fc8c59030a250c095401f8d36017c54c874a801f00140cd8c4f00ba0004001800f15ce00140cd8c4f0d36242434381ab035a17bc41d84b50c4a008c573869b121206b40cd85ef076212d462786250182196425888a904aa25c462c83af07b21824559801e8047065c00b801d006e036c10883d9163900764bf819715ce1a6c484868704b62bc441685090f9a2e64288877f03a220543e0814b029e05443a78ac711fd005e4148909139a2b9c34d883b17462ecc06d857504b6004c284813f0655003e23183b10c4a03341a1808a800f313c5cd888700b5000e62788b9000a000c1838c4e800700140008625189e008c00184a30052001c62b800b10762f7400784a315ce00f42cd8b99110e0bec1ba8035007d0046564897f04b60dd4224874f110e2e6c49f80b6801f315c3d9400b98ae2b245018bdd12fe20ec00086250182001400789090d362b9c41484a70f362c543778889007a24fc436888705f611544db843d0ef61d1a003c0010c4a008c25180030052313c77c80051cfa39a4285802d04023e547c08a3109ce41d40dd8add0c2e082c26584f5067a002c08b8ecb003a287c3d3824f0732001c75a88991d96139c18784a31076313c27a8909024a22348308fe501f600bc52080571fd9001e00086250736118c3458117090a128c014800515ce00f42cd8b99110e13fc2b5803f06ea139c1278fd1154a1164002803d1732166c00b800115ce1a6c48483a7073625fc0cb830f094641d441d825b0a1220b42208a8f158e2a5c38f849300e6223416a80071402) (ReplayFast.packedGroup 4 0x628800118aa313c0028c2b00050016000870718a9000e29c8001989a313c0008005189d000600380030002192462b877d0c4a030441d8c0503522f7402a80310db2009404d4005800600043248c57000e18940028a0300c6002419384b501190026002800700c6000c000864918ae2f7419d86251406301441d89090efa1f545e48c5909760024002800700c6000c000864918ae189450180c100361194046400986ca0b44564868f0d2a061454d8262800f000c41d830b000e165c48480090032128c0618c4e8013002425d800b189d001e000862500060cec00683b10e1a0da425a85ef178e0c1400384cf09a202244b8400d800600043248c5717ba0cec3128a031076242418584810b2e003400c8645069e128c0cd86a5034e2b2402d807714f61d543f48ab112cd003600484bb189e002e62c8003000219245a88c56800f316400180010c920304003400998b2000c00086490c4a030441580078036313c23280448007313c0028307189e000c471879d11fa20d40e740038012001c41d8c5717ba313c3d98003096a000431280c1000a002c30e803b0022004c3bd891f113e1b1c191400b98ae0004312800500160cc40148bab0019001e0008463000600242f783b1107612d4627862501820014003805d002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000008080009000000000000880008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000008080009000000000000880008000000010100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000008080009000000000000880008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 103, 107, 156, 159, 175, 183, 205, 207, 219, 234, 243] 0x804000800a000008080009000000000000880008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
