import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xc214427849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0xee1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16224446889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc59833)) (.fork (leaf 0xb215422815) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x15224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec35863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f89d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21d42a835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb355f2bc)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e22c457831)) (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f897) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x117195) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1642b817) (leaf 0x12581a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19a2744888d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x20238440861)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbc5712e0)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc214426811) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3945a8a5)) (leaf 0x15e2b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f821) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762d459893)) (.fork (leaf 0xe615c29813) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b452825) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc05792f0)) (leaf 0x1de2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xe214427811) (leaf 0x11f88e))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c31847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744a81d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4c821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb615c29843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f841) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21e434867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2444788b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca29451825) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842c821) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d80a)) (leaf 0x15e2ac5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c2a853) (leaf 0x120890))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec578ab)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722dc598a7)) (.fork (leaf 0xb215c29847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2744688b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10f1bd)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d88b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1de2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62d459893)) (.fork (leaf 0xea15429845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb155b2b4)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61cc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1341680d)) (.fork (leaf 0x1422744a81d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e88c)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1a214427849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822e45b839)) (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e62dc59893)) (.fork (leaf 0xea1742a845) (leaf 0x123896))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15226444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xba15426845)) (.fork (leaf 0x1822844f899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x87)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb4561234)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1622b448831)) (.fork (leaf 0xe615429843) (leaf 0x121812))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xee17c2b853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744680d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842f821) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1622bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822c4578a9)) (.fork (leaf 0xb615c2a853) (leaf 0xc8589310))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13a2644a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2ec568ab)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844e899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x79072)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1762d459833)) (.fork (leaf 0xe616c29813) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x720dc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728e3)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x1de2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822c4578ad)) (.fork (leaf 0xc214426849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xce18c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b819) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be36c4f89b)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778e9)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5d03a)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xb615c29813) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xee15c29817) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c457831)) (.fork (leaf 0x1a615c2a853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1722dc59837)) (.fork (leaf 0xb215c29817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2344580d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc2b853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba56d236)) (leaf 0x17e2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762dc59893)) (.fork (leaf 0xea1742c855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x18628c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb255d2b8)) (leaf 0x1da2f4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722a453889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f23c)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xe214427849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c31827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a839)) (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62dc598a3)) (.fork (leaf 0xea1642a815) (leaf 0x123816))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742a81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11a804)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b454831)) (.fork (leaf 0xb615429813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043f87d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x16e2cc53897)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x10aa13) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc56831)) (.fork (leaf 0xe214426811) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16a2944a835)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x73066)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xe616c29843) (leaf 0x122814))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b435863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728e3)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc0d7a2f2)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc568a9)) (.fork (leaf 0x1a214427811) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13623445883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e2d459893)) (.fork (leaf 0xe616c2b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043e841) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be36c678cb)) (leaf 0x1d62bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0xae14c23817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e434839) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d88a)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822c457891)) (.fork (leaf 0xae15429813) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf61742d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac578ab)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1722dc59897)) (.fork (leaf 0xee1642b853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbe16c2b853)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb9d6c236)) (leaf 0x1622bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc598a3)) (.fork (leaf 0xaa14c22815) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e899) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c470881)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2844e88d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc2d7e23c)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc214427811) (leaf 0x11f80e))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2f44e895) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc54839)) (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12e25449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xea15422815) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x4e01c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xe615429813) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f861) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c668cb)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe15c29817) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e638c59873)) (.fork (leaf 0x13e2444788b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b839) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbdd742e6)) (leaf 0x1de2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c4578a9)) (.fork (leaf 0xae15429843) (leaf 0x120810))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642a819) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101f7)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0x1da1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb8d6a236)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xea1742a853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x129822))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f470881)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb0d5a2b2)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11e80c)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56891)) (.fork (leaf 0xe214426849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x104a07) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1c5)) (.fork (leaf 0xee1bc33827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2744681d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2e45a895)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c48821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x6a054)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1dc39867) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0xe615c29843) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220438841) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2581b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1181dd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c6b8d3)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc48831)) (.fork (leaf 0xb615429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x115623444))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc53897)) (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbbd702de)) (leaf 0x1de2fc588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xea1642a845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346584d)) (.fork (leaf 0xf61ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x10413f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439835) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb2d5e2ba)) (leaf 0x17a2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1422744681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2c43b8ba510e10dfe36289bd132d0df656688d506750da63e48b930f8d0d7e5438a8d15c10d6e0c5856b04310d66566879911590d5e1798acc85df0bbc566435592d22114365869286a720fc456435192ce075a1a7c3f116920fb21a5c83f15a90d263b88ad085f32b3419982f8868f0be4566434587320e4c0ea431787460c5a1a1cacb152221ba1a0c1e7106e1d8c3ae433f959605fc150433d83ce1d8c3ca875c867708ec17c4337890a12040ee4329918e233c570432794e22b52192cac7012a0c1408a431f8e322b1a18cc9b113722b8218bc39d03a90c4e0a1814503b90c4656582a1164e0a72187c4bf158d0c36211841f03a90c2e1fb83fd03b90bfe7bd8f8a849b09346ec42eb849a375a173c24d1ba90b7e1268dd283ff07fc67742dd83fe33b216ac1ff19d50b4e0ff8ce8859b07fc673421184223382165c21119bd0ad61088cdc8567084466d42b184223362114c22919850abe1148cc0853308a465f4295845232f2149c22919750a460058cb2851f08b462e428b845a316a143c22d18b109e61168c5684ef082c61d4225844a30aa13ac2251851089e1138c1c8463089c60d4207981a08c41038bfe84d708c45fd426995821a7a02ccac300b1099e4ca8bab133109964ae89b7132509864038b7b1009097e36e88b084bb2b1c022811084b710b40ea42598ad209561bc83e8849f1d2c3a68ae0849b37340008dce849307944b58acf01160202120c9df13c2075a11cc7cf16e21f3211acc33186a026604c8ace815f1acc0578aca845332dc0f38cb88423335466b818d8ef62b2c0c68ad2841b33145908cc6841333c4679879083ff338c0f68ce483fb328c6508c77163631e20fbc11d1919002e0058c9d191a07e4005822b045a32740fb8c4d18ba31bc005822d041632740fb8c9f190a321c63b8c7918d6316c11a8c4a83f3318458b8c6283ef32346218b0b1889002e11c81fd045a317c1158c51045231041128c31042207e40ff8209041a07dc0058f891f0e2f02005c00b179d07de0fb8bdc841b08345f3420984122fd20ffc1ff180907e60fc8c148423084461141fd845a08ac1058225044e31cc63a8c6318ba31346278c45187a30ac60e8241040e07f45fe8bff17f22fb40b08bea848330343928c08847308b4115820b1912322c63b8c79046631bc62e8c4f046b30ec6198b03186908ce63c8c7718c22c4c631423184622fa40f08bea846307f45f6422d98a607a462a422b841608a461f420b845608b4105820703fa303c6088c0917fa2ffc5fc8bed02be2faa116c227183d08ae1128c2c845308a41138211184108a61128c2e844f305c0018c18844b30940f28c26842307e41058c1283f307fc0fc8c0283ff08240ff8bf2841308341048be4841b08341088f871f0a2efa108c00b179908360fb8bda841707e41038c0083f307fc0fc8bf083ff08240ff8be2841308241058f851f062ef2105c00b179508260fb8bd8840f07e40fe8bee83f307fc0fc8be083ff07fc1038f831f022eea103c00b179107fe0fb8bd683fb07e45ef81fd03fe3dfc7be8bb683ff002c5e241fd83ee2f4a0fcc1f903fa3e047bf8bb883fb002c5e341f997aa07de5618bd080172afc5e1400980122dbc00541f580122db400541f380122dac00541f180122da400541ef80122d84005400780122d0c0054005800a2bc400341ed800a2bbc00341e9800a2bb40034003800a2bac003400180022ba400141e780022b9c00141e580022b9400141e180022b8c00141df958a2b0456e41dd95862afc56d41d795822b1456c41d5957e2b0c56b41d39566002a0e8cab10015073e557800a839b2a6c00541cb9532002a0e2ca4d001506de4e7800a835b272c00541a39232001a0d0c9010005067e3c18006833b1e04003419b8efa001a0ccc6b9000d065e35b8006832b1ad400341938d1e000a0c8c68d0005063e344800282f31a1c00141758d06001a0b7c681000d05ae33f800682d319f400341678cf2001a0b2c64f0005058e326800282c3192c001415f8c92000a0aac0070c8e00120a6c0070c8a00120a0c0070c86001209bc0070c820012099c0070c7e0012097c0030c7a0002095c0030c760002094c0030c720002093c0030c6e0002092c0030c6a000208fc0030c660002086c61b0011042e30c8008820f17b400441058bd2002207fc4e90011039e273800881c70e3c00240c9871a0012063c38b000903161c4800481870e1c00240c1870a001205fc37d000902f61ad800081770d6400040b986ae000205bc355000102d61a9800081670d2400440b1868e0022051c1a1000902760cf800481370674002409783360012043c199000902160cb800480ff0654002407d8326001203dc18f000901e60b3800080ef058c000407582c20002038c15f000101be064800480db031c002406b818a0012034c0c30009019e060800480cb02fc0024063817a0012030c0bb0009017e05c800480bb02dc002404980fe0002023c07b000100c603c8000805f01c4002402d80de0012015c067000900a60328004804f01840024025805e0002011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b3a305c1e50101043e0878ac682330464563411182222b1a089c113158d045e08b8ac68c1307840194391800a0e42289c51315a5181e28d8ad28a33146456945178a2e2b4a039c00300e518060f3875c85370a6c565429d853a2b2a1a6c00706990a7e14f8aca8bff27d456845fd93ee2b422fdc1f5155917ce5388ad48be3002455a45ef94d62b522f6c8ad159917ae5398ad48bd329bc56a45e794da2b522f1c2f515990bde17b8acc8bb7079434945d7915e2b322dec8a9159914964528acc8a3f002431042998a3e149456f42878f1e28cc3e6422795a228ec274848a81ab0a6406a8cab195a328c65081fd044e03546558ca10e86328a113cac7029632346488c7d044e07e663086e118c503562de8287191a07e41438c8d0bae16f406a822718fe319413c8583046a09d4118859904d62fdc57b8bf88baf0a1c64685bd158e31e463e80d5044d07e663b8c7d03f2089a06acc6101aa318a221ce8d08863a3a2eacacd118211622e9c3a7075a07522e8cad30bbe2b4c0c582288b9f264c5d389988b9b34944098d268b930024301862086b700bc014835a8b8f2b1c06981490225171650f8ba9142d16662cc8c0a850f0a1c64a458d8b1a3d3a2dfc58d1e9916f61438c96846b08d461b45838b06311a2ddcf291e5615e456945b99c7a0ffc71f45b79aea220c6bb4237903e08dc0ef800503b916d66d983311b6116ce6c18d851aea35dc6b48b411ac116c64378aca8b5f23a445245ad8002105c2af45ab8dba22922b6c56d15a516a61bc851a861f0f4c57a83ce84bb0c3c56380df04b9169e51685488b4b06244728aca8b470e5426d84f88b43291c2518a168b3f2b1c08c8af5022916762ef82968b372b2c152829e8a2b2b340da830305ed0d0e56586b1068506ae2b981ab0a9513de3ca879d03ad0cc64768acd066223cc5654291959a0c24178428b8d621cb213bc1b505e108ce33a867707dd08b63d687af03ad08ae28a8ad2845315dc27b421183c21942106c7a90f42075a105ca2b13b213fa0ffc48308fe2b7a005c20d0b3607fc108822519a608a414582770016082c115822d1966328465a8c6104660a446318c61194632846198c3501e61b9c56342919876313c1488c6319461c7c622429198ba312c62d8c71190a07dc64c427784ee31ac14881fd19010a2e14881fd0516321464d800b1969166e1048cfc841b3444687859b19fe08322cdc225199e0b2c16e82af841233ea112c2af0b360a1c64d82250516321a2cdccb1050e32546468caf19462c746504287844a320c6408233044f081c6334225840e09dc6364207850e166c2ce8225044e1664103459d846a30e22cdc583189116666048677180d165e6df80071b8116566fc80051bf5164e703893b1c11164676084e11d85163e5688f1f147a3c822c6cad11e9613a47a4458b9ed607d47b6428f9ee600247ba428b84ee31c414785830456313213bc28b0b1608d413b458b8b06312a2c4cded15a60dec6f54297852e2b2a2c3c35103ae24b44c942c59aea0b146bb458595aa0e241a88a6a8b07310c0578c448b030234040457f959e105c1b184528acb2b545388a7312ce0e222b0cad514fe20b4538455f86e60e9c1ae455d8cbe1f422a4ca1f175a286229ac69b10ad148636086570ca1143e0c680af10d60a5a286c4e70d7e1b040eb450b923e28ac50e45099596177c28185079596121c282c0a503b9140e56581830911096e214825a85430a84565450180de01a413f44ff94322e6c51044fd89d22b4227dc6dd11d21cb227cc30b03ba01341a744f786f2144227ac9d513ae075a279c4df09db014c1f444e995022b52273c731032e139639e81de89c708f411f81d489b315342a88ade89ab1c6c56344cf960a0a0a266c2a702ee0a12260c115118112e618981dd007e046a25ac5c105560a02257c189052d103e2a6840f07a5128e497893503ad127606b80db03a9126e27083f2832f1cc40cb872c89332b4c03e80a30a2d123618583cc891727bc5684489854e0a7a243c297053a01f4237c2a903b911ae5168ad088c723044618ac7098e117604a811088b728ac4928a1886a325a41a84459959a1e4c42388a688af248c0eb445592ce248c4ca443d959a230421e44478d9625a44ca44459182229a221c97d12f6077a1f2c8e907c910f6566878b0d8623a4454443b9a56350221acd75055a35da219cb790e6d0e2e544838a85e30bc456644318f2610be3b2875c885b1f8c3f587ca883f256420f442b94f62b82213c19503321cca212cf3303e23cd21eec9a507b9108e59d82f088433a342438e8e883f1d044e8441991822b34195837c8827398473a440b9d9a07bc7674405948e288a1f1cf5507c50f9e43b8aca87cb23043618799076222c21eec91d06fd0f6637486f507ba0f620f9c1f31ebd0f8e0f98f5c87c30f7439943df91821e2c47483bd04be259c1d843818fe60cac1c042f3959a0bcc59b82ee87bb2ddc39a43d98dd21bd439943d78f32287a1e3c56907dd0efe35f8692877b1b444cc43b9901a204457041f39eb207cc7ad43b7934a1b144e083a0871b19d41c643b19092211c0eb43a1924e265a1cdc6ef0e021cca1c7c72d170a1cba1c6c8e90d861cb21c5ca8f15c10e26422884303ad0e1e3cc8a1e870b1b2c38a43538c1a2b34460878b06a50e0e3c78a228703) (ReplayFast.packedGroup 6 0x1f5e7428e9a8107020c30546e99bb60d9c6ee416b80aa1ba20b3c16b02ce1cba0b7c7c902de1f3a3eac4f714310b7677d8f0a855f16d42c881f30b7e0abc1f182dc8be329142f847c790fe077a3ddc33515bd1ec63c4878d03ad1e9e6a98d688f47196c0eb479b938a1ac433a872c8f0f1a642ed47858e6e2e0439847838cc21cf426a47818e761aa439947698d5a176a06ec8c10ed1036606c80dd03a91cae45c872b11610d9e1b38ace8eff155402183ca8efb075c3ab82108ef717842f74775815e02a4396477191721da63c588b08ebb0734570475b815e0484396475982ba056c56f46198a4a2e5430c46598cb208420bfcacb054e05fc37a47578f461e7c0eb474d815e02b4396474b86560bea395c7970f26075a393c65b04211c9601b845c8e43278c56a471f866202bc396471d830e18420d2c173034a184238dc7a5148e285a38ccacb0552029414d41a38bfe068c245471791721c563cc88b082db09440b6470d83aa138c0b646ff94fe179a37dcb0508a11bd6565829f161a0a82274c4e90bcd1bbe3cc8a2d14451176563831508b91bae1b1835c8dd300dc06e81a90c111b9e1bb835c8dc70614308421b8436087c0ee44d781d2135c25944e989d22b42365c7990b4d1afe27886b28d7b276c4ee81d68d7724e44c944c989922b3a35cce9b1d3a10847408e631cd91ade566878b117217b235acacd0f461b942924119958e046458081128d672b4c2ef81890a211abe7738ef685bf3b7475c82de8d473a4c75246a19cd23a0a34fce691cf91a6e7218e588d2f386471642b39c3238ca13ac27505651a4e6bd8d908d2335ec6cb464b859a3592307cd4f1ac916666a78d6a85630ac46a04209841234722cbcd051a3916561048d168b27341468b458f8b1a16646c9458d883e165c6be441f859a16546b342cd859a164c6a842cd8562163c6a142b1846e0b34696423784120ac468c4209852608246834033801e00340f08053068a00ca0f7c9a903de107a040c1e501ae022c1298080845f20641178236877f259434c81e510721ab41df443183ce277442384308b1723dc3504589954a2a5a02dc60f00b5081e103864a846b081c64882350b1632a2149c207052616246494425884a16322dac5b50b191a3e77f8f108d1b3c04787468b9dfe3c3a344cee31de51a1e7718ef08d0b3ac417546839d123a82340ce8b1d3d19fe7448e9e8cfb398473b467b9c72393a33cce3b1c9d19b671d8e508cd30b54712424d9b3a0932332cd9f049919766b98d868cab35c46c346519ae63622327cd491ab5002e0058d388c9b002c69b464b99220a4a103c64b040e31a2325cc6518fd0a3e7b1828e85bb3d8414742cb9ec63d9a157cf611ecd035606a8d2084d7035468f400b81aa002c691422584d6342206ac64b055e0b7416580d5044a3342325c26b1a1919261358d0a851f3d9414741f39eae07ca2c6cf450b1916fe7a085be884b3c7421245b59e3610922c1cf190b05164678b858285d73afc17542e79d7a0b9a205cebb08161644763440b88163b4a16acde905a90b4e6f382d2856b379415a42b39bc20aca126cdaf04990a566d6829484f336ac13c42759b4e09d22cccd790b2f358c2cacd4d0b2734fc2c7cd29059b3454158c2091a050a4e65382348413162c10482cd0562332465282928413082467a458b991e16266328c7a84632fe411842ff97ee08c2147c2ff051e162c7b8428f851e3de217fc2ff0b12162c7b74589851e3dda212c4251e62163c7934425884a3cea2c1c5831e5e163c7924583884a3ce2175c2eb0b223b2a175c40b1dad0b9e17385911d910b9e2058ed485bf0b7c2c88ec485bf102c76842d585aa0b7c2c48df685bf165470242d58b26384a169c2d305aa16246fa42d58b2a380a169c5931c210ad615a82d30b1237ca169c5951c010ad62c98e0e85670acc15a85891be10ad62ca8dfe8567164c706424d849a0acc2da8dbc8567165c6e5429585d60a542da8dba852b165c6e4427985ce09e42da8db884f3165c6e3427585be09d42da8db684eb165c6e2426b84d60b5406a8ccd056909ae1048cf8846b08d416982b3052a332a11ac20919ed08c613c8583046a09d4118826b0b31191e3328045158d19165678eb509923ada290c4f70946075c3388520890f121c56543818fee0e020b6c1e7037a06140b64643959a06d4148464183ca0224040463f959a23a42d5463d94fe2b4231dc579143d157e000855e8abb203c2ae40a783ca033405380808c7328b43b887ce8c6f16ac56644cf854e05dc26784cc8c6b0784290451b95a629241bc851a885f079c2174489959605fc244463383ca022c20d80808013002455a463183ca0efa1bec8c106f90d560f2835486772b34182833a8c5f2b5453f89db14d918b623b8b4b08f1160607081e50152106c12385808c2b017c03684748beb11ec5848474897b26545c6899a85eb2b341788b2d05e907d625e81f50aa217d430a462b91522b32065c1e9019514462888ad28c5321d4565462790e62b2a312c00711f9112e2258ace8c47000448241f183e2293a310c9f115a1187e0fa8614822b0454563461d8e2a2b1a30dc717158d18664558acc8c2f229c566435d80020d72309c0030d0918460f3816c88931124567444d889a2b3a227c44f159d114e2298ace89d707bc275445188a2))) (q (ReplayFast.packedGroup 6 0x2b1c63c8684939f1b4c4e74a4d807a087c0fd4a4b93362e244c94a49848224dc311400991ea0022237c2a708dd290e5638043062a043a51fcac701a20c924adc95b12be075a51ec36307261d1a1d1c1c9001a0e8c01c8a148b6736142d98d5f1ad128de1cb825885df0bdc58882ee946b25744dd85ce945f08ec25a4a1d87de2d1c1f646e789de1b9a50ac1d5093a1822505c6730f1a282632b8210940f206c2d881de94071e3431a44af9596177c2574a0182e607ea054c0e10151278e4f18992879b0f3c5a283cc815302a430540cd819a033c0ea49fd899226621c8c36d072127de3668eec8beb0de42fa49f5968a113a115c4cb15a6062411549f395a615ac28849f195a615ac28c471d8a562b4a0dec1bd0e3927be23b8b4708e927b65678453160211324f5cacf098e025422745fd8bfa2b424f4c37915a5279e265800303b918864cc8267093517f63108b8f0bf912361cb848c93cb061c2884113807e044a132c265136e278e499858693b32b2c14f8b07053527460b9831504f9273e4d289949397131c3bf46bb93261aec4e549cd9272272e49b83b0904b249c41249c99466288a4e3c31d04f9270601f83cc93530cc447289a9159526e656683310672233c30c485195a2075c35e88508d6f1adc56649a9815a0a5a4beca9112f91ade47286b692fb2b4c4a18aca92f7024c22749758bca17ca4b9c0430ab20f2a3b4c6d70ed125be566860d01be207a4b6c41501be134c429496b89be1bee05684708aff105c1b186fb0afd139639d84e492c71cc45bf873492c326944cb495984fa021c140495786ca0f4a0a4c6750e61051e0a3814915bd05f60b8817d0c21255620b83770dd5253e07181dc929b1dbc51687c88ee323a43b8488b926216ea342c2070526052c646422795a22424113464987922d3c1e84645959e11245ab844a8b7726f436e8992855f16ec157458d8c8a1a1216fc88b0c8a0b7a205c64508150bfe17f864884eb1ba413a42b58dd20ad2118c2ff046216346cb42d38dd20b4a334c6e90cd109ae17f826a844b0bfc112420984620bfc10440d585fe0352325c2ff0462192a20fc2ff0462107a2cac23105fe16522c7c2ff0462163a4a4c23105fe16346c842b185fe08c4158423785fe08c411b429385fe08c4149420785fe08c410342cd85fe08c41668d6a8c9f002c32745b58b7616d2212c5bb0849160e2dd85828b2316ec2c8468991161a22343c88b0d0d0b9e32282e685d7191475982ea928f222c76f46cd91163b82364c6c90d9a075a4a1c1890c212506566832d0675248636b8969132524760ea825b06ee11c245dc8bb11fd246e0dd81bf03a916be2d78acc92332b1c25f87f2922f2b3417b8b19068d1b0636087a90421196636087a90cb1244e0e381c903a9242e21a8d82920b28945148ae091f7050433584e68abb157432f880f11f5240e27089bb06f211c2480c89f09d62b7a47fc8e90f4a22c21bdc37b15a523f606181dc8fa31f4447dcb8f0f9523e656384bf11ef00e408848f39aea0b0c6bb48f1958e037c182859e91db0ff401f83d091bf18ec56948dd95aa20fc54885ee91a31dec2ef88cf907e2b2a464cacd060a0bd2463cca30e86328240ccacf1cca108440c48bf86921dbc14248bd82a2053c26c48b38c1a2662457cacd03820cac17b48ad9e06132c78248ab959a0cb406885e2915308c417f82370b9a10ea453c9d30bd522965668309036a0d1a451c3cd113f0fe41fd8ade912f0c2c1b783f282272b1c0898aff022d225633386530421224e04782a9050911765638043098e117212bc82d10662b2c12b889186560d1a447c5b91c8d22160f985bf07c62212446c52d15a5220e269841508e1046637086c50231193627089bd07d1002e17f864d111a344c111888300152236135800a8447088c67f488b9db21c8476d42ff998a0d2466342318462191c17f48859ed20a3a441c22501a9220636b86ab0bb521ee56680d106661f9243cc0d10366213243bc1b510eb15a42a548738db619bc393487195a60de4025c5690a2100d602580350c1108a61148ad28997280c50081de8987130c2658ade90df07040e18a1890db132425d84bc90d71b5c355873690cb02bc358847490c7075c106885690b313844dd847a90af1b6c33782108af715ec2b58a208297328c0a58ca090a712ec259476d95a21db4428c9090915213e36b86db03ad213602981748e5f274c53a4175806e18220b4c16902ea1cba0b0c16102be1cb23c1ca910bc211ea330cac70e7a19843c18b7d0c3520d639f874115c11e0e3c18ac6906315ac2a5482f8d5618c2412ca330705208e56681c110430ccc179477394761dbc1b4475f83ae08343b9875e8e8f0dd41ae4083813e020a3a2c7470e8a2b8240fcacd061206d41ab477790161ddc4034253951a094a40ec80b03bd206e6ba88871aed206673682359d023a5a103c20703fa08d240bc0450cc6044240ace471013387471847ff822a044430a802b03b91fde7818a031e091fce08a802b0221088e69282231a4d123e746848f1d1d1d7e120875e84572b4c1158b490a311fae7748ef88c4f352c6a945b19aea22246bb419b8c4e066c2d8425394860022128c25104a607523f4c245048e07523f2cacd0612069c1ab47e1994632843eec15302b207723edc60103ad1d7e0eb875f0c01) (q (ReplayFast.packedGroup 6 0x2dae2708998810302ac20d808094171b3c4998a0a96d31a7c16f4b6788de07740498284961b11e4586847a96cb0dcc1f44a559a9610d46a98a5496c70c5444945f1937e17c2311c1d712b6188a5b0c1f9191a231c11b42a188de0a82149c1f90526293a5afcd551ad229c25aec9471c692d6e492892b03ad24a618582b9113d0a4e46382928f1b24a43c64b5991aa134c5744b57828e1d643984b55863a22643ea4355815e02b41aa8aca8df7177c37d496b86f2177c4b54b53815a2d1a5a8c2791afe36525a7ca4714412d2e20b81d49693213c5374b4788e22d5c2394b43968617ba5a2c81913f51b3611d891684f31b3413c42758d9a09d214ac6cd052919963668664849b1b341264b43974217aa5a0ca7710692cfe56781dd066e0d942284b3d89fa17aa3cfc0a508e90dae20b836b06b91106523820d144510762638ace878310745674049959a1e7c31f40318062012423843b395a22cfc5118367012a0ecc33b8211157a01141e0836306ca043c0ea8027168213f447d8acf08822cf25a0c48b069222fc308806b16810ece1d98a4714392d0603e81dc967f274c56a4b3d92b20cda031c47b00c611c259dc5e10be52ba625b84150965275e09781290cea2ba23b3c9d70ecd189e6c185b30b6e189a59cc4fd14fe09f238ec71d111a077259bc4c7159d29c621a8d7e93cf22344f3480582de29c43e7479b91de1e6a35bc8270d6d15b640388050cee15b41f440f1901a204418c405b80b603c259ac00503bd2cce419877093cf1c744f34a8180ca2a02596c08f02350a76565832d053a01f414b4b2b95a6012c2b4807f80fe181a025c04b15a52ca609281290f121d943bc8b0693bb277421744878142121a4f9cad3031627ca155c2ab054a2b7a58ac93916292c965168b2093b32b2c153818313b12c862b488de95f70fcc57d83ee944f289c58eca4114452c6e41b883903ad2c662bb805707d12c5e3bc8600962b1b6c55f4b138af214bc50f4b1195b217ba587cad114591b366d1831d1b41035636680d51616346a06ac0d51a652c2e6928d271666344a584ce551ca610745674b078d7a1f6a3a7c4fd089d1d263a4874f03bd2c1627e85f2960708f4278894294cf2b343d28a669603025418a827d166a09ea57fc4e90db3274c56840c581c6031422841b994ee229a067c1b9019d1b5636a86d903ad088602b84db07d10876110821d15bd2bde0ee846f01262bd6032806900ba032a510ca21172e285a578c60d03820bea577cacd01be0c24211cacd08460d5a576cacd06061fa41784aeb8dc20d444c94ae9841a1ff238ac8e70d861c52573c6c311612b96523838295c72b34182849d05e12b76405876b0f9d296e1418a5b01360c2a56dc8e10e7e1cda56cc41d159d2b5e53b8ae0957b049c55e4ac9959a0c1406f82f0958b13bc27888d495870a0c582828495832b340748822957f25744dd8992957b13dc31a4abb9aea0afc6bb4453959e114458284528c3f170c30f4ab989c228da451c93712720e223eacacd05e22c5417b465d945a1f52328c65d0ca235d46bb8d6d1ac22d046af475d95a229fc245461b927228620ccc61b033218720e8c1d10eb9224656a85e7174a17aa41ecacd03822242374cc8d03f2081a344c4d911451a1e493883c85d70bac34442b585d61a1a13cc279056909ae1358d328d9b035469a46898d9a1a22205c6cd1ddd0b562058e931d550b4e16986e905aa389a54cc2d31c45251e1698e208817102c4a342e79d5e0b9a46ac0eb153115e62bc8ad2863b0c7446a8ac6953f13d454f4aa7959a0c143f485e291771b0c45d474b8c1a0c1406f81c10e9527ae41987991172097a004ca45001126e627e89ea91f713f44f54873866626e23c6c78d10e5229e4538ad4909b04dc47d40cf819e2132501cad306f215e428849c390662b5232cc3a7154d05d6495865880a301440ba439d873a13bc4aa495f8cde280a3b4c95f0ed10bbe1778acc837b13c40de42539386094a2b8c571066a172230cc61915991a7604c8ac10d3909a604c8268921b0d9c560890c8b2f0bfc2cb4ab7907220dc55ac939126e075a559c93904812ac654885e8955f13bc27881d4955b20cc2f34aab8da22aa6472883f01b92a9e2778746954b3ab41734aa380aa1822550c30705fa2b7a54fc1d7041a1de44148766953b2b5449c8a9b848217ba54cc0ed03a92a5e06f811a8ecf1d9c30046598cde1962360c66f0d812a4e1828280822f045c588810e94c329845684a8b81c203940ea4a8589ea13fa2c6c58d0d0d06a61bc8ad282eb033c0d481749507155444f83cc80bb0174030828095032b1c047859e94fb3a5c4fdc9471d52102a26ac9fb1e090a8e03882a280d301a4037828080cb01940358280890f007c00b8acb065a121a18fcac7063e2dc426a481d901e207253cc8e7116120f649d889f07a520ee41e883b03ad29c60cf81de94df24c44de899291872b344618a6d8b7a2e8c30b4a6b9262292a351ce3d16aa38fa16fc6a305bd11a62348e7888af24a422b4a69937a1cb2533cacd0a4a2e1c2f646d392b6075c49b89928d0b1a143698c63040e323446380d118ee0a4a342cac718f21b84631868494cb06bc0d981d494c31dbc516848a94bf031c0ee4a5b84fa019c1414a599596357c2db8a559ad235fa4f8cad30ad6145c5a589f0949f) (ReplayFast.packedGroup 6 0x143e43e87c6806700ec01944418da222c2218cb7d084a22121efc4351abd0f0e38e81e909950eee27e846d0c890a6e565818315960a9c281871f053502ee2d289a880f30b3c1718ad1017601e456a893b06f224e44e98acf12aa12740f3835111a20eec0388a2d0f321444438863a8777079c22043b38086043a116cd811a96183a079c46d167101e656a8079012a2b3a03ccb37045a2b444e980f30176035c17682e900f2228441f8acb076615a41bc86b30ba50ece43a855714462b3c1d9839d09390ece0c48a0280f32b3c07982e905da02ec1cb88750ad20de403c80df05c60b3c36f839d093a0ecc01f83c3077605f419b80ff14de126c4c943b3821e230447f422d95a2274c0798079059e1b7c2ef88cf0ef62b2c4b4896708da239c567822d04be0ecc0f388c106a219bc1088045166e043a1d9c39d093903ce56880f284cb28b43cc8a1881f70cdc56740f3945a13fc4e98ad481772b4417182cf0e422e1456a80f315aa1c8405e80b7017625a442485e709fa2b3c04a84c7089502ee05b80bb017a000406f8ad5170a1c841bc8ad100f20b3c116865d124e24e455a83b1159e131c476826507be03ec228844b090a13f451684310eca17fc31d83b287bf2b5449c8acf098e00041d880b7017a1c845678095021e112c274898512fe0f7a079c49d03ce01dc220846d167228b40798a1888db0254567444195aa24e449b83510762179c567809516710ece0c682bb8e3a144a132cacf0bc22c1404a86448323177c4f9415d937a24c44cb415b85762b7a0acc675148e20020a9c69104f103de56a8a7f155903ce45087af06a2179a03ccad500f22b3a071c4e1137611ca03ccad102a6038c3d2807901ee03cc17182cf13a605640ad89d30f4a079c516861b14320d4455a88490bcd056e24e8b0f0002186c1d8836301fe179a0acc9d30e9e2ce420b849d00ee01c45018a2d143d054e03c85e1119e2b444e98b1113722cea07fc3c108a103d651589d31431038e3d286df05d20b3c17682d905c603cc5c2856901c603d456585df170e0de447483970a96154456a8b330a06054c25a8ace81eb2b540718569170a23a403c80f701e6036c06b82e305da0b3c17486df107e22c407a83970a96155c59980ff16662b4441f83c112ce25a42288acf1652075c55a83b281ff03fc5c28acf073a2bfc24e89c700e221c20a9c54d117a0c2c1f98233093613745ab41498bd22ed458840ff8bc211b43a785e881eb20fc1bc8569170a034403c80f701e6037c17682e90dbe03d427089bb0c5a11cc1e085e10ef617a45da8ad081eb20fc1bc80f513262afc1e0844f08ea2b4427e89d3167503d641f837911d224ec2a58a13127224dc5688b2906a22ad43bd86ab09f61ccc33b823302a6056c0ae8a3706161374303852709b1038e06888e900f203dc07980df05c60b6436f89bd0cea1cb43ad80e3024a04a409781e715aa12741d8837701fe1e6c49880f481ff2b2c2ef850f052e062c52387fc81c7034447480df137a1b7c33a872d01c604ac0c88b4881c723a406f89bd0dbe19d43ad807905c60b6456a89e30782038c06f86df01a226f456a89e3078201e407980f715a2113c47486750eb61e6c41f89ef0bc2274c58240e384ca2b2c25785df01c6127207ac5bb0782113c23a8ad10bc21af458240e386ee11d2059c9bd029101e6395815901ee03d43cc80b30e422e145688a2d0d9618ec50c893b124e0de403c806d0146038c01689c280f3144c03c807d093a00b405b83d081671b7c0598b3315a902ce56880df15aa1dc451680b3111624c44b38969088102ce4f585690e5605641bc80b3005a01f4051851c81670ba44f582ed0ad20e5c2a583790e5602cc08380ff07e6137426c40e381c6028c0ee471791ce209c38b49eb95aa1dc43cc8ad1145a286449b893b0c3618ec36580f305c60b3c1d889eb06a22b3c0f38955093927ae1bc8aff12b200b45c189c3804e0fba3b8cad113a62b52016c06d005a297a395c15900da03dc07a80f305c60b3c36f8ad1117e1e64516872b11d21dc416782d905c603cc07a80f70e5623a45688a2d0f321c8427f861b15aa24ec493893713d60ec41428a9300ee13f424e85e7016e0d441e888ed16522e223b8c7711386274c56a4b89818e14225c3c4dd0a3d270e31d8a191276249c1bc8b868ee3270c38b472b95a228b436f82cf05c603cc0ac88bf00da03dc07a8b850ad21cac49d8a13124e0de43b88b868e5703cc0ac8b8515a228b45678ad513a61e6451182e3059e1b7c5018b33050a2a4c038843f0e552e1e1428a9309fa122c2ff836707a223b4185871d00f614723b8c9c30ee11cae2d6849c88bf1aac49641598dbe0b3c17185e1119e117c56a8acf090203442ef8acb11ce01b40798ad10e5605640ee895913a62c120acc5df15962b542f0802702b22e1c4e98ad4970f1dec4b48967165216143378963137a261451b865c8e572b5453f85610bd2276c4b4872a8137026c1424b8589e213bc24e4b83866e2b3a467c5df119e2b525bfc6a31c512df65698f510bc23d4a2d9cd6f0b65242e3ab88e911610b0e16182bf03b9210669d82431a79092e5658d611ada242a121c24b159a21041218aca96f70c742de4b7980820ff41e64b7793ee3bea496c92d1266075a5bac64707952dce2678b6696df1a5c5b6c69304e9)))) (q (q (ReplayFast.packedGroup 6 0x11bc20382aa8f77033c0ea416782ce0f0a15ec3230f750ade15e82b697af0db41f944d997822f5c14943d3913e13641e94bd9900a17fa5ebc43d18f12f562ee8b8695eb11bc57a81dc8d9323043644ae791822b9a558cad5107e2ac20abc46f02ae0aaa364c6c90c2d09be237826f12312f4e02783ec96f70cc45bd4bd195a22f3e51689d309152f360a8815703b92f2e04b827a97932304361862a87eb0774185804f07e90af616082bd03b9135626a8f0282d32ad44ce416782ce05a43e64af5811e2bd25e3c89503ad2f1633b8a1c84e709cc37a4bc3863a230408841ab8aaa06aa5e0c5970b9a2e3a5dfc765091502fe05f80c115f52ef62838b8b809e0ff450e44b389a612ca2f6c8331172185c5c585ec97771b4430b4b359afe0a52161c887166a0b0a5c1c94717051a9e14986a69737392c28e4a69961e122a353c597171d0d761d2835c845f16c4479822e891f38a42dc8b9a87cf1fa457142df8cea29a2147c6a707cd07ce0f9828e8283123c16f4137826e0502173ce9705cd2e9e0688ba68d9b2b3419586cc95df2b340da8aee90832a6471a47db815e2d1a3b8c7570fb506c60d88770820b06c442040e781ce041222fc45f14d12ea6651874919412e9e18481a717512e561038592970738d45acce4b0b492ca602184bf0221166e190859a855f3a1c35082ae95733b943574929809a01ca2cccd4b1aa616645ca471f9d0e3a6a208cd4b083e2db41ef871e84f30aac2088278856f24a415b889e82b735d46bb82c502b508be1178d24949306bc55c49e79e06279c782482f8cee1cb238ac12b023e20ba33ec8c10e291996093812b149104be097884316510e8e008800f07450b4e33282d2849b093416946698cca19a2165c24d0cd107ce0f982ca8a3b147433e4b558a3a39ca2d2c51d1ce109ae13585a481ab03542d242959b360a52293cd310a4d2c4e2f08ad28adb0e545ac426184c215b2431cab510c51d7e58d875e89830c742604abd974e2b3255cc23d170516ae2d58acc93c7278c566419183222b4a0a4c14915a923d636e8b3291af047c55e4829937a2ae223ec4850bbe105426980a506f211f22bfc57f159d1d2e11d874a8ecf0c7446b46b790521d9a2f8c8f50be10dae1218b5486c30d841b54693961e2c4a206c6b71599048e33b833102461cc2116c40d045900ce0d9803284eb1a4c13a42af9d363a5c15740a78112029a5d1cca319422e8c3f04b5f863a0c2430b471f8e3e09d2503c09301950a7e14b8061053d1e6e6bf8152881b281c5af4279881a11ba0a0c1410f3508c6118827894d726ec4cc46cd959a0c0c36649b7936e29aa5dcc43b0b311a4e32584350d252ede4dd884f13311ab635683e0846b08d41734ba78d86278a445c7a51115281e5d38d7e820b041456f4815902a281a556c37915591ba6374829310f631da4ebc8ef13ad2ece3358736975b01bc2394b81994632845c087e0975724e449b8a9e806703940194ba986660bea5d3c5b71ac12e765ce8274974700143a44a7194e22b2a5d0c931171116ae47385aa973f102c77d4b9d96ae1a4a34bce151c5216e434b4b9b9c621a425ccc8e7172f1b7c06f8524972b08b421a8d7e93af1de44eb462d882a07fc316490180be240223dc41503fe11ea5c9cd9905292e46781871d1e090a6e4ec829a969f24c44e98b4e971f34bc2934b8994362ecc50b46d9961e1b6450f4b8587ee255a5c1c173128508be1178d268d23391c3484b8183da1d22206c40d05552df62c9843a963f018403789ee905720ac4404941959a03444a0427f84fe2c7c1404b6f887635525abc43b0c1d2d2619b84768d372dbc34d4b099c3e38c2582c60f16d929667238a078d2239b243ac8750d211f1e3e38005140d08b66aa8d5f14b235a411645059d0229f223bc47b08ee0db42824b039b2a09e24a7c43b1aaa35a2031c47b00c6253a1e7c04107fa0f3a14ec0ad05392be64988b4e80b319dc02c435d86e60d72556c0630615297e40a86908b1f0f4c57c83d085bb163c13a42af856a0b9c34589f705ba0aba410cacd01d22082527cf0307863c1251bc80b0ed61f32377c9d30ddd27ce36a81d713d719c41084609807218224f1c8e90b5e2e7c2de46978d2e1a6a4e4c0df0dc229ba4e3c19703bd270e4938a2293532b343cc88330c2d20be1c4882e929305fc28340a18142077248fc765156922f61d888fe915f247c4e44715907e1c52454c1e10a41228642186018ef21802447c78f145a2b7217ec32305fa0bda445c8e5116121f6689887c902b38a470a85b910291d9e3d087790ecd175e18e83030bad21f62ca887c8ce719cc10844318b0610c2442cacd047622ba43ec43b0b9921d67148e1f1c62223a420c17316051ff62f285ea8f8f35d41618d768f371394426866b17021cda3b8c1730c21128e35584a28b7f0c8c1ab43e38b7e0f8a0fcc1f9149d1cae42081f911510abe5be82ae8d372c2434d423183f22104118467d961219f2209cb09082508260fc82088c9707e4420864a883f07e4420841e8b2b07e42ca458f83f221042c7471f83f221044a442b183f22104158423783f208da103c1f9040d10ee420843a859b21040fc82cc8c9f2104327400b9082002c6a48d5c83e72df40f943e396fa0f8a348cb091cb916964208d468a4f21046a2451d9612397a219c4330e65) (q (ReplayFast.packedGroup 6 0x1cec4898acf0456157a0bdc17b0ad22b4a0bdc23b158e2b444e98a2d0a9615542a6855104f2179456889d3145a2dc4323888f03be2b3c0d1834904560f441fe817b0abe235213cc61d146e0c740ef8917159e068c1988321065e0d243da88010cee0fb444f82790b820a0a0bdc5e50c2225f40bd8b4884572b441b383630bfa08ac46a45d595960cac11d85eb0bca2ef21aec075127224dc37083df131a074c4e984ab094e24ec2f7835d0bca23540f38ab50c621da4057847106f22b4a1efcacd0baa1e641d886c88593037c5668799076225e2157cad500ea26341578881156a04bc56842af94223c4c0e98931124e16e47148e15126e24e403a84ab130612c449d86e1159635841648b1b0762352c5668d8d086a193c34280df01d2195417f8ac718ee0c7c64682cb01aa231c39d873d0cf6355c6b68d831726251c71a8e4b0a3a3cf456888ad15a63bd45678e65032a23545248cff17821cac52a83df16061a5c43a8e6f1dca108415742c99596074c03a82c9141e1b844bc42c9959a037c5638a0d09562634253893b0bde17941ae88d503ce2ad43188769015e11c41bc8ad283a724dc49c8ad505921c840e98ad3158a2b44516878f143d0b2656683b10591074e370893b094e26344c184ab131201d44988ad501be2b1c18f8a0515a21cfc3a0872115a61bcc39181d3105e29043a3482f95a215e405c8891114e179c2f0824305361404520835e8e8f29ec5a046f38dc224ec253898d1306262403a893115aa037c563831f140a2b4439086f314ee29ec5208a4510691cd63b582388de72b442bc80b91122229c5658a410bca1cfc3a0835f06f22b3c44183e90cee1d32280caad06f20fca0c7c579143d01d656a80750592063c566884715690f663ef87d086bb2b4c0ca8ace85932b343c586e1172e2eec5634269959a29b441d88c117322b1a05bcbdd15a902661f88afd07e501d656980b706ba24c406f8ac701d203b404c898909562634253849f12761b845678ad515a2274c516819511aa079c55a8179031e0f641f084e90de6113c13487e901d2140416480748a0305f4280894306162b2c1a788ef105d10ae46a81e7156909a61a4817306d101d603a827c832b0d8c3a340b7816e2b1456940b991a617ea05bc78f0e4203a406f8ac7131226343708ad1145a237c50f8a41148a2b5405b8179031e10ac1f040b7893e12ac04c892706ba2b4451689370e4224c406f8ac701d22624253893b0dc22ad40f3876511aa02dc05c844b07d213f433b8bd103460654134890c885717bc2f387410e7e072c215435d81be2b1c04c84ab131a127c34c835d0e4224e449b8ab503ce235405b844b09fa1cd21aec93712722b3c25581d703ce23541b1835c8e6b2b5458d85e6832b1cec0ca8734972f037c56688e90c3106ae49d81aa92f323a45f28b97158d22be52388ae83df25e44da81ee94cf2b3447483b114cd10c67838f3d08612bbe5698607164e145a475cacd0c1a2bba129c8eb04a5308e56889d317fd308618e8884983f1cf439a4c1d89c60a024abc30316f22bda063cacf06ca255c0638452906307043068ac5106125ee1b1844a892f2b3c2e0849712f524461b186588a2b1fa428a426984d2162c4884c1b8126121422748dd91ba2b5260cc243107e20cc2668aca8153022c0544c178dc21b4422e4c158aee015c3ac8b189827138426985ce9823274c1324c0f91821e2c2ae4add8f162b72150c2a115952ac656a895d11bb2ac45da88dc93e71af456a45bb8d8616ec32b85868b7716ec496896713e5303656784c7007e2cfa605c76f14fe17fa604c9d315a1301e2698258980b0c2c15b8c03812609fa600cacf082e0d8c2284bff89fa17ca5fec23b0606133a5fdc4e109362bf41f84bf9945613fa5fbcb8f0b992df66898cff0b9a2df203fc07f0a21067e4b58aca833b067c0ce8238910321144404661958e2694330436186c2075205fc0bf07ee0c3a5fac56906ea0fa2595cad306f22caa5f9ce9913f516ee49685ba87ab0d941ea4bf18fe60cda5f7c9d914d70774185836f15f510061fb836d080226f424d4401932e2b3c264895685571004155475d8ede1d72033c06714d51eee2e987ba977f009c0874205840a080c1f44759969a0faa0a3c759028e258a27acad112722ad427a8bbe954707541a289f592362a8a226cacf13ea1132535cacf00de27d453546279aa6092c6b7862692c3249c4b043b3958e0c241d94a6b80de019c22646fb8d8a29aa1bbc1d7109e1c9a166c6770cea096212dc25b0df508b614982ff1a362e3c6aa82cd045a08c206cc4f109de03620c8cad306ee13bc0c844fb945a2862056c0af015a13ea5f6cc7904e91a9635285da97d72b541a885e6855f169434082ae811b02343054b05907e17ba464c243106609fa455c3c1082a12f22cccad9090227b221dc2431191107e5668305047622aa1efcd4b1596358421a8b0484630a4c17f8d1b171e164c21d85991a96107c11883df02a521de2aa88768b47005c00c801b0b452ae62c18ab91e112fa655d8ba297cf137c12c4bbd82fe2f5c5de459d9596062c2ce4be591d203725f1c6630f952eee4608bba97c31b7438b41f58b8607d25efc8e7107e2b9a5eec3b10bcd1dd63ba863297af0fdc5eb4951882619fa22fc95108bd2f6e22b8994856f0fdc1fe82b6880f) (ReplayFast.packedGroup 6 0x131c56746eb907e17ca30fc4fd08da112a07dc0a501f51316262861e870f28b41c343d7945a0f5a281c6bb0bdd137626e8ade895f28ac4e1438d83d2065c1858bc486ab26844cc430d927222f2070c93b072e2e2205dc6df15a601e456380e101762b3a174c4d311d22b2c3b4850305d202bc3a6838d0cee0c2c1a742e9895e247205dc7a515a202f456a839513a6134c05d837900f22b1c36f889b13a623a42bc8a47148a29041f486770e5a1cc40578747168e03964678b3a81c32b540708ad5126e24e41f240e19326259c4af83e4817702f41bc8079158e2b4417186df01d2039407084df05d22b3c49c8937127625540ea81e7156a2b543d289d312d20ec44cc88d101762d1c220870706a90ba64c983c112d62b2c56a8aa8843f0dcc37540bd95a602f403c8ac68337013c10f8218817b2b4405e89d315a902f656985d5017a26ec4bb40bd8baa226444e87a5061a2b2c0cd80bd15a20ba417186df026e26ec3c081df141a12ac44d8ad5148a2b3c423884912ba17ec0b489a1147a23544a18a49069218e451683b914ee068a4bbc0e90dbe25da506c9bb12ef2b544ae86ba913701d45118b0e890f121c565474186ea2c62186cad300f22b1c18688e716091cbe460879908810c3641f8ad483572ad44c9419b83562b2c35888e7141a066c41f8ad483572b4c0d58079158d0bb6186817a83570bb40d58741118a22dc44c889b15a22b544dd89d312ba0ef459889a10e5d1d0656a81ab0e821b7c47f474192ba1b7c4dd86ba83572b440d580ed15a602f452488d50e822b3a0d5ca2d03551d061868a3c834b06140d242ed817a2b4417682e90e820e5c2a585570aaa06aa3a0c56915a5162e185857717a6225a1f7c30b06de0fba253cacf00d2024c03380ca859f0fdc2c540bd8e422b4417186df059e2b542538ac701b6037c06b895d1376266435d84c908e613f423680f300ee075405e817a8e372d6c13444a795aa25743908ad311a21c6c1bc89bb11d20b8c16c86df0f4a129c5688ad50bf61e944dd895d15a61c8436f8899116e28e44ae87210e82268437d80e90db225dc2f74a398e5e2cc456284f109de17bc4cc8a8b12ee1c0436c44a7916228e442388490d76140c3b48ab5158a0e54253830b142e15e41f9472f92ba0d7c2f88ad70e5d17ee51488c5134e29ec2fd4b319482289450f471b95aa2b4c39086df0e362b144988abe8e3724c438d4b298e8226d439947d3932e2ebc4ca464b8ede1f4a0a9c64b086a054a502ca0515a90cfe153833e960b1e64573444d959e0cdc22649cf924e273a037c06f08911bee4ae86fa95fb265c4cc8969156918de198832b0c6d084649c821095bb15541cb8b78955b0de45694445959a1e6422240f5924e03d254ac3790a2526be3d886008b170d941e845158a2a162c4d74a79959a090c3d2863e94e7007c010839706160dbc2b48afa94db27e456948938fd22b223b9c6630ee5115e08f84571125295606d80390cc9294e5668827159a1e642d54a39907e29e2508c96712d20d4427b861a940b274c502448186e2120423a4a0f95a21dbc51689f509ee2f62503ca0715a928365488ad4940f1af4502ca7f08e51d7651d875c93fb2fc422749f989be0de458c49f595a21dbc51681a293d32b1c1828114912f225c0ee4405926210124d6c4b713f91d763ae8ad092fb2b3418287e9068d25ee4fd84211d2d214e20a885292f31ac40b0495781e617aa449c7970e4d22260528a0691032b3420f8b2f128121d656a89d30ac120be19c80570431012602483508f6b0d4456a477d95a60de4359476b8752301a3b4cacb003e005c11d85088e5708ec18288928e470de418f40fb803a005c56c80fb13dd1c3641f888a8de715e42b48a2082ab0d9c1e5414d82aa05345d445b1886a16c456546d98d8a26ec1f046c983ae19bc3be46a5872e2dd234acbfd12ad09ae1358d2501aa089467f8b311a4d178656985e1152914565678ac7098e26b2077cac70d8e03ba1e9c39707a50dde22b837684df09c413741f5824a07d2158c515159908b6158822c8ccb00444fa46478d922b32318c833117518764608c208c23306c56745ed98162b422f2c5ed159917563618be48abf2f2456644b196522b1a24fc5550db111ce56a85f31762179a215ca7315a90fb64b4888082d70eac0b542c391120b0a053c23f014d033e1d680ce87bf259c332435d8126113218fc5df08e50b2656783650902114a157c04502210a0e27e8a7f08da274213cc337161909a64e98bf880530fcc01483e884571a5435241f5871218020f8c12f15a107b618381f483a70d8c56741ab91822b720caca3914f602e20bdc97b159d031e5828ad480eb1b8449c8937018e05ec569807503a6031c56784ab131a24ec56a8195110210aa0bdcacd0f3209a2063cacb131a260c03a8939126e074c1578931124e262425584b1094e127c49d86e115a228b456a89d305922b1c18f874107be03b4075823b06ba2c6c1d8878f143e031c56889d3145a287c49b893907622b2c56383df063e24c449d8c21035615cc2ea874115a229ec53b8a53159e2b4c0048195077218e438640c782f613f453d8a7714a62b3c00487470772031c4fc81f115a60ffc2b489e907e5031e27281ed0ed608e42aa80c712ad05ee563831f0e7a1cec56889d30bd617940bd80eb0e7a))) (q (ReplayFast.packedGroup 6 0x7ec0bb830b01062b64411420385e22b8c08085551401061656688a5093a05cc0de8ad282db15cc4608acd034e0c74565832b083208ec30e8101093a180c2fb817302da0614298853f03f6293410185a11439136e4b58ad509b6090c11d8acb07da1f9226dc0d319fe1ecc3e18ad306f215dc4638c8d0f72349c5c7820705fe082463b87030d8a234c4658ad115a6136c4e9893b143e2cc452287f90ff61cc439b89b3130a19340578ae1042a16745448a77114629d23f2c2411432180455a46f5848e091424e866583aa174c01b866483eb27840fa45a195961bd4237840388060aaa223c4df15a60de460a43a58d8a111a10bc9f915a505ae0ac80d3118233fc0b581a9095a29b20b5c0d319fe230456681a70d9a2b2c0ac84d30d8a1ee46938b8f0f861ecc3e088c7191a081c17f820918ee1c2438180df02d62b541f682170c1a12b4569896b0aee090412a8a190cee26244b142178fca2bb410a8217074a2d9212ac4d304a906a656681a71041056606988c119fe1f0c3d987b902b2034c50589bd0d8a2b5446382d918ee33fc3dc8d27171e0a4c17f8209191a16843e187b3103206a443e870707da21cc2c3487d8d8a282c133887306a1056621582ff040e0a4c6468c7710fa23bc0ac487d959622045238931143521ce0978ad08b432304566833319fe069c5658419047604b42ce8ad285b323045668cff034e19d43e187b3063a1c2438987030de226f450585a112c62b2c20c8819020626f456688eb110a0f744598351159e079c16c45a1959a069c4a08acb06660fb40ae896f0a92277c2d040d381a62b523dec0d315a9168612089e1115114463f4864089b728b44e984fe86ff274c56841a9918206a4215437d93be16821a9c1a705f106a60d48acc837f274c2a441a98c1a2b02069c0d313a62b42069c37f01a610f4306851081a70d4c5e08207191a034c14b8ad281a70dfc5e0829318ee1bc43898207191a08940698989072a06a421540d397820a4c63b870f12d60d4c1038c8d06fe1bc43898225133a24dc533832d1262136c49d80d3118217341be8b8f083e346c2548d13014e015c0df81bb041e07541b983e88e83050c5964521800227845698741137a24c4290896913390d4e5e0829318ee1c3c3848acb07da0d4c12089390d810d4e1128bc1040e32341498c7706fe0d4c43e870f0e122b2c1f687bd10e6346c5c785cc90e7344c439893b118921ce68980d30de21c4c46081a910e60eac1d28aa68f7b2b2c4b3898d12d6218c10684ff07121ef4300496b8f5224e442b487d86fe12b41a98bc1052631dc3848acb07da1c3c3788713040e323411285cd171e346c689887d118a257c12081a8918b24c44fc8ad28353267451089bd0af206a4110487d92ce218c4f08af914d919e633c899c86a72b2c1bf88ef06a61442411cad5132a2acc448463f86e618fa1bfcbc1040e32341bf82250b9a2e3c68d8d1309be2b4c1bc8c14888f265c223867994321ca448e824086ff2f041498c770e2624c41bf4423836a108a31fc3a707d1183e31f8acc8a232f041498c77040e323411288c1159a0344411842b9a2617344bb44058c4e2e4a1aecb130bdd008e0118ad285d31bbc4e680dc81df005c00f8af681cb0cdc1ae81dc817b21f4307405b8e422c4c2154031872e2e2a012c8b7118a2b82011c02307260ba44aa8ace80472b5456882e90046009449d80bd00f22b1c1bc80bb09c21b7c4e987a50bf600c44e987a50dbe016c5658aa88063075401889b3137e03944678a7711fe22dc4828b1d15c1016649d8b0f0a7213fa011c2e900f22b1c56886df004623544e987a500b62b2c554402395a2008c2bc856913a60f5a011c079158e1b7c01185df15962aa2011c3790176138456889d300b200a417480bd06f2144405d84e1006201e4011405b8efa2c9202cc7a5161e1012011c64d004604c4109805900b603ba2c5c02903b90ce632b87d0852f257456c896a82772b2c0c583390476121c4ec82970276162a336c66d0cf22dfc71a45938526164a31fc7a50c7d25e65388b0292ef346c5c7429d853a2b2a4a1c2930d8a31e248ec93911ad245604a82811679182e045860a920f0c841978ade85ef090c41f82f691a3131c1dd489d820a0752401c80110ce200a40cca471262286a3cfc12711de218c4dd89788c47245448386228e1b291c5d046c79ada360a281ca3317c50fae37e873887831b1c4e78baf12c10c5e4938bf8861b1fec50f428b91de0a2a174c0bb137a02f456980790176138456886df06f20ba45698079158e1b7c56a8aa885d32b2c2ef803105d22b54563827885d313c455785d30046096213ccc11118224dc18640e187e20fac2bc80e08437134423f8b0c82932b640a44073882a09e2020c9990b9e264c264893b0616163c1b281dd0436013c020807285c724e45f542dd9a9610d416e42d981ae127418b83630efd067e70a89fb1c3a123c40c40ed959e0cdc3cf8b3e81d724ec49889f881d31a641f640bb95aa02f45698079158e02ec39086df01d603a426f8379123a140c38683c1107e067a075c6df05b20b8c05e8ad300f2227407580ed158e0ba4468470d8dbe1c84588896b15961c34460491d959e2c4c0968b4691a323fc46042e9872a20fc46782e8913b2b1c2ea8849108e1aec55a895f06a1226e4e0846e9133) (q (ReplayFast.packedGroup 6 0xc340bc8ad519fe008c09d82ff01aa002c188817911ea2b52188cd4b086a355c32886691b0635b46b08aab08ba2b3a186cacb155611745674241904e1b74445417982760bfc06a800b19fe01446c682cb05be19446ab8d591a9610ac21a86551ac209040d3823b06120cac1a380d702f2069424e8279159d090656a878f05fe10ac416830d048225a441588550bce274c568430d99fe25ac3e285d10e42186a13cc417043d05e65578ad282b30c4c08d413b95a61e3c1888ad5128605e41498c79040e323467f830902762ccc6c682cb04f209ac4fc8d128277352c327830d0baa19f409f83e5048621245658d6106a22ad44ef843509be1bcc32a86691b0635b46ab826b1a26015c09d818b069e1ff441784fd02b10c3606880511b1a25041658d5f04f2195413588f31576344c18583330aee2bec1ba897c85e33634165827981a20b7c196833a82f333fc3c881b5034e344c135800b02f233fc0da829318f21b0c56a827915a105e66c682cb05be19446ab8d4b086a19546b0829318f2081c646894305e22b541888ad304820a5c38a81790f0d090656a8241061a24dc23584fe86230a4c63c866f127218d2186c24104050bc64168ad480a30e6402882f100a20bfc06a800b073200346c68d8b14aa344c68d8bf71ab2194433486270496352c41386dd1172222a178c2cb05fe0354005800d0ca20b7c6ac8d57086a352c32a842b1ac22954206405187320c341498c79040e323443c8051159a362c68982cb0f4a2af4178430d92860e640068cff044a035418680d500160e64006865105be35646ab84350856352c32a8a5514a63582186c2cb0cd236346c58a5508563564313824b0e2e352a178c26b1a96002c6ab865085bf357c565800b0caa19442db8d4b1aad0b5e55a8a228587177c56942bf917226a2156c09513a10a4613d82bf0c510a2e198832b0c3109fe56784150591096e02280430f91066656386630331085e24786a30d21081615484851111064656981911139080e0eb8763135d08062ba851e83eb10740bd41e3959623bc3bc834283b7152450c893b04a9076636b86ab05bd074e4dd828a8077075401d8aa2835326c41aa409f813e11d20c2c0d504d6089417f8d130dd233fa0b6c023096505ae5638095098e0c1447b415983c6296a09fc84711d22b9a096c60d159104765698aaf10e1040e04a84b481fb2a441c485ee81f318344b640e7959a1e8442385ae81a715e433b895304a9033e36f80230a4902fe3bc8340816b221c1568aca81332e2456840419c5216e433d4033863a034c67f87c10f661f0c46688c1159a0564019842b05fe081c1498c8d18ee1c4c05f80d3006610ac17f829318ee1c4c3848207191a230456686850d8a056467f87c30f7e1ecc3dc87c111de2b541f68099019e06d405a8040819f2b341238015001a0a444be813d0272190412484a913322654394893b100215e456983790c99026656687c30f7e1ecc3dc87c101322994000896b0712218c12089ae8133039c07c80cf15a623bc557809911de00041d380fd0cee2f9a07ec8070ef2218a04cc1d50fd2079c0d8818d100e19bc394809881f302d402040e7959a0c74148836b06ae091409e813f0082174c3dd8bf515a502fe565841f128222044b58ad50366076c0d78acb065a08ec3628ad3052e02fc0f28a6506ea039c49d892703a60f3c18783f70a11039e26f83a5133a26ec12d40bf95962b4c14b823b03b22d8c0ed832d0d8a090433c88df1276249c05f80e70112029c26684a916d613e2073ca6503a60f3c28440b592d6090445184fe81330d44459404192d61f92019cad50132034c4608acd19fe069c18e80e701f202644ae89bb01a623045668cff034e1b14199804101a62304566809919fe00cc199895d1376069c362831d152202d437d899d095a129448b88a30fd214842f7404195961064366823b023a04b419f8acf00822b4c154831081f306a43ea86fb047602d456540e78132034c4608acd19fe069c3dc8d27171e231c646820705fe08240738c770d621c4c56586cd0df502d604c86b1016a26ec36280d319fe1f0c3d987c10e021c1c1f6896b11de0904186873881cf323436c82090e0631da05ac09902d61bec0698cff11821b1404c89bb12ba02d417f81590f72349c5c788c70e2631dc1cb8209042e323205acacd05261ba463b8713116502660ac80d319fe1ee46938b8f11822b343e187bf0f661f044638447191a081c17f820918ee1c2426d8ad5118e0c740698cff119a23040ac816b088e32343dc8d27171e081c17f820918ee1c0c3898709159a05b40ac88c7063a034c67f87c10f661efc46688c1088e32343dc8d27171e081c17f820918ee1c0c38486c50132138405a800107da258c33781f503ad02d60c88aca81330e9c1b985730d8a2b3431f8205013200a433b82150426061430185f7016a08ec56583ed00022b440978862816b229407c80fd020616844778737015e02d41f6800103ea0dda05ac77f056e0fec05a834d04fe039c23c4185842a000456681a705de22141bf8243159618041f6886282db05b41f686f5159a069c0c2820104061b1416b82c302e606f456942c38cca2b4409782d7040208544778573034e022417884fd04fe2b3c31980af0e6e19bc335838103ae0b0c22a8adc85e30e5c50e85550086) (ReplayFast.packedGroup 6 0x10d419f4373991a231c2ca436b89a6006c1b68072809713bc1ba804a86a70de426f835285570aac204846e85570aac2034355857e092a1a9c5d309da07521a6c8cd0ee50d0e2c98b56867f357c5ab4207840e2e3c2938b0b17290cee120842a866733fc2e686a68407193c101421d853a0afc328824b04390ba636882e88413090410443139c9a1692188ce4d16a90c36726851c85ff392c5aa42f1953219b216fca991c6d0b664a3866c852b360414a42d19b022c0a135c26b1aad0b161358d58801709ac00540d581aa355a15fc0d51ab10a7606a800a85270a4c2cb427185260bfa103c2070b2d076e31d81da845b188c0eb40e581ca2b3a0a9c22d02a504fe3c9813e81fb03f456a42638daa1b2212dc78b11b622d445840bf8f1202fa07cc3a901f104b60968acc81df00740774257867e2b2a07dc95d01f509464e983d684431d74568421f87322952107c12508ad02a620d80a883f30afc5664117822e2b1a0f8cb4315a9064633b8331027a1cc209cc331015e04e439b40b99462269c05c4185933e0e820adc927134a0d4425e40f7872a095205dc0bb159a1e2c2f240bb81762b2c0198e150f1a03dc568882d14fe04bc1a885e681ef274c56840bb959e056c0198e1501ee02ec646820703e223d44128397032215e456980db01ae2abc4aa877d0939056e0198e1501ee083c0198e1503f208840f3812501762b3c0fc808112d2259c56c85410a8e323410382ff01aa087c24e88f5030a00ec6c68d131a362fdc186824d1726056c54f8ad084430d443c6420f862e2b420fcc0331c2a183449380f7097a252c4b5820f00663854493860d097a25142a0853b00020f7c1bd81f90d6612720fcc0bb165e03dc646820711ea36340c2830903f218f42f3420f963618f42f342038ca2083a0fcc2ff01aa20b412b83131a26093468d8b9317ee056a0c8c1850612108a0c2cd8d05fe035467f8bc1061a09345c9819116fa0cac0e0833a81ef274c56840bb8176274c56840bb81a200cc70a8ad103e203dc47a8185017603440e0833310f60d5c67f831d17821dcc0fc40bb885608941018ad1025e00cc70a8a3b14fe1dbc17f80bb0f1a2142101ccff15960cb440f4185830a36341868d59049a2e4c20f805081ef00cc70a81f115a228ec53f876f01a22cbc07b8ad912ce25a456787b1098e08842f98b13040622e416882e5012a096c08d811102860514555829d167d080e0198e1515a207c45978a7f01ee259c4b48221040600cc70a81f1165e2502101cacb0f1a080a110c0d1048620b44198acb065a0c141a340f7965e224407b8941159508765c9824c841f101412641f18f1e28cc4938a18834b291c285415b9ab2092a04cc7a50e1900ce04c80d505fe0a4c63c81f1013200cc0ad81a483e32b34460878b11d21b0c2de41a581aa0bfc1498c79034a05e456a41a581aa0bfc10389bd04d60a4c63c8a0b0d8a3234689822519fe069c4a08ad51596057438583ed03e2161a0bcc5d50f1626f409f88490b75056e04c803304d6035417f829318f2344c1128207191a33fc56a82d906660344184815b04d6344c06a82ff040e32341128cff15aa0ccc1498c79048617544b7878f15a230242d3415b95e20d4c3c586c3027e17540bc88bd10920df205dc29301d231e204cc033001602ec019815b1a960264165820f1b19056e18982cb1b1a088456a40bb9aae194416586691b1a362c31380bb014e2b5433e815a82f324d40d2415b98f20a4c17f8bc117ee10ac67f80df097e010c18484b1034e31e414982ff014e056c3a58ad502762b420adcd5f1ada360c6ba881b058a2aec1388263174608246468ba70b8e17e4302815b043a15640fd40bb9b1636340538ad501762b5464680d104a231e41498bc102f22b3a05dc207178233fc55589bd017611745674251937a1b745ef87930f2e161c1a883ed0e160ef2120c20705fd088652389310dde2b42107c8b9048106ee56784c706ca19120c8cd591aaa16ca09dc9d30d95026609d8d4b00660c3416f8be103221e3c4988a470131069633888d6832308ec1828881191a081c17f8bc1085633fc41e80db01ae064209dcd8b05960c4c2068d4a806700cc6c582cb0276002c18986511aae352c529413b959a035417f82930f1631e447486c3118216f2053cacb1ac210d43634033806604ec11280d5014e00cc09d822501aa002c0d2803317c106966a58d570ca219a43138bc10526250c63c87bd15aa20fc47f40a79596358418984350cd2360c6b68d571ab2352c5e0829318f22b5441988ba80a32b2c6af85b70d8d00ce09d822501aa002c0288d8d05960c3416f86511782355c1038d4b191a0c1411d80d105e200cc1a98d131a362e3c2e6403384a20a4c63c80330856083c0dd8207191a107c0d284a90442029c1b981d4834b250c1038c8d00ae06ec3c8829318f223140d281d50622265c388894d15a10c461b9864c84a3081c64683930856246c0d2c581159d04ee0288cff061204ec49d8397072606941888ad4834b36341658343061a0b7c12881a51b1a0b2c16f8cff05e229940408ace834b323410382ff0f1e10ac0d3832b068e12740d2872109f62b421a1c0d504d60bfc6898207088e3232189cd611596002c21a865486230e5c49d8c1115a10c360058d590ca105e622e8cfe827705e40118cff15aa))))) (q (q (q (ReplayFast.packedGroup 6 0x14c4566802f034e0464569818b065615dc0cd8ad10bbe0de4289871d15aa274c51685ec830b3c2c7748ef902cd0466569857715aa2b2c4168531159a00bc1848acf06f206140f48091090a2b4453f89d3140a108c59d85750bea185404f886510b2010c10f84c70232300407f83b303aa0d9c0f381870bfa2fac28984cb0cce307a0d0cef903e63c34300418595a60de45678ad5159620b456889d310ea06145688ad513a62b2c416842312ce25a454f878c830b061449d839702dd0616263802f00862b545698577030a0c2c1e8863e830b2b5456889d315a600640c082bb145a17b20b3c5c9086105065f98ee91df23c3421281f307c6160c78385e502822e42075ce7908421872045cacf01221214228402f95aa2b4453f876f17a20d9c0458721145a17fc5698577159e03ac0c5802f098e059c49d88ed030a2b540b38839106e2ad20c2c473084617cc4ba8ad90b2e0de415d41678a622b3410f8ad301d62b3c045872115a228b40408aaf09fd00be4938ad515a229fc3b78bd112122b4c075818b0a622b341958acf01161c8451685ff0aee21bc0b38473084617cc4ba8ad906f2165c15d804f0432082c201802f0a860f1a0b3c721048620e417785410cb903ae5678ad515a229fc3b78bd106ce022c3908a2d0bfe2b4c2bb8acb105a22442b08b1306f2061426381a1127623b417180eb130a1e541a0818d10d2219c0b3851283432b545688a7f0ede2f440458721159622440d08a2d030a2b3c263836712d2070c27b85330d4a288c3f387cc830b249c5698ad515a229fc0458721159620b41bc8561151e2a24589876f17a222440d08acf06ce28b42ff85770a622b34437818515a2022c3908531159a2b5453f876f17a222440d080f9038506164b481c309ee150427884ef095e0c142be849d038a0d5c17a83010662061456785230a52130c0f841858a26063419e828f109e283c0c2832883872b54320816f89f61e7456a8a7f09f61e545f5408b81161744565408b8a622b34568876f15aa29fc51689d30bfe068c5e881c3034225a427b882d060a2b4c59d816f12ba2b3c56c836706f215dc1148b170c0e01fc0c38beb142214ac0f08659093a075404584c70ffd07c6567809504da19120e1cad315aa2b4453f876f17a20d9c4e98a2d0bfe070c2988acd03e2108c4488b13048620e441b8acb0656062c177829f156a15ec28c871d0f1e13fc1c1835b0a8e14dc3f3830f0f9a196c4284641907219722dfc17502b516764e984fa8793090c416859c80b301641e44009951a0022180cacd060216fa0e1c531159a070c0e08ad515a21dbc53f89d3145a13ec30d8937163617445f58b17159518fe1b38ad10ede29fc5e7463d93a6281455b84fa8c3b19fc30e463587c607ca319c8e10c4915f62be8335170d0be606882f88447088c14945919e2616420cecab509ee0672287c6c512c106764278bc682df23340ce816f0a1d125655a865c8923124424a8ade8c3b163430e46298072046a30cc4210d021c7c15a86188447088c4bb46239d0216e452c4209840e088c104461d8fae18622e3cee90b8d18663458aa50ace2ddc0f98f0b0c0316441f142d59d2e0b522f2c6af1e11102e2058efc8b9327dc34645c793ee3bf22dece850d0516d67428e9c853b0a74328400b801619422b3cf3d0b69109679e842487c73cf41f141ad932606b44ca452793fa2b3a15dcb130575129e02e8065094d13562b384d488eb26f4293428f851e2b2a201c78f115d0aae20182aa86d700841b5437f86fe2b321ebc11f024a1e7a1c9c475159908fe1d683d68097012c569408d847e023213cc39304f1087e006821e841f1b94107408381060752104c209171d16ee209868087ab0fdc1ea45b7898e2cfa298c8f515a913562ec85c8849f135420c824f0a61169e7818f050fee14b45d144758f4a11d217fce7905fd116e4ea845a880b134c1ca8ae885ff1ae417f8e84862339e4341867f1d0a108473182de85ff0bfc20283108b4b135420c8ae08b431e945238b888b2f029424289ee8b0324ec50e457595b2179a0c2c9b3030902d66bb80b51ae914fe56a8833140914d65678e6508422da2298cf031e0a135445689ff0e890a3e43f828e8a4f13843ac864c8a431fb43fd8a1e8a3f2ee424f451d90662b52254cd6109522b2a287c50f0a6a077a285c691062113e642084ac85bf387416f44ed845a077a254cb6f09510c4e5b78bb882a717340a942df85be0c4a26bc60d02d90e7e1cf84b709ad136e2dc8b82899b0de426f8c14896b36340118d8a8967132425d899a89132c4c244850688d715e42b4846a877b344c19d8595077912c65658d61086a2e72256c5b916b112a66b4849f886a2d4223ccd4b06ed11d656686dd13c50d4e2b4835288d71e9450b405180a2352c31344578d8a28d222ac27f03b9111e20d8b4a8147028c5e544238dfe2b5220fcacd068e2cbc2f140a19596028415044199e0627fc782440d86f2177c26f8b52881317345ca8b56880f0aa4601431396b20c4c202cb7f1c610f9636e8abe87bf087c0ea42fb836a0c0c17d408d8156106c04643d7839200d21e7c6c5134a265a1decb6f0b990e962a08ae287330fe426883f287032f5c0ee437f825204ac424864686fb127c1e6429385262e3c2938b0b0b250dee0f0835086ef2ee45a882d106eb) (q (ReplayFast.packedGroup 6 0x292c0d6877b09c22b845a382cd015e2b6a0adcad3158e2b341ca815b159e12dc13f84d3072a10541bc8ad513a62b1c2b4839d0c1a0b342b681e709e2071c122817d123a0a3c1a88029061222420adc8ef15aa274c3c7812f04da13ec5988a4501a6056a0d0ce791cca39b47408acf08421a7c16a81a0830f2b1c0f640eb89f207fc16f403b95a200ec56388c718ee32341048d8d04e203ac01d818681d72b2c1aa821d17262b4c2ef8ad513a6399477a8ac704da1e3c2bc8a470ff61fe43f384fb008224ec2dc837908262e2c772893b1c523c4c7328acf15aa196c3628e1516ba2d6407589890e9a220a075cea301d6293c39e865f0c2621341ff8bfa830f23bc56a89d3158e09b43c7812f0ff6290452284fb02b728b456a89d314222ad4448874710d500ee5688ac70d8a2b4c2b58acd15aa0a3c1bc839707322e2c14c8ad5158e06c44e9812f007623bc56a812f145a274c3c786c5174a211445185f105ae257c3fd87e7148215941a8874714ee29ec0d6873715c2216c46586328077080453d8a7709fa399414785b91c5231dc13888c7191a082415f8d8d03da352c101867b0826189c5c98ad30ad60e5c5c586c51d462b3415885410426150429b86030bee04bc147839715a60de44e98acf073a15ac0c3815b12722ad41a881e50ef600ec0ea807f05c2015460283c682b704bc1478b8b15a60de44e98ac70d8a2b3c4af82fd06a2056c01d877b0802106c03f80e4842714a41098ee50389084e51689d3158e0e0c4af83510ef6292c501821310510ac656681c115a606c456a828f1dca39942dc8e2918ee09c456388c7191a082415f8d8d03da352c101867b0826189c5c98d53025e15ac1cb8b8b13a61e3c3628ea3159e080453b8a7b05e62b4c77288ef0ad60e5c5c58e29158e1b147518acf073a36347328ef50bae22146af8d69056620a402a821505610ace287884d1c2a293c3e38b5d16a20aca179c529038a257c17e835105e6292c10a882885332b2c2ef818b06561744289854117aa2b2c0c585df159a111444284030af60c1c14c4301901e197c32541c59c5221044778ad513a639945678ef5124e24e449b8ab51c2a297c2c286ab1cda2a3c0e28a4f049e2eca17ec8ef025e0de451689d30d8a0e0c4af87fb148229145758351106a13843bd87db0e6d0ace52f84c284030b8c4af8bea83db2b5409789d314fe20b432282e312bd06c65698acd0c1a2b3c0f68ad1145a2b544e98ac7025e06c44778675137a2b94251838e83db2b2c326840483632b343068acf073a0eac3f481ec830f13c40c382450361067e0cf865083ff0c0471441ed959e12dc13f8405159a134c10083950aee0de40e0839d03da2b1441882fd11aa15340be847b03fe18b41fa85cb1201085e563848f042e0f741594663959e10542264201866a176410043298a6a0ca20b7c423131a05ba1c2cac7119a198c4d28384808f011c5a346679cf210843eb4665909a22b232dc9d3062d14d673c85348cab1de421745e995aa17a42f742e788420b9a30ecad513a617ba2e2cb910b7223cc34d407397fa01ca134cacb06d614220f7ca7713a61e942e28a45148228ac30e8269124a0ec436188e911fe1d1c09b80250f0a26d40f787f10f021ab43b881df0ec21c6a328caa505d6068677281a08817177c2b4837900522d22099c9e702660c420d0cee90816092c2b38ef50341061677a81848c9f2a4407e83890bd32ed42f4464d95a62b142e84647935606520c2cb9f1dca06121d6c379005108be566860d045d0ca67758b9f065106262ef83ad0ba6062408e464595aa20b453f86b717d519065688a7f145605d43b6875e8c5f2b4c1bc85770a2508d673c8421046906660cc81de870b2b1c34c83848c3b1ebc4958a188c031a844bd45fd88421c7a2fac4210d0117964dd87808b63005c565801f0e322c8c4a442fd85fa2b322d5cacb065608ec0bf459b909225942f743779a9631dc67f82931aa60ddc2e64583908e1eb430b405b8a2e016c289457b95960cac28443ef87de07721d5c57700aa0eac12a456183c62b2a295c8a3153914a66a58cff0526354c11b8d4b06ee1732291c83f0b551116121823b0889147e5658d61086a0d0c3cd4519959a2734307445991821b4422c8ab48a07035414e44cb80ca0772261ce6d038912be5558d6087c31aa41f042b39c2a0aca0f1c84303c511463c788cb101a140a1a1cd1306850dd663b8375158d10c616e869681432b2c196823b003a007c2438b2701411096258869686e731dc1b98ac686eb323446380bc852b2cd41ba8294868733fc2e6834288072b2c11d859a879328b457243b393a609b21cfc89115950d6e775832882cf3c2c0b3434187da1aac37b8738867b1054306839e86533bd43478ef91e1a10940f98ab907c50c466a585cd115a2d5c2d88b6c861313f4072430187ba385214fcacd060608ec19681051516107a046c1c712262354046428f948e274c4988277945a0e0a105c20b0a3e1732136ca2d0f1e287a125cef50d1d08be566830304ed08a64ae89b6838b387473c831105fe1084740858d154a0712105cd5f1ad22b2c5a8822f06ed07a6138842a82332b544b3862e805f2b5456889d30a622b3408c832b005e07a456941f180862a0a0f4c0a515aa177c1e480fb084507165bb8a7d0309070e162824a805f) (ReplayFast.packedGroup 6 0x2b3477a8ad313a6002458a8937145a1e3c0958119164235841aa8d4b172610d46a98b5d1ad212b45a88a5f1cda05545fe81531e2618642d288e3071a19920aacef518ee323456388c7013238a470a827106aa2e4c5ae84ad0bfa2a945bb85b9057e0a74165867b082617d42c6878f145a00ec4dd8ad5001217343628cff16c212c434b86011dd23be40b38419049e0ee4356891f0471054e11d855515ba2ff41818b8516ce2bdc1a481eb09fa05545e8413d80762b540398229158d04c605083ee8257193c56a411995aa2c6c1df8a0681bb01cc5688ac715aa00ec5658a9112ba17a442188450d8a2ad455f407395a22b340398ad315aa03744e98119047628b43c783950a9218ec2d1812b00762b5406e89d3145a257427f8a91114617a2095c0a10bbe2fba08ccad501ba274c01d8acb152228b427f895d114617a2074cad5152220b42f440dd80e62b3c19e8acc80e703745638ad515a2274c5678acd00762b4c4dd86c500e608ec07481190f1e28b41368b21072a177c07580d30535046656a89bb00121b144ae89d311de1ac41eb889101fa1ccc5948a77025624dc39f8905150903ae1ca837909a611f4014889681d32b440398acd030e2b3a039c03b15aa26ec0048ac70d8a25744e98acd15a62b2c0f18a9111de1ac41eb88910bd21ccc5948a7704862114451873f045a267448284e5073613fc447860d00e62b1411740dd95aa0a3c5684099841207a2039c39710ed016e33a807280772b4c567803b081a2b2c56a8ac7155636345698acf007610346af83790b7210847328e7915aa31dc138805b1e2602646a58ad101aa140c4e980dd15aa016c56889d315a62b3c01d840d15960de43c78a2d09f604bc0ed8a11114604d41ae888281bb3a8c5a783171c52133470a81e9059601446a9867b172635a42098b5d0cfe2d643338651168a297c5a888f315761e3c51684fb06162c8449d8afa8133016c5698acf00762b445638ad5081a2b2c07486c5105a23bc26f837914fe04644e988750d6e2eac431820d153e2cec50b84ff151e2a240af8b31168e15e45148835015e04d423a873880b72b4c567803b15aa2b4402d828e80e726f436288ef025e282c1a885870682099a02dc3970ad20e7456684df06f213cc57d8be707321fa41fd813d026204d426a841f168e172c550403b958e10f4039803b15aa2b3c02d803b158e2b543618aa880b72b1c3188acb04762b4c2ef8ad113a61e941bc88e90d8604fc0bc8a2d01ba0ba459088491482291455a826512be0e5c1a886bb09c22f5c1668b47005202bc052850908de1cdc0ee82c7051a2b0c3a3809700b501ce563843d15aa2b4c567803b00e6134c1ca8415096e2b441bc816d01320b9416d80eb00762b5456386c3155103ae13480290af20942039c395082a12dc56384d7087900ee5688c7704e200ec0f482bf191a2b1c46383bd0b660a746c68b9305a6344c1b98acf0842399473c8ad502b6068417884130cfe054c78980731d4603ac32d8b4f033d054e0398ea315a6056c56585df1ac231dc138803b03d20afc6468ac7118e0ef42d9829d1b1a2e4c1698d1306e62b3c2108e651cf23bd456a8569072e3b940d6815b15963b940398ea3191a2b1c4638c7700760ef46b0827103d20afc2d9829d1b1a2e4c1698d13159e10847328e791dea05bc7148041082619fc2c6815300e63a8c0ad8ee5159e108473c8e6518ee09c401d81e9057e323456388c7077a16cc14e8d8d17260b4c0b78041082619fc2c68d611ad225e40758667154a2b5453f89d3159e39e4563878f145a23344fa81b1158e23343628661070a269432081988363297c56e8b45030a0c04527415399fe0d342e681531c2a297c13a88411c3a0bfc5a28697154a0ca20d6cd4b03b210d41ba82f101d62db420986671c3e085c33f8aa5056a2d145bb835b030a14d47818f05111a0a3c34b8927134a0edc4558500834312a42e6416f95aa0a3a039c1ad1e26056c6b08acb15aa274c63b8271007607a415f8c8d158e231c1de85b3053a36345c982d31a260dcc5668acf0842399473c8ad306f20e5426985cd0cb62d3c2548e1514be38a402088411c3a0bfc7368413046a19fc17581a10d2e09d467f878f145a13ec30d8b21126e00a40398b1b02dd06b65678acd02b62b2c0c3c60d15a60e741bc85690d7e15b20adcacf084239e47328d8d18ee09c401d81e9057e323456388c7077a16cc5c9829d05a6344c1b9818703b20bc4209867f15aa056c0e3803b159e2b540c3839702b63a8c569837918ee09c40f482bf191a2b1c46383bd0b660a746c68b9305a6344c1b984211cca39e477a85cd051e11e402080eb0826199c33f8aa505d606b44938a5f168a2e7c1ad8535038a2b540ad8ac715a600ec0c38379072e06b44518e6518ee09c40f482bf191a231c1de85b3053a36345c982d3051e01042098d1306e6173423c8ee5036107160e28696838f3a8c0e380eb1e26196c0cfc667033d07666a5820b06ed071e36288ef148e26f44eb81d9016605742c386fd12d5071667f8410835b2b540978a2d0f1e1b1447789d312be0e0c1a88a41148a224452581ad0e8e29dc53d84e115c20ee416688cb15b6098442f863283632b54147812f145a1b147518ad306f2274c567820114ee29ec0d8892715ba07120d8c6c512be0e0c1a88a41148a))) (q (ReplayFast.packedGroup 6 0x3a40178047159d00be0178ad515a20a3c1cb85b9017638a433d89d3145a17b453f8a6106ce3b940748e791b1a3a8c5678e65098e10844a8858d01320714054812f159502661478a2d0f1e2b4c53f89d311da02644168645017e0b8c59d86db029609dc44a85330786146a04cc5cd1a2633fc1128977058a32345ca8137172638a470a8b5d16b2199c5528ef516ee092c5698e79159635840f6880914b23a040f78141030a1a7c2d38a4f0d2e02645f6405389f6196c136861b009b24dc5228645163624342f9890f039a16242f0404795aa0a3c02984df15a60de43c78a7f13a61034565882d017e0b8c59d8575008e013413b414b92d61e3435240e9959e2b545688a0513a620dc41c8ab501d2052c56a8ad113a625741cb84bd03c6272c31f414b89fe28b2074cd8d15aa257456880e9005e344c67f82250b9a25dc0e18b930b7202ec1478e290cf61e3c31e839713a628b42f68a7f13ea1dbc31f8a05106e20e455a8d6115963b942638ef51d462c544dd81e903422bac70a88ed1cca31e45ae82210b262d64254880914b204ec2fe858d154a2ddc0b387eb0c021a5c0a6814b03d5053663c8cff191a053413a416d96b205b2110cb91149e024440787cd060a04aa0a6c14d1096201210ec6ed06d1086e5698569073a02043be81d4842f04e45a341eb99fe363468981ea80a7014c1d1421399fe1022091c677024604e4481415d8d8a02cc382815c83db358456581ed093d082e0a2803f07fa24a20f5c1eb04e9082673182df1012398c31185b484072e540d6416d827629642fe816c8403173c609849b019303242c540a995a62b545688a7f13a628ac2b483790bbe02043c7878d0bda29841b38909163615d42cb865917d617cc0f3842f093a07540c6823f0575011e3908aaf1676011c05440cb8122124c06541ff86f2086a0e9cacb03a61584427415195a615a42d440cb82a2032a0f7ce79084214120f6c33b1a2633fc2e68b95129d07ae4408c8c83d32b5453f8a350db61b5c503883710a107961cc83d283c7251411041c595aa29fc3b7878d14760d440e2885083b305cc56141c7814a1c8a0e2c839084506fe77287ea837315e450e41b189c21f6a005c26b001506b6189849f067e0b420d3c6a10bfa0b9a0d2c7d702d906864dd8a4b12be256a0b6c58d154a05b20cfc73b07c105b65bb85c902d205b431a419b8e7a2eca0ccc56307f60fca09dc421027506261b384f4830f207439a81de807720ec01d41798a462b320bac271044607a20b7cf0d0b2105b6785859082d33c4c2b3415f861a16f20aac4130b79054e5cd867e827b2e6c340413b861a1a0209bcb6f0b6504c618e83050c2d04ae1578ac681d7062456940e78b062b3206ec18b0aee066a03fc9bb11de1b1435887d30da619bc1f586c080c71b3c504404d95a60de426f85790a36015c03f8b4d00c60134070405795a601fc280403b8caa075a004cac700ae175401d8ac700ae00243688ad51376257435d40a195aa29dc54385ea80132b3c568805715aa2b1c09887a51822039c5688ad500ae04c409d803b13a60e5400480dd15962b4c2d182510af23044050823b12ba2fbc589859b0bd2211c55a40e786fe116206ecad512ba2372004cad515a2274c02b803b158e1b0c4748137027a2b1c01d805715a204c436188e90f4a2b54004803b00ae03745688ab115962b4c5fe812b15a62b1c01d805701ba2b44098815f02d21e9456a89d3072a2ac45658bfd16f21a4c075400981ce16bc3158849116e055436187a515aa274c59889bb0012054a09ec8c10baa04fc4478849027905a63d28ad513a6116c0f78175076211ca0afc8e90d861e9456a89d30b42094c0df8675138a24bc49a8a250e620ec43a3847282b71244224415395aa17ec0a9816882ab257456a415393422b841af81b8826304c45658ac7030e10f209ecab50bca257c276413195a2015c01d8ad512ba2372095c4b708fa115206ec03b00ae14fc5684099919a0c02039c4f905be38a40d28e1480af2b5456889d318ee09c40aa8d4b01aa037421a8acd01320cb409e85b91c523b940398ea31cca2b3c6c6803b1dea2b4c5638a2d0f1e2c8402b83330c4e080c6a98b930cf6104c0958d611ad22d4427c813114be39b40a98073027a015c06e8ac700762b440958ad3159a08ec04c832d072e29cc284804d17cd054e78984ff1276056a098c78f15aa274c4ae8647124e11445138a4b13620c641af8a770bd504ae3c78a2d15aa274c4ae8a91112204bc2f48a7714f62114430885d11460b5c5258a41063203c446586250672223c2ae875509d9015e3c7813d15aa2b444e98ad3145a2c8463b827102aa352c28180d501ba10d45668099065a16e47148ee5007601cc4ae8ea31cca2b3c6c68ef517fa015c566830304760cb4563839714e6155414f841f12220f040a984370d29015e78984ff0cb6186c49d89371c2a04ac1658d61014e19ec5c9841316ba2d640ad8e6d14be2d446b48d5303d2062c0d38057033604c20adc6191e063c141bc84df0ed200a438e415580762b54039895d15a229fc5638a05114e20e441b8ab512e2292a08cc48717dd0266732813d1c5216e46c68ac700762b5403984571c2a31dc1388c8d118e026415f829d059619ec209895d13761b144cc89a713422afc49d8acf135a3b9456880dd1d46) (q (ReplayFast.packedGroup 6 0x1e02e80e300222394003896712d21d5c5d2825f00122b6404a8ad3152201e4182822906f22c4c26384c105922b4430a81dd0152004436e896712d21d5c56c88e500ae2b4c004807904522c4c01d812f02c612543ad8b2b155e13bc28840a9898e1b743ab8095132e1c4c09580e880bb004436e896712d21d5c56c88e5001202545698a9100f20c14099822903c60de458984e1130a240c23583e90cee04d4054805d098e04ac56880e990ae00ea071c009002223944b389690eae2e9412f8ad300f200fc231405d8dba00245d286f90e060fb4485405795a600240088079159e05ac5554011959e015c071800900ba036c0b58305098e025401c811b15a21d0c0f1821f11de004402b813304522b4c1bc8a2d0f1e058409784ff031e0fa455a84f30cee21aa071c65b15a102a64b181b10e6d017602b8009026608a45698379174a2b44567805d15b229444b3896901520c5c0f98a2d09ee125427a818f13ba1d941b3818d0bfe022c47682ba8153131c004405d801200bc0038ad1159e025402b8305026608a45698a9103c60de45d28b130bce13a411088d1098e0d8c3f4827d12b202a402e8009093a01c403b8a0304d901760f680e90d8a2b3c0178305090a129c02e844701c6079c4cc8ab50e161aac2ed40e9826608a456981e306f200240ee830b007e046c0138b0f07e22874270818f0f4206aa054c009005e0254182895904fa0a044688363098e2b4c1bc80a9001212740388077140609da054c1ed1496138403081dd061600fc074834e813f38542dc80330cf5015e0038057124e2b4456781c5001200bc1148ad315220de45d28b13073a027c2638095060a036c0e480390746044408d83570cee0edc3628743042d027e3f4809f10e2084c097878d17d5027e0048ad309e215145714057959e027c568812f0f1e00242638a9115a60e7404a81e30ad20c14099822906f22e9458988ef02c209641f98b47059a02bc09a8057098e1b8436d86c502222fac1da88d080af1cb439b89b300ae1e3c00484c7012a2a3c5448a7b11a20ee41da880314821d1c054838a80af22442ba82e317d60dec02b885712be2abc06b812a82c32b44097800709c2092c568812f09c206ac5d28009045200bc11084c7012a0c140b086e1130205ac274820882c32b4409784e10356137c4778229174a0584171897f156a29ec35585db0e66109c34e81b70a29058626f84e111de2b44516812f0f1e001c1148921132629444b3835110c6067433781610eee065c43481df100e1edc0d1424b95fa1b6c36b8351156a12f20d5c00700121b1457e87110e1625ac1f68351035507165688009000e2b3c04a81e3162615044388b2b0a6e2b4c2b48305026608a41bc8ba5098e08840e28017005200fc1fe848d09c20f1c2878bbe838b00240178095060a08a45488ba5162607740e2824500e22ce41428575163d07160ee8009098e2a44569839d012a0c141bc8b13093a071456c86150c52020a0e2cad3073a002424e81dd066e131c0178095060a08a40f18379174a2c4c2f384e90e9e07b420d844706a600e41d1811b0cee23bc362874300be038c398409f95a6078c2b48009026608a45488379174a2c4c0e2824b0a822cac5678b8b0442027c0ee424b959e2c4c5698379038a00240e0839d043e0f9a085c57d021615c2116c379191a137c5f38135168d080e1038d130b9a080a099cad1072e04ca109c7e9060a2b3c04a84fd14a203cc4ac84bd10da01c44d28447093a149a069cee501a50666017860e826708a449d84ff145903a6013811a81a739e40aa8667056a10840748aa50266026405d81ee800f001c5d2860e800f2b44004824f07662b441148ba515a6002454881e30496037c4778395049e2c4c1bc84d3042611c40578acf045a179c53d84bb0776214c2fc8783090611fc302819915be001c04a83050af2290406983f307160ed44d9838f022108b61ca8a51131e261c4c6822d0e5a034c5c4424f81f22b3a125cad303c62a441ca8b1306f2134c1258471026a09542bc876b15a20eca125c415159d08fe5528e8105d629f404c4235863a0d62117c893159908b63d487a117d508a64e98ad080c301845d6409f843e0cdc13c8447013e0f7a111c0d10e8107ce4b48a5d12ce1974568416985d602665cf868f02d202640f94221959e131c1b282c9077615d2109c415159d075e0eb884f13d508260f687e912b107b60b587f30fd22a040ee41eb949612cc08841e9805e091415640838fd2020a0f1cad1051d03165698371018a181a0e2cad30ad613c44f240b5991a352c0d68b510b2a02d45f441c39a96173414a41bf875e1b9a0d3c2930f4e352c0a941a5811e050c08a41a18b26157c63c416f812a0c6c2e1828082a700bc2988acc829b13e45bf8b58829716e40a941419a26084a09bc02f072502fe33380be81d325440d240bf9cf2082205dcb09008f16e452c402f805e02ec56a878f0c1a2b4431e804681772b3c01780df080902a63a8811681330f8c0df816e80a71fa40be404d959e399452c81a6805f2b5447a80e915aa00bc023cad10cb629fc4e9878f14c228b44fa84fb04da17b430d804c805f2b3c0178ad515a2274c074804701520e5c56a89cb0c7d011e56586450f1a0e5c4e5863e805f2b545688a7f13a603a43c78a61145a27d42f6805315a2) (ReplayFast.packedGroup 6 0x440b041598086056205ac175016906de00881b715a9075e49681d685f3004424442f7802216120dac725158d051e0da814684470c1411142f387ce2b32089c113158d030e23680c280932b340248ad48587004416142e987662b520d2c1a5158d0b9e11d8a7885cb2bfc56a42e3860a2a5a170c0110ac90b1e56c82c682f305e456642db898e002202bc00900ae2b520dfc429037d0b5e0178a9285ab00bc517419983320022168c5a7001107e601781f915a90b36017872a859700bc5fe4137826e002211ac23507a10b1e1b384528263352c09841d986060762101ccff040500be0178008858b04dc004420d841a2b52118c23115a905060a08ad480c7018c56a4007800e2b5201dc03b15a9086610c8ad4858714ac56a42bf98462b52008c01115a90aee2df8ad48573167456a405b80b62b52159c65b15a9039e0738ad48563146456a428f851e2b52157cc1115a90aae1be8ad485430f9456a429f95562b5209fc13f15a90a5e14b8ad481eb03d456a40fb81f62b5214dc5fb15a90a665088ad4832b065456a428385062b5214ac8c915a90a465e88ad481e703cc56a428d960e2b5213fc9dd15a904be0978ad484f72afc56a427595d62b52138c8a315a909b635d8ad484d328d456a426787122b52132c96715a9098e4ed8ad484c325a456a425f94ae2b5212cc84315a909565318ad484a7211456a425190922b52127c9d315a9092e53d8ad48223211c56a4089860a022406b8110846b0d9c534420d812a00ec1068aca846328b44e9859d031e16020acc34514ca2852066c0cd02b1081e26489a50a4d01a64ac8068835b268401241a189b2344c6c58acd035a23a40d0414199fe081c6a58d13172a0c4c3cd8231028212bc63c42298616287210ccacd107e23942924217826e00220adc9bb07c1054e56781ed02a60d942a6815a842b1544262421387622b520a2c6e10dba1b140b58acc82270514089420f95362b52106c31502ee30642748b00841315a41d641f381f22b3a07fc11b0e860442024c8e90d6a0122063cacb03ba0b0c2d840a9802e007400f8af481472b544e980c6810b0c14461407995aa274c468809a80c7001c56880a8800f2b3c56c8009012a018c2d5800700f2091412383df03ea09e439080a280f3018c2d58acf007601e4004830501fe07040bc896915a2001c04a827d09fa06dc4b380851845077e0f08082833b00c422641898b6e2b3a018c5730061042e1cb88ec80c701e45678009012a0c140c4819d03be00241828acf012a25a407f818912ce13dc56c80630ae6070404a830500f208ec195872b0102042c13e80e30b860aac0f98a1d0ba6150c37140639596018c56581e115a207041828547074e1fa4079809b15c606f4569406380c6001c0e08305159e131c18583fb07f2184424b82b90b86308c44f82bd0c060bda031c93909ee15cc50e867700c61b6c0f9821100d60114263810e833b0a1413d823b033a028a0f9c9390cee013c108872703ba01141b284c70c91077e0048ad1145a01e41828acf12d203fc0c4896709ee15cc1a881e70eca07cc27e85c303be2f442ff8acb06ce08ec39580811586174c08582ab143a013c19b81dd0e3a0e420f9cad100122b3c04a830500f209f4121823b13ba1de4565410b8bba042a0c4c9d315a103fe07f89d315a103fe567818912d2002404a8ad903e624ec4938ab511322b4451680ff159e002404a8485066e30341858b8b079a1e5434941f392d2259c32e8ad08313002402b85aa81ff25a456c88fb031203fa0f1c33111ce25f20efc007071217ca0e2cacb04760a82061c74f0186187a0d8c1b115a9070e56a810505060e7a0dbc6bd0ac90166167836507ee01620d8c243047606742f44107959e17041408107089d06ae53b8ad4833b0044565419792ba2b520c6cad50bd211cc53d835e83032b5441f809b02921d3a0bcc30505f1058e26884dc82c317bc063843a82a72b1c04a8305061e2e141b181ec810712742238082828f1eac3864069889e1fcc03488fc826b2d6c099c7a304c504c618981c2818f2b5400880c68137026c56a40e98cde083a071c6e10dba107a054c28f15a9026e00886ea810b01e401d805703820c140f08843108a04b404a895915a2170c2e0807d010a19bc3c6809b042a107c06b80a881371ec447784c7072e213c2b981c1012a08641918335113e28744de805b08be075c02283cd022e15340a3407d80fa01ec5614085810a026a054c57315a606041bc8aaf13e2126404b8ac28147090c27e832680af00ec566802f060a025400888ef15a2274c05189d3005e0c1404a8011048608ec5ff861d0152259c4b481e1041a015c1a840a392b213f45ff8565108a210c093849480af00443bc8057114100ee01d8137001100ee01d89d315a100ee41f88e50f4a00ec05180950011028e3d28011107e308c0718959014603a40638aad15a615a428b84ef15a204c43f4817880770c7401d8441158d04c60f083510eca2282074c07d00f609ea071c0e313a62b42071c7a50022031c0718969156a2b4409740e394322c3a054c09512b21fa458881f480f3054c004405d8f3204c202bc349052100ee18282348023001c5d2860e800f2b3c004802f012a0c141148ba50022001c274805715a6179c01d87e912b2131c03c822103da175201dc36311a1)))) (q (q (ReplayFast.packedGroup 6 0xa8201dce7900760c0c714803d004a07e400e85cd19fe08942158d4b01aa189c68985930262210414e82d3008200dc7518ee500aa0074011811104a22ad40128037060600ec5658ee515a6177c1bc8e791c5200f40fc85cd19fe08942158d4b01aa189c68985930262210414e82d300823a8c5678e65084204cc0a6814b0fae09942c68aa518262d1c05580a501d608245c8818503de02ec2588d8b096a012202ace150b722024285815f017e16345528acf0b9a3a8c027cacb15a6177c1cb822d1dca3bd45bb85b915a235847328a5903de06141ad82d1086214d2011c03b159600dc3cc8acf0b5e008c024cac701022b4c0b58aaf043500ee5678ad1158e0254008834b057e00ec3cc8219004602140a48b370a4d00f6012801d0b9a07e46a5879919fe06840118ad1049e00f4012801d0b9a07e463c81fd11820a7c56788ff159604441288435156a05045698c8d0542103201ec03d00220d2c004809b053e2c4402e8acf09fa11b401d84c70a4d00f667f82250856173468985930626147a01bcad1004a002456780950f32093c15c8a2d070e0b6c49c8937042600dc14c842f0eca1f643f787cf0f9a033c01e40378f320ae449c89370426096c0fc800900ba0c0c5168ad3049e0e1c522818f12762b3c16d8b31014602dc1728acb0356092c01b8ae0807b01145e14037812a16bc47485d51366008c0d889e90fe602a44ac875315ee29ac185836f04661cc200ecad1159e07e400e8009006e013c02a8799049e0ae45168387127224dc109805d044200f414c87f5085d00f6109824f012a028c05b82e5159623442378363183900de00e8037003a1e64568824f145a0e1c14c81110fea10ba01bc03700121e6456882b9127224dc109846d00120c0c3cc828b05ca2b440dd82310c3a0ff417c823b0b5d00de56580a315a100760048799006e2b2c01e8049003a2b4a024c04903162b4a024c2e515960a2c2d7823b04e6018a00ec1110606007401b803d009201e45658573119e0de40c585d10c5e150c10080e90f6901e65678ad1049e2b2c04a8799054e16ac03c8243022209440bf83310c560c7445f8227026901e63cc85ae809300940fc8303159e00f4568824f1dca13f401b8acb086a352c67f822501aa029c6b0801d0842025473287991d4638a470a809f05ce16e41cb8031172201242d5817f1b16136431b8b930f4e04441288b5d16a22ad45ac8809054216ec3338a590b1a2a940f781848093062418581dd15b215d41b68bfb04d900f601b8acb060600740fc8acf012a1e641738031037607742d5895916f605fa01bc01d159e0254008834b00760afc01b804f0376077201bc303003a2b3c01d8573005b0e5c114401d959e0254263848515a2093c00e80110301007600f801d002e2b2c17380c6804b00dc01e8acf15a2093c012826104ca00b40888494805b09941308009012a131c01683150f4a01e402482cb0b5d009601b8acf15a2093c3d28b31012224e449b8213016e17a40e58b0f143e291415888ff0046117401281ad13662662048c03715a2093c27f8a2c80f300243d2812511d223fc43180cf0e1e04aa024c19715b2002404a84c700861e9418187b503ce2b4c1bc85df01f603b4474804911fe0c2c067808109820d1401381b9055500b63d28303159608645698acf00460d2c0088009062a010c263809515a2015c15f811b049e01e40f4809b16220d8c47d8379089a00b401380e102b2118400682fe807b00dc3d280f515a100de01b803d159e024c56780370012024400b801d15b2027407d85df15a50276565801106960afc22640938b9e024c270801d002e2b4c4dd8337038d024e56580a315a100f601b801f003a005c1cb803d15b22b3c00480e515a213f42e085c3049e026c56580fb040a17740a781f0807b00dc5678009058a0e5c4e58ad1049e028c565803d05ca0b9c203403d85520c54049801d002e090c1368295122a138421f8439162626ec23b4037959e00dc0cb8009007a09a401b403d858a1554263804315a21234127820c806f1e940048183124e2b3c04e804515e600f401b80ad048604dc088834b1596133c56985df020a111c42b8b490f6a304a056c0090f4a2b4c0bb8acb0b5e0b2c040810503ba03ac5578360813b060c56780090f4a0c0c04e85330a9e14dc29c852f0aa62b441278ad306f203041818ad306f22b3c00481110696233c5658b2b0c0e0c5404a840d04022b643da88e9081619bc27083a10e6202b42648481060103065af80c100121e945af830315a60de456785df15de2cac100819911d216bc56c80cf04760bec0ff8103120d03065658011043200ec04d8b11004613f423682070742138424d8029066e077406089ec813b02740c14177802200ec0ee82bf15a2028c1b28598813b2b3c493800906062b4c18a83790ad207ec569856902ee00ec04e8aca8267044409941fb812a0e5c59b83d50616077450e849b004e0f3c5214183801215540218183159e0024162831500762b2c17384ce83070c1c004409d86f2177c0c18b2b0a26151404e81fa860f2264246430395a20a3a163cad9058e26e424543018fba1c1408741998a3a066212ec30504b901a6034844a85ff035c00a851083b3091401781d88113022456342fd934a2f6a08ac31d0e2604520f6c02f03d905d64ab8ad482c3) (q (ReplayFast.packedGroup 6 0x11e0048a2d0f1e093c30d8033003a2b3401d830505662b3c0fc809505b631e4023804504ba04ac08b80591d4607dc01e87e11702015c565823b00922562023c00d0f1e28b451b8e65051e0acc2dc8e291c2a00cc00e8d8d19fe08940fc8d4b01aa31e4149862717262d745ac8009013e2b34182824f143e291477a84ff0c362b3c04a85cd06d21f34406880f0fce1f64689827f0b261ed401a8beb095212c40d884e90bd206ac1258809008e1a5c4ac8767027617f435088d90b121784221804d05d6026453e8ea301be2464331404989fa068a01ece65001a0a3c15985b91c523854019801d1b1a33fc11281f91a960354149862717262d745ac8009013e093c51684ff126e3bd43c7861b0b9a2b3c2948237101204ec52c85fd154a0bac04c81ef0c02065c07e842480770c1412783490eca1ed45f581b101e500ce006878f159e0b6c1278a2d19fe08940048e6509fe15240c78ad31dea24ec71482b3042e1b844c8898b1c2a027c6a58ea30b72025406a86dd159a363418281b1006600240068acf05b6085c04a86dd159a0c146c68cff044a352c06a878f049e28b42a482b30b7213fc4c88ea31c52027c70a89370dc2059477a82e91cca099c0c98acb1ac2029c55a843517261d945ae803716b231e409581a70f9a2d443f38809068604ec52c8b6d0bfa1a5c552860102d100ce2f384e90bd203cc4ac801106922b2c6b080a7006e10d40778b9318f21fcc095806914d6225c5ae81a7146e32342348b5916a22e8c11b80d319fe002463c81a7058a352c3c7824f145a15247148ef505d22b346c6830516a204ac0398a370f9a055440787e708860d0c01940378de2087201ac93705ed00ce5b687d71612011c11f400d95a20acc00640158252047c17b4013899226940da400d959e00f45668acf0012131c0218013059e0b140278ad1049e00dc18a8095001a0d8c1e5858f12e623b42ad830b07f2015402e8acb05aa11bc48389151626141a006cacd159e0024263804300260b3c006803b058a013c568824f006e0c5404a8015159a2b3c00484c70086004c167800d009e2b44127803700760b1418a809505aa00d40048e15006636341628d4b00762504646824101aa2b3c568804f001a131c0218013059e2b340248009062a0f7c195817316e6037456940498676189c5c982d9086a093c77285b9006e0c5404a8e6503ce003c156828302e607642e18a2d16e613fc00188ed16f224e44988937087e15643da82e11c523a346b08b5d1dea1e9c5ac8b51027a202452c85fd056a012448b82e3045e04340ab40499cca2d645678a590bfa213c0048ea302da2a94456809903de01245db403583aa2b8c24e803502360d1c5b3846f15ee02c4086834902de13f444f8234802b2b2c0088015055a0afc516827109fd017656780950022224448a84fd00dd015656c808a802b075424e81e1006a046c17081dd09fa0192009cad1049e24ec51684fe801b00245678ad1049e131c0218059159e106c0048037009e010c56784c7007a2b340448095062a005400980cd0d8a035c08d87dd007600344be833115a2182c057805f027210cc18586770f1e08c2027cacf009e091c01e8acc809f090c568804f048a08ec1a28acb00221874027823b15960044122803b00122b3c5688243049e00dc04a8ad917fe07d422687e9093a00d2027cacd007a2b3a01bcacf006e00f456640498602056a01dcacf007600f660b802280772b340248009159e131c566803d007606bc0d98363088e022a024ca6500122b3c566803d007606bc0d98015010500ee0048ad1028e00dc1278043098e01640d78315012a07744768363093a00ec08d403d8f5624ec568824f09f500ee0048ad1049e010c26380590f5628b40ee830b031e009c50e40378596015c565402395a2007601e80370046002400e824f058a12fc01d8799055e28b403a861b126e263405b821309fa11b402480f3050209bc474872e80932b3c11e844511f20122014c4d306f20e5401485df097e0774280808f014a12ac18f806d0235012617684e2807b2b44127801f0042006c011800915a600741818799055e28b41ca8939126e26340c780b71132225c25080c28077008c004831d060a01740738251156a0aba01bcacb0046007456880a3131a0aba012c0ff0321008e00e8799060600240118acb159e02540048acf09762b4c2b483a909a6177c23e8415041200940628b2b03b9009606c854110a5008e0f98218803b0c0c714803d004a07e46a58cff044a0074215802318f20a7c6b087a701aa189c5658435166a210414e82d3008200dc7518ad1181e2b3c732814d007623a409f82bb15a60de420685691c5238542dc83971012296409d85fd154a0bac0f781851e063c1452788ad0a5a0ff424d838c8077008c63c8acf05360094516824f053e2b2c22288c1007631da011cad115a6009400e8023053e358456583031c5200f40fc85cd19fe08942158d4b01aa189c68985930262210414e82d3008200dc7518acf1cca05340248023159e0a6c0128a2d049e002414f8acb088a230401d40499cf210343338155191a2a9409f88c705d60aec16e8b09009d00ee3cc81970352028401d811104a209b455a80f1132a1c443e5403b83f20254127879900ba096c172818d04fa204431c402380460444128803b156a) (ReplayFast.packedGroup 6 0x19bc431891d0255009e004805f009203445688acf098e0254732826104ca0c1456587b1025e00b43da8027141604ac0eb40498012017c0178ad1000e344c73280231b1a352c2e68d5f1596323419d87a7025e00b43da8e15004e282c16f803198f202d2016c78d0091001e0018acf005a001c1ce8ad2805b00c40018057048605c40de8ad2800f00241328acb00ae099c003805f000607041218671137a1b6c034802d159d015e0048007006201a402f8003038200bc567809504c20c14565801100ae1fa44ac805917fe1b6c4de86710e422b4c0be802d893a07540f18774800f0024018806900be00bc567809500060c145658011000e01ec04b805b159e000c56c802d12222b4a016c009159e008c02f80030382001c0178031048609945658259109e021c0b7830515b20254263810704ce05c41cb857300d209841ef849d05e600b44be86030646227c50e8677027203fc02284f70421016e02b87e912b22ffc39089f08063002456784c715a2017c02d825500620cdc035800900c6008c02f80030382016c1218179007a2b3c263809504ca2b2c12c884f04ce098418289bd126619c44cb89630602011427b81d680d7001c1a48a2d058d00c6004806304ca2b2c02d825900be000c0e08023048605e44278267007a2b3c2638095060a00fc01889bd126601aa02dcacb0022015c15f800900be018c00181c1004601a43f48179060a2b640178acf012a131c01e8ad1159606742538c0d00da016c0f6406d8012018c4de805f007a2b3c263809504c20c1456586e1093a079c3da892d00d719c44cb830112c501a65688acb03c204bc3da404d8b8e3bd41ad87eb009a14d2031cacf00be002407c800280bf008c566405d849e0f2202ccbff13e62b4201dc1270cde00ea02bcacf00060e74569405380122abc24e891300a5008e36e802280ab15a41bc849a809f177c569404d8b8a059a024c12f0f69011e4ac84ca807b002420e8ad9059100ee0e98ad4806b274c56a403396722b52016c24915a9009e7148026805313445e684ea804f385426d402181920fca00ec019004e00b2006c4e1001a0e0200dc095098e046a00ace65159e10842dd400380062b42006c3fd17a5001649b80150585000e0068cff044a00cc0fc8d4b01aa1e3c1278a2d0012399456782b3003a0a3c30d84ff1c2a36347148ef5126e16e404f803504ce2b2c6b080a7086a2e4c5ae8b59000631e40d38b51101204ec52c85fd000a26247518aa505d602644dd81ee800b0014732800d051e0acc2dc8e291c2a00cc00e8d8d03f233fc1128d4b01aa093c51684ff126e1e3c30d803504ce029c5c98b5d16b22b3c56584351ac200240018c79034e2d444048a590bfa027c09d8ef515a62b3416d801b1d462a9417580990c021a5c5b6834303160cac01080d1022628fc09081c4804300343c78a2d049e287c01981f91a9613fc49b861b006a099c6b0800318f22b2c21a801d1b1a0acc1478e65159e16e470a8e2919fe00240d38b511012296400d8ea3044a03540538b9316ba2d642fe809f02762a941758ef50132180434b8b6d06861fe42908acd065600141218c8d0e5a00f405782570fc1006e0028003049e003451684ff126e1e3c30d803504ce2b2c121800900660074566830512762b4c0c78a1f051e2b3c0fc809501be263448c825d08de28dc45f82d7122a1f3427e8b13101e1f8c3ef81a30232271a002c00318f200d41218009006600745668305049e003451684ff12762b4c14782b30f1e063c567809505b6006c010801f000a01641b783f707de225c53580450936323451b8ba9007a3a8c06f88f1094a1d2401d4003849e003451684ff126e1e3c30d803504ce2b2c121893b15a60a3c159818f143e00245678033012a0b6c001802904be1ed44c282970eca08e40d1880b0fc61f7c27340298052006c010801f00b20dbc1fb83ef14d6011408081090c42126c33b81150e0a0f643984029849e28b427f893b15a60a3c00e8acd0f1e063c5988a1f03f2002401483fd008e24ec1bc849a808f266438287110e261f4421688130fbe082c398402995960c1404a878f145a11bc45f82d7122a08e427e8b13101620343f187df0172068c2ff811909ce26cc0e84003849e28b427f89370f1e186c1338acb0486002400e8acd060a24ec50f8a4515a6063c598828f03f2025416d80df131a26244c181950006006c010801f06d60fbc44b80a1094a20d401d4003800600a41278a2d0012007456680df0f1e0c14569803f0236009c0ed402988de22fc02482d680072b2c18280470006006401f85a3030e067c014404795960c1404a846f117e245411c8b1310161f8c3ef811909cd00ee0c885e2806b0024019801d159a0c14127800d145a13fc49b893b15a61e3c0c7861b143e0a3c56781f9012a0b6c01d80470472202c3f187df0fb209fc3da803517d606c427485e9159603cc589804d1d462624027801b000a0464286404f860a2564140804f010e01ac0ee802701ed013e57a803f05c50136732800d051e0acc2dc8e291c2a00cc00e8d8d19fe08940fc8d4b01aa1e3c516824f143e011c004861b159a00ec11c87e70856189c5c98b5d16b22b3c27f87d904fe00d456584351ac21e9c5a8880914b217f404f813b0f6a24dc146880f1dea2a94175809903de08ac4568ee502d9))) (q (q (ReplayFast.packedGroup 6 0x2e0048001000a008c566823b005e0c1404a828110da000c0068a2d15860d2427e805d122a17fc0e68569001612f41bc816f0206107c1908015000200240118acd010208ec0e18643139615040098010802b09dc0e7801503c9001e000800915a6008c56680810dc2036c5578006802b00240118acd060a205c4cf89a307720a1a008c5ad03a900360048001159a08ec096808d06c606fa003c00900022b4c0118acd0102001407c80eb0ad20de4595815104f6264c27089bd168e02940104005800200240118acd000a000c5678095010226144c58261127608ec1828ab503ce131c569839d093a244c0ea841f0c1200e40124005959e000c000800900462b34182802f0476040c04a8007127614ec493853d0a5e0bbc2b784c7098a2b441908687113e0d9c0028281117e13f414840079262001c568400b8002180c1978bd4800f00240008023159a00bc11d8305159e025400382a700fa0a1404b804f152a2b4a003c0010012008c5668acf060a00bc11d8103124e24ec006830b000600c400382a5000a15340b183f306f22b4a003c00900020c1449d802f012a131c11d8281117e13f4008803f003a001c005810b0236122c1b1849d0e421df2008c009000200bc11d8305012a0a140188103098e077459f836d17ae0d94167840f08ce0e642328039120e0a8c223400d80462b340068001001200bc11d8305015213f400888910bd21c84131877d04ce09e40ef400d800600240008023159a00bc11d8305015213f424284c70afe003458988a6801b0004004802f040a053c15480a5019608ec0b782cd003e005c1828103098e1c642838071065e020c01c86888017002401f8019002e24fc2ab848c800f002449d8367127a23b2002c0010012131c5c2889a8003000c0008033000e29bc0048001001600cc003805f060a00bc56580110ae6087c1cb801515a206c412788a7000a2b3c27e846d132624544ac800d088e019a002c0071596284c002401595a2002402f8acf012a2b2c00380110bd2091400a85f70c060e5c000803304e200b44c982d7056e0154569401580120e5c005805f0ae6070400080330046001c017830515962b4401a81b11122058417784fd08da03cc5678031066a256416b84c7056e00540048acf098e105c0bd4015893a01dc2a580050a9a264c270800d17ae0b0424280290579000600480330dc2017c18280150db61b5c5658ad1036e11b436280070002167c01784fd159e2e340f5802b0376011a000c0090016017c182801515a2000c07183230db62b2c00380230dc20bd400885e904ce000436b81b709fa00bc236895905ae2b3c2fb86030d8a24ec49184c7056e054a00ac6db0dae001c56580110486083a005c00b00122b440018acb000e00442f4825304b2357c02f802f1a96009c646833b0f4e23bc6898033004636342e6820316a202d46bb8c7910b61b1417e819b0f8e2b74567400b9cca0024569805f15a200cc565803100222b3c18280070362093c0ba802f122a021c00185e904a60b0c12c83970ad2002c525807f002a1384414830b056e0f6c2ec8060802b00245658033000e0b0c01388ef1496057402a400b800e00cc565801115a217a412982c3097a0964005894b10c6000401b400b80122b2c0088ad100662b3c02f8305000e06c41278175005e245404388a708da13f40118d8d1a96009c646824101aa0cec0288b931c2a0b7c00580090066017c017802715a22b2c0038011114e11b427e8acf0bd2094c161886d04b206c418289bb007601fc13a83250fe606ec023400b83761f847518667154a2b4c001839d1a26357c3d3800b002a3b942c685e904a60b0c4368c7903da02f437089c9132638a440a84e1072e07bc104804c806f00245658011159e017c18280070362093c0ba802f122a021c453846d09fa17a412982c310da000c46881bb078a07b408789c900ca00740234031800617dc01840338006002402f80f9159d009e0048027000e017c0178305159e0254016895903622b42016c0071596004427e88a715a1009e02f8003159e0cf40048acf098e017c04a80d1000e0c145658011004e12e41b28ad111a2229a013c00900be2b3c2638223008600e4022830501a206940a18095005a002456784c7004e15fa016c7e9005a2b42018c00900062b3c1828214805b0024003805f060a2b2c00888a7049e28b43c7800500660d243e48037022a2652013c485159d001e004805f005e352c1828d5f004636345678095000e344c13580271726189c363833b11e62aec64680d1098e00f425c40278012018c7518acf032e009c3338aa500be00bc6a580071a2610847328e791abe2b2c02080d1191a0cec3d3800b12a20bac0188acb005a2b42018cad1025e1ed44b580090062018c0038acb00be00bc568812f0f6a3b9401e8d5f1a960344646833b0f4e035c06d8d130006399456781970046363475185cd0ca6195c63c80b5102a07bc56985c7073a014c77a835b0fc21fac29a859502ce0c4434b404180122b2c132826100be2b3c04a8305098e2b4409780490f6900c600480631596017c568812f0f6a00f456784c701a223bc06b80db0dc2099413087b1012a000c18289330ce626f40598045132e2b4c180839d00a5002e00480231b1a00bc6a5800b049a173416c804105e238541ee80308093) (ReplayFast.packedGroup 2 0x2b4c2ef84c7028a0e8c01c801b01fe048a002cad1000200142ef8ad2800b093c002800d000e002a006c4ff1459001e000800900462b34040823b060a001c20f8289023a21c4025800f03920e92005c0010012008c566823b15a6093c0178305012a0a040018007010203ac27e8ac30692002c1b3848b1459)) (q (ReplayFast.packedGroup 1 0x16002800715a60004004802300062b34182826104ca020404a84c7073a07540f380490f69001e0008009000a000c0118acd04760c1420f8ad9012a) (ReplayFast.packedGroup 0 0x5678003000a2b4c004800100462b3406d8081155e0e742b4877d0939))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840081000000000a00080000000000400100080a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840081000000000a00080000000000400100080a0000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840081000000000a00080000000000400100080a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 87, 100, 114, 159, 173, 175, 212, 219, 230, 235, 250] 0x4000840081000000000a00080000000000400100080a0000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
