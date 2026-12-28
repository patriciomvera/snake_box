import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbfd782ee)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdcdb224a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1e6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xced96242)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac678cb)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe75c7250)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619431823) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc758723e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114621440))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2b45588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb6d66234)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c470881)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee5d53a8)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842e851) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1a433847) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844e899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233464851)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcad8e240)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x10e195) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c1380)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4788b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd9dac248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbbd702de)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf25dd256)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xbe15c2781f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e80c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12681c)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd0d9a244)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb0d5a2b2)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x117197) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129822)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c64851)) (.fork (leaf 0xea19431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2844f88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c871) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16629451883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd7da8248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d42a835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb8d6a236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22a452889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a62cc49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba24c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea35462895)) (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd45a1246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c437831) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d88b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x10e1f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4780f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdbdb024a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbdd742e6)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf45e1258)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e434839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x16224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x131832))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xae15429813) (leaf 0x122814)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc8250)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c66891)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2844f897) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe2dbe37a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xa213c2684b)) (.fork (leaf 0x1101a1) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb7d68236)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12b826)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622a453889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1bc33863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x10ea1b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeb5cf252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4d897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12589a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x6704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c8a8)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc2d7e23c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61bc35863) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc34867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd1d9c244)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe95cb252)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234467851)) (.fork (leaf 0xea1b434865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc9d8c240)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd8daa248)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101df)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf15db256)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12781e)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19426845)) (.fork (leaf 0x1822844e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5d64234)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xcdd94242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc6250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a452825) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b859) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11d88a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e434859) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc05792f0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x2023c4768d1)) (.fork (leaf 0x14224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcf597242)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe75c738c)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1540e815)) (.fork (leaf 0x14227c4b88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc758730c)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62bc568ab) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe24e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11b806)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20238460881)) (.fork (leaf 0x1b62744d893) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842e821) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc3d802fe)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdfdb836e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ce1a433827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844e899) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeadce252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d436865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10f195) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x128820)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12581a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbc5712e0)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x6604c)) (.fork (leaf 0x17627c4d88b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x12c828)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c6588f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11e88c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c698cb)) (.fork (leaf 0xde1ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f89d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd159b244)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1298a2)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234467851)) (.fork (leaf 0xca18c22825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2844f88f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2022043c861) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe214427811) (leaf 0x120890)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde1ac2784b)) (.fork (leaf 0x16629c51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd85a9248)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x10d1df)) (.fork (leaf 0xea1942a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb956b236)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x1762744d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf0dda256)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11f88e)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d22c454889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144858))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe0dba372)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3544a855)) (.fork (leaf 0xee19c31847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x14227448821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5563234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf616c1d81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d632c5586b)) (.fork (leaf 0x10ea1b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdbdb035e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e43b869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf4de2258)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc157b2f4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4e899) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x122894)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1be36c6b8d3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10d197) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe7dc838e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c66851)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1541a815)) (.fork (leaf 0x1be2844f897) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043e879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc8589310)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c63857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac2684b)) (.fork (leaf 0x14e29451883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1d432835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb8569236)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1b62744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x102a03) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622a452889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16626c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe05b9370)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde19c31827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822844e891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x123896)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021c437851) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x110a1f)) (.fork (leaf 0x13e2744d893) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a824)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc214426811) (leaf 0x121812)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6689d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21c434865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf3de0258)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12222408809)) (.fork (leaf 0x17a2744681d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15626c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde19c2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe9dcc252)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xda1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xca58d240)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd95ab248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1181df)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xba56d236)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5602c)) (.fork (leaf 0x17627c4d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc6d8623e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12789e)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xce18c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844e821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb6565234)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xce595242)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c678cb)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc638a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x134838))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1de39c5786f)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39462865)) (.fork (leaf 0x1021e43a869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213c0c1449593ea0c44531830c86230c444fa448b837a141a11bc23713e111764f787610d5a1172244c7db08c31e9c3ff445f916e17a430a445d93de158c4ab86cc88b70b1415f817e88b310f4222806f08da06121fdc2cf07f5115e0d587190ce619ba22ac9f90e3211464d6899088971a2c3794449835619cc354866e888f066411b4417873a0e640c243f78d3a0fda20ac9a712c22762209c9f9134226ec2074411902e2ad440d440f932e27e2206c825103e061a204c9c113f110064368400880b22bc4538a04880321bc0c343fb859205fa1fbc68b0cdd0fce37e8a9d0ded0f1e5298728878b20644fa43c393ee217c09b8860877b0d2c1a4817e87670c5c18e818487433a8c759425d84ba338a1bcc25d19c10d5e12e8cde86ab097466e435384ba336a0e9c1d317fd0d460e98bfc867b074c5fd432d83a62fe2183c1d317ed077e0ef8bf08603077c5f742e383be2fb215dc1df17d50ae60ef8be8840308045ea42b784022f4a15ac20117a10ace1008bce856308045e642af80162f12156c25716dd0aae12b8b6c8553095c5b542a584ae2da214dc0f9169908861108b3c852f088459d424f849e2cba130c24f165907f658f826103fa2c4214ac261161909fe4f585c484f7279c2d7409393ca024a030c9e900c101064f2804084f3226c55f889e84ef211c469889884eb17dc3aa4273869e05fa138c6850df509b64fa84c104d70a9c184426999ea33dc133c7bf055227d212eccd700023362129c9f305e2011c17c421393de1b4c53f86d0841b2d145a380918b5a02444fb4201979206ac5e541df97ca1a445f341d99802300c0eac6a513dd074e5f981b117e903ee5da8bb3147a2e22005c00b175e2e72005c26701f6095c5b8820b16c6094c5a98221168607640ea81df040208340e9800b1d623abc569400b80162b820e9c1d315dd08361068af88403080458341df83be2c5a0eac1d5164d07661098b3481f7095c10580f90442093c5c28b8716ea2dbc5af8b6116ae2d3c59e8b2f04ba07f40ec8b0f16222c2c57f80fb15f9097658f8b1b04b9099e12b820b01f22e645cd8b8904c62e045b78b61169a2d145128b4684c72e245b98a3516e909861308afb03162bf2130c1d915fd097631989ec84af2d940d68b66841703e41298b5081f3095c12e820b03fa07645908b2316362c3c5888b0b15fe03e457e425d849e2cc212bc221167d094e129824f04262cca129c2211681093e59480031655088659b818d1671084e0ea820b164907560ef81d51629077e10081df16090806106820115ed083610682131d5e3ab4568421380162b7a106c1d315d9082e0ea81fd162507560ef81d51605077e10081df15e90806100820b1d5a3aac567420b80162b72100c1d315d507f60ea81d9160107560ef81d515e5077e0ef81fd1d563aa456641fd80162b6a0efc1d315d107660ea8af103b2077c7538ea51591077e0058ad683b3074c57241d583aa07647548ea7159507660058ad883ab2b9c0e9c9e915c5002e4f28ad48013002453e800a837f002453d800a837b002453c800a836f002453b800a83670024539800a800f002452c800a800b001450a8006836300145098006835b00145088006800700145078006800300045068002835700045058002831b00045048002831700045038002830f27ac4f38a00830b27a44f289fe8307279c4f589fc82ff27944f489fa82d7002c4f1800882d3002c4f0800882cf002c4ef800882cb274c0054163939e002a0b0c9870015057e4c2800a828b2604005414191e6002a09fc7d7000d04f63ea800682771f4c00341398fa2001a09bc7cf000d04d63e6800682671f2c00341318f92001a097c7c7000d04b63e2800682571e6c00141298f32000a093c69b000d049634c800682471a5c00341218d2a001a08fc693000d04763358002823719a400141198ba2001a08bc5cf000d04562e680068227172c00341118b32000a087c595000504362c980028217164400141098b1a001a083c58b000d04162bf800681f7152c00140f98a92000a07bc0070a8a001207ac0070a860012070c0070a82001206fc0070a7e001206ec0070a7a001206dc0030a72000206cc0030a6e000206bc0030a6a000206ac0030a660002064c0030a620002063c0030a5e0002062c0090a5a002a061c0090a56002a060c0090a52002a05ec0090a4e002a05dc0090a4a002a05cc51f001102de28d8008816b141400440b38a060022058c4ff001102be27e8008815b135400440ab88220022053c2bb0009028e15c800481430adc002409d856a001204dc2b10009025e155800480fb09e4000407b84ee000203cc275000101d6136800880e705ac002407182d20012037c167000901b60b2800480d7058c002406982c20012033c0bd0009019605c800480bf02dc002405d816a001202dc0b30009015e057800480ab02ac002405180fa0002027c07b0001012603c8000808f01cc002404380e20012019c06d000900c60358004805f01a4002402d80ce0012015c031000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x255c4f9840b070a27c404889ef09ae29c445b84890a8227dc08980f50cf219f428d810b052608c40cc84eb04f60d7c0e185b106e2074429d85c704fd044e4f988b7022615fa0e7c9ef004e00940e789f109f61dc40eb84da89f727b401c89f3006e00ec45b84de89b31d843b884db03ae27c21c2c8b70709044e20581130b09117e08981170c89075e528822e839f27bc01c89f3006e00ec26641259b360e7c6ce41199c4e38a44978931030d02e64f7803913e6255c01480b9008e008c27d8311092a099c4fa830d12fe117c0128037007227cc45b853913de00ec0018027031627b408c8023017227b4014804709f60c4422f8037007227cc45b89ef0076000c3b0869f0b121e040918117030e14844fc411993e208c40eb81cf045e1dc426b84d90bba185c0a681c3022e27e44f984eb13ee20ec4d781250232061c3d688648a43099c0c5801104ea14f429344fb804a009c01c89f313de00dc01d845f12ae13ea244c54113de27cc2d485a509121eb4290818703061c0434e86d08a4315044f985a90a4113ee27d89f1015208c44f6857711b6096c28f45218b4a12243d681830ce2061a26cc9f3116e169c26c44fb93e622dc4f787610d3e048c2a7445f804a00dc01c89f3116e27bc01d802708be148427d452f9ade360a27dc9f103ae27b427d822e8a5b378c0d98de48a5339f42ca4521806e00ec01c89f3099a27ba092c1250a522442265c7610bb61ab42938754870b1f74281410f93ea132418640b98072011c01d80270052008c0128003031627b4296840b0a4227e44f789f30afa02e4054840b0a5e27bc4f9857b021e1d843c085db0d3e163428a874e821f27d44f885150a16177444f884f070a0fe408781830aa20c3c2ab869d099612dc34585350ef61e3c3c88a850c861be40cc81170c9a1c1c3808237030e08ec2c38a0312c2164229ac68b13de1a7429789f30b02190437d8549022e192c3268707030e161c4b085348afb12e42be85328a6b15a429a45878b0e164c488453f8a7e3a1a2cac53f1d09152e2a589f68b2306f4502440b91ce102c4fa452193de00e44f989570a41162e2ee861688af1a7434584568ad326fc4dd8a048a6327bc36d86e50da914864f68027004a14843c08791046114864f785210d4627b4054852d007227cc01d85810d9e14c43f389428a4314b44f68521006e00e4023803b004e00a401180250006062c4fc85690b161e042ca458b815214bc4f789f30b02135c09186710cf219f434f89f1046206640e781c309d627dc2d281830f4e1f8c3ff4569815214bc4f7858513ea162c1c283fd061e155c26585dd0b1a16444888593030e045c2c1451b8a3615a42cac7910461160e2c186408b2327bc2c887910db21b8c26d86ce8b23147c2c085908b2727cc09c813d0ff916464f786db0dca1b3a26cc5a309b116363b0869f0f02153413a884f0a4d162e054852f13de161c0c381170b4e16a44fb858913e208c43c8858109ae05340cc81cf09d6070a118c9f10462293c11645898ec2176c30b458793e604b409787fc8b0b146c2b489f10f220664116452f8c0a182c2978583950a190a2c0c6030c1219022bfc9f3081a1f7c4004137937e1e1c4ee412393de1b3c09186cc824b04944f74119823204da2b7c6ad128914be302860b0c8104de09b81868a5314a44f7452d93da27bc01c89f30afe00dc01d803913e627bc4f6856f13f2009c012852d099a14ba2bfc4b90a6615f61fe89f48af714ac28d89f08adf27b405489ef007227cc01b803b004e009426688b713e2137c3b882310f2215a44fa83fd0a6515a647385770a3d155e4fa84c1061d15562eb859a824b049c09286ca8aa327d4264830e826f27cc09b813b0ff9153e2f487dd0c2e200408b840c8a9b17a444f454b86c2297c1b14137823204da2a4c9ef0e0219c436a45478e061bea2a2c7030e0e2812238ce2708e238a22a1c9ef0dba1b9c36744ed9ce213b4739454193e61ffc55c87fc8a7f3a040de8e828a7b1f8c42787a30f4114e601b809113da27bc01c89f30076009c01288b70a0e137c4f88771033208ba29bc68f1215147e28f89ec8a5b062c0118037007600e44f9852d13e227bc02380030052003c28a852b13ea22dc2ee88df09be227444f861b0fc621443238183070a0c3c26084c909961a2c3c8869d0df61c04360818707ee263429ac90b0266244a296c4cd13dd14a608f81210d95148601c89f313da14cc4f7803913e627b4290852913e214b41fe89f48a6722dc2ee88df0a4914c64f686e10dbe147a297c8b709b6137a296c52b0973255c35184b88a57145445b87dd0a0514a601b809113de00e44f9803b0999146e4f685770a35149e3928723030514963f3889c8a4327b401b809113de00e44f9803b004e009445b84cd09be27c43b88199045d147e31d8a8f0c79146e4f687810bb618ea28cc7210e3e060a283c7610bb61852282c5e30c2913f6351894888bf22dc27e876108bd140e2ee850191b6227227fc6f315421bd2244c48913e513f64f8823113da13ee3b884df8c2a2a3c30944db93e21dc422344d993de27cc26b86730cf2060c0c387e30f461ffa26bc9ef0d9a2a843654137826e061a26ac9f5102a2ae440944cd8ec2117a25fc23113e108b611689f08977214439085e30b3512e64b987df128112d63c0874e893f) (ReplayFast.packedGroup 6 0xad60048522849f0ad41278bbd17662ed432789ec8f3f2dcc2fd8b74849f093c5ce45579b36155c6ce479d93e21d3455387508f3727c43b080388f3322c42f482788f2f0b4c16c817e8f2b27e44e1871d0bf91e4e2b185888f23226455d889e81270244049478b98621c2461947858956127c4b6856e8eef0d0420b83668edb10840bf42718e0209c23b2c3f302421c140c3475b90f62204502475792da1d164a28abd12791a6e34d8b1c849f093c5d344ed89da39da3a0c4ed1ce908361068b488cd319a45ac473b92c625122e2c1ef03da27cc0c282890b8a0be239bc80113e5199607181a30cc91cd60e28a4103911cce729896f1ca91cc60a5873085cf0b9c1d982df029610ec398c073038d1cbe6a5831f1a9919960c6834b0cc91cae63f873519011ca66cd88711b391c9e45b858d11361fa40c1412b913604ac2d3471593e60bc404d82f28e1b1fec16a889a8dfb32f412d8cba8dd732346478c7f190231cc52a8c6a8dd3352c4138d4c8dcf21f450242f585ea27ca372c8b3115a27cc16182f08dc71e043a546e180020d0c32e46dd8bee1d2a36dc9f305f2285c17a46d7851a0d7236ac28d13ed1b3e4fb84170d9727dc1a083d706c91b064d389a114091a96202889e8c4325cc2dd893c8c030a34275843c88db0a2423684408aa707ac0f243b18d521abc0c1425b8f0a096c4f8430f8d1e1bca15bc96d08950abe1d8887113ed0aae2bb857905370c3c4fa42638d7a1afc0c142578316154a105c6b90d66060a100c83d1072060a0efc39b072e280a0e9cd4b065e353207cc89d15862262005c2b70d4a074c0ef822117c60804155829b001603e41058257178a2f1c13182af16ea2ed43008b46855f2d345b082af16ea2ed45ab862113d90abe5b78b5d16da2e0c5ca8b9d17550a6e14d8b7d055e03ec5c842ab855e03ec1558b95175a002c5e346a583b2303215bcc0f183d0aa60ec8c0a84430adc154824f175a08841558b9685532f0c1278ba71739093e1108b931722098c0fe8b78844307f414d8b7e83fb0aa435286c10442093c34d81fc8d8308345a546a58cd22d6a34dc9ed163615e458c46999992001c66546979a06001468246959a221fec689469393da37542058dd68d0f392424f8e4a89db13b44fc46839d2606fc74a42ad9d36002474e42ab85362e0c156866904162d7a14dc2ab0d06083414d46838cd22d7233ec1ef038a19e604688b113ed19de02381830fda2262339c41908b119b64fc85190cd7011c4c7466996aa02a45ab46679a8a35646ad8d4b1a9a34fc5368d348ccb021c03f466393f2265c4cc884f0a3119860c3865f835a061232ec29f05a609f232dc9f91076172a32ac55f0da9190e34286f88c830004163828304f918f64a28ac1127d18e671384771c5118de2ec85590aa518d642185a50b3518ce34880a90e660772318c82713e518be22581828c2304c4096860a8c1f1bdc0908109030d182e4fb860b158a218a305c85d13ed048637981210ded182619f83350309181e3c486890de5181627b86030b33166404f81848c0705542ce45ff9b363674092888313ed17f64fc898f158a265a139c34d04e517ae49f8aa9128d175e4fc89c1131d174e36789ee8ba327b431f81150b9f19240c345c593e607ac0f681f1030a0cc42e28a028b9b066c0ce817e8b9327cc17c8253088a10f405185c88b9726a44cc45c980de06122e3c4a7095a280a271c4e303e207122e2c9f3094e0ccc17c45c3833a01fa2ddc7ef0fea060a2dbc46d08de06122d9c0cb019e05fa2d8c9f50626102c4f645af906220cc0c3411593da18fc08a863a8b5b0ecc17945a790be27da2cec1ed03c916660ee81e300d2165e0f781848b2b255c4ad828d05e1164e71389211c5112e643f8885030d12ce0e18a21038d127e259895913e50c3646688d91409074632e865f1409011e428849e807327c435387230e9900de3f18182805327bc01c89f3008e00a401181d1097227bc4f6853d0046074401b803913e6011c014852b13ea123c18644b9897227d418689570d4625d44a2458d909e16322c8ce7909f239ea2c6c7e3113514f64f887610a7916162ee88a48b03178c428889a89db39c473984ed135e27da2bfc73b0e6e28122a4c6fb150a1be213dc9ef0d3a1a2c30b85490c8e149413d457d93e21dfc38e87508af71d843a6455790f221d40c345518f02132a2a7c7e5127d14f64f8869f0bb61e043a741d193da00e44f981d113da00dc01c89f3077e0e120e8c1d113e914ee275835c8a73248c4948a0481730c344fa4037807227cc4f78957004600a401c80b9006e27d4023830d13de27cc4bf87e709f9044e46e8112891330dc625403b98fe07cc6404037806e00ec01289ed007227cc45b802713de13644ab84890d46048a29ac69d08951496325864d0ad1148646d88a48a37189c31a861a89f71e9c431411b821a046c0c1448993e61f742ee88010c2e191c206422f845e27c222fc4e1038d0dc623e8a0284ff192c386879683a317740e8427b9226242c099818683a3102c1fe88b70a49073e35386750cdd02e601c89f3017227d44f6840b07fa22dc2ee852482271e3c4ee40f59cba06dc72f40b9804a009c4f784d9017200e401d818b039e27bc4f9800313da03d44f789f312ae27cc4f7840b0aee1e042ed845f0d3e048c45b857e81eb))) (q (ReplayFast.packedGroup 6 0xa0413e48e5854609f2470c28504f9237e0ab87d691b3023c1ae48d5814a020c2e148b993f226a43e142dd807a05e401a42db85b60b740bf48b58ff222623d8c7b111660fac4fb47b1917227ca148c2910f6227ca418cda91b5604946c78d711af51dae418831f13e5105645a81bf0ed61052466ce031c3920f67018e1686ab37d46e58354906736846da482d9aee3642415cd771b15209e6a88d66904b09a469d48239a4a34ea34acd251a810a5e14b86948d331a6434a4821990a326a40ecc851941206e1838c6e9033316c637481798b631d215cc2b9189507660ec8c2a8f43305461546fd83b23092373cc1518491a5e3498e2d107a3852349c687107a3862343c6930d0e20cc6fb46938d263812343c68306aa20b46e646838cc220ac6db46618a2e209c6d1451789da20946c644ed89da208c6bc44ed86a620846b4435385761bf46a942bb84d21a5c69e426984d20a5c15d835319d909a61348d26852f13b414b881d196513b6269881b1939134e1a88819190d0d46183881718e10c1e18387a118b90c1e15c86e718990ae613f8307187109fe0ec82b9184d076615881d9182d02163b3800704fd01fe0c680cb010a069c03f4335867e20a441783350cc1073e0d58723039d01162698044812b145c04a41fd83fa0d42130c1fd174609843438bba856307f41588683174903d607a84ec90bb03d442e484d909a2172465ce251c71231e7118e38914f389471b48959c4638da445cdfd1c2122266fe8e0e910f37041bc48839b3236ba440cd971b5d21f66cc8dac90f7365c6d648799ade361243bcd471ab921d66a48d5c90e735246af4871867a34c212ecca704b921b6654825c90d331f4648486798f63242432cc7d1925218e6298c6690c33154634400b8016310a1a8cba3056107f61a881fd16f50d465bb8b8e855b3a2c15643019d120ab2154ce8b1d1d0a567448e8e84430884616400b8442002c617424f852a3062110c86105520d44180824f04422f82430c2951839217e14a8c1a855b3a34156453f9cfe14fa276ce6f09d9217673684ec8e8339ac3a048579cd21d0207ace4701e9213672280f48d37390c34d484b9c821a6a334ce3f0cd1211671e8668907b3804349c8331be50de66e9837886af37441ab452d9b9e14b43498ddc8a5b14b46f54833905a20cc6e486931bb120ce2968de6905b36cc415cd9f104f3624412cd7510473594410cd4f0dfb34e434bc2691a450cf6679833c865b33c419642e399de0b8a34acceb057509a61a986950d2e33a41348cf88d2f1a5c68346958d2a345212eccb904b90ace65b82b2854b32d4152469999620a5a1a9c81d06a61a6465786fd197d1a6634c8ccc903b326440dcc83103331b440bcc590f433124373cc35060f308c15cc1d918250ac65dc826083b31a1c0ec830705722f6c5db82b083b30764602468797421a0e5bb8b8a841b2c2c10643a196120832156c3a1055a1a0c74c42ad855a3a821d0c3a10d0e1a0c74b4687855a3a7a07ac0f51cb61a1c72840f581ea399234dc69b1cb21a1c727469b81ea398a334c6691cae1a1c726466981ea39821bcc3790d2637821bcc52d1bdd0d5e1ab86931bbd0d5e2968dec86ab0d543498dda86ab14b46f4433d867a0d541348d0086ab1a5c687433d8d2a3472196c32d067a09a467f433d8d2e3432196c6951a350b8e171832d04d233f2196c6971a150b8e34a8d1885770aec171826919f50b8e34b8d0885771a5468b425d84ba0aec37e8cc685771a6466a42b386f20acc37e8cc485671a6466942a586ae0a9437e8cc2854b1a64668429786aa0a5c37e8cc0852f1a646674295852a0cf41278bdf05c50a560ec8c0884c3098419682bb05662f72130c1d9180d08361528669041a0a5c13082950d35102e20589ec8c6f0ec42dd81830ae618da0a1c1ab02e2055c0a145ff9b3636742ff86e68b4300043f687b90f41166e0c685a10b35190e3808642902b06fc4ec46dd93e21e0436e465d8002197232ac9ef0e0a195231ac18d0c69204e0c586368b970634052807e8b8706342e1459d8b9627e22aac1510b3905660d5816f02b2050a291c00913b9044e00481128a1f06342aa44db8ec2136a25dc18d097504de0048136888f27c411f844687ef06ac1fb4403898a0024201850f0a45204630b8a8d0c39147644d8a97114512b61ed81bf095a142428e474f8e9e27c205fc1ad017d0d761ae89f6901f00043d047d9800a1f62405c81313e9201e0df851c8ea31d444f8474d8e9a27c22eac1ad0ba9201643189f684fb000413e480390c227da2c7c0030b1d06ce0d988f69003201c4f947ff900a27ca208c41113e91ff640a89f48fdf205c4fa47d78356050a1adc35b13ed0d7e1af89f686c30d844fb436586ca27da1b1c36313ed1f560c6807e85e30bc44f94035831600d2177c2ef13e50af600282bc82db06c40b644dd836e137203bc00300ed19be0d5866e84df001c137430b861627d217cc2f913e50bde17b89f285e70bcc4f946d18da227ba369c6d313dd1f4e3fe89f28d9b1b344f747d18ffe27ca3e7c1bf13b11f3640189f286270c4c4fa4309861227d23e5c99713f11f2600489dc8f8f263c4fc47538ea627c23e2c99913f11f0e4c889f8846708cc4f84235846a27c23e0c18d0b3518ee31d89ec8c7f18fc4f647bf8e9e27c23d4c74b13e1) (q (ReplayFast.packedGroup 6 0x2b261f48aa89583226445a8ac0958f25b455d4ac38ff22b063fb852695771f9c4f44ab992ae252255ac5b10f2217dc4f644cd8ac61332559cd3513ea35546ab86e91a42208a2dfc5f10b7d2ac64e187c693c31dec4f044a5894a25d2506c34101a60ff450645cf8c8e173a554c9f3051a12ac178466393f2270c3314aa7916e2272551c1c100da0712550c9f3050e0be254fc5770c7d2a6e1a182a30501256e3c0895a94cf1fc454b49198956180217bc5f30d5615cc48c42ef93e60bbc53382f6953327dc54c835a948727dc0478a4309d62a66537835c952f236c2fb8898896b17dc25a4a8d8362061a4ffc9f7135a27fa147c28f13e52a2e148898f101d2a264f885e90f39261639989848d2728846f8820d135e0e8434948879442221a1aacdf114420d52422c73310891a1e1d08df1144208344d786871c3914b6510852c90bf0e8442f4699935e1a62134c3a1135e08341348d4085c726bc17144d3874208342698ca0865b26bc1964871935e21c2127c3a1049d076610683a103b108861d0822089db08344d783a109da362a15dc3a1135e083415d4297841a26bc1d08296904b08341d089af1049206e1d0820d10350d461d0820d06a1145e10689af0742145a1a9c20d074226bc1a98d668dfb08341d086fc950f08341d084d319350ae61d0820d05710ac61d0820d056103ee1d0820d01f50c1e1d0820d060e31d2431c00b10c521860058860909b1ccc42640f58e6603d242ec73310b91a6e399869a90971ccc425488b9be2222a444cdf111110d5e510835686f328846e18378950737c46fc45e19be237ea149c5e10bca060a148c291052627da0adc15b0fad29f62f88851113129ee3af8a5e94f305bc0b9817e947727dc14683d706820d72371c6e313e11ae64f88235147608da2ecc5d90d72250a53bc17b02fa05fa539c03b1919294e4f786550abe1c145294a63894238ea52fc7810d6e1d5252cc7b91379295e42088430305294e54c85d2866b352c19a8d4c93fb22c44fe4a4f93e600f44864a4d93ea15dc4bd880a8757096c3c481e287470e8c1d58a02948b27cc18e803f05ed0b3616382cd02fd290e4fb808f09d60d6a3a5cbb50c9e2eca130c9f71ae60494130457d93e21c744f8857d0efe2a8c3a54a3f93e205d412a823484ff08341d0827f0f16122251ec3190636280a51cc8d311490d6614883590122169a51bc8ad113528d604481ef039128c638b81a9145b095411b4a2b9a6e27d46ac8d5b14531cbc69f8a259a3e34a250ecd551aae1cbc68f882291971ccc71089df119621744258a1b8a7e215c2948a1c931f1f6c3f0818282bf255c4c74145828a057c48949b18816236c184400b8742303c50d800a87432f5c0a68bd8841b27bc1068565074126be4d789b113ed28866e383eb1b89287674882ac9437093c11045bd8be216f43e04a198982128a50ac04d005200d21f1c3e307da280a509c7b107b21472508c9c313351e8e3d18a0f8f66203a099c133122528361ec83d0941717c42fa81829413060c3468448940f2a2c30b4a018c96193450249ff93ee0a444fec5ab0b4d15b64f681870ada1742025c029009600d24fdc5bd0a1d27ae3b4856309bd27a64ab84fc918b0a1446249e793ea25cc2bb880a91931cdc09a87d0918b0a8413e43eb918a23241f589f2918b23144fb46f58e021a1437a41338266242a192c325030927962528a02932727c412a899293c71c040c349e18e061bda4efce331c6a11c47098e1a93bb1e9440749db8f1630ea4ecc4b109ca201a130cd7b03fb363c6d240fb83fa03ec13049d79aaa152e6948d3e811727dc045839d0a9527566cd83af1b39274e4c08444824f1a1448981270df5274614a830093430c3c34789a08e1730c43858c32939f315c62f4671876219c225ccd9b097236724e5c957127d26f63d3880e93730b5c168817e936f06940d3817e936b06840d1817e936333941498ce6935f33941488ce6930311ac4c046718ce219ba4d1c68f12da0c3c4d0c1050df526762bb89ec932f19bc0c149959b2636a24c9c175045902b60568a02932325344aa8a04931f0ec449f49879c3e38ca157c2af03092616426884b0a7e215c14a85290601260e4b887c8930311a4501497f84be280a4a0c9570d4625b44a0497d8d3a1a840c1497998be31ca4bbc9570e6e2ac43e6455d8aba060a2b0c5a30f8104262b087370212174a2dfc5bf0f8125d625b84a292df23042b189598b561da430a40d18ec22562066c0cd01a205fa147c291051e27da4b3c1e11486078a4b2c1831252095a4a5c94b128d256e3ae89598d3e1d524a9c725123a2464293494f82f605f413947518f522a8c3a846458b72191c32249438ab6095a499c1ed02a2239a494c6b50d62060a491c0a90c7524864b387070ded247e12a82388c1f202c3f7812f0c1d247635586a70305246e1f987070e0615a248cc55d04ad245e20e841b02fd23561a780cd11a924361798a5d05ed23e60f7809f03c123de2d486470c3123d62fb88b10b52191c3b0861891e71ab43aa48f1848e280a0cac4f90f8d06460c88195082d23be11f80d3033208e2476c91d123e061a2cdc5b50b3523ae0ba89ef03aa15ea474c25b04aa1d42473c1e5145e079a3d5c6ad12a2252216ec2cb01a20b722d0c7ab0b411db620f876c8eeb1dd43ac874e8503) (ReplayFast.packedGroup 6 0x28cc4c9482f9a9620bc6a64b8d807632225c5c9e304252e1e7178e310b2637fc41e4ad79c4e38a44988ad683a7352c6a681d306492e163ac87631409256e38b895a970707b40e34b81838e070c3b880910c2901be0378444932f15c4599469d8192035c34e86750d12265a5bfc1f103d6280a5bac7f916e92df63f388ad0a391c6638c871b03052dee6a585af1a992de6346866e96ef1f9c51b4a118e2628425bac5f516b1285e4b6848512890b9e50b82e705e92dce4fc88130f8d23de27787ca90d3239c0f685988caf21a453f88f6832f065c4fc46518ca2195c08c488b995a1dc46554221911608845258c288443088461f4a4b986230cc5258c2096e3358c6b08347107e27da56bce2715ae38a25b7c5e512852a9634f82489393096c0cc82388be727cc255828305e101962f785f30305016e0c28597011a015602d806500aa02fa4a3c947154a24f24cec9f307ae0a3412949099212384a25fc25b133a1bda0ebc9f103ae12fa407c9c90f911e9e3d38201101d22662fd80471131247e0cc891e91e71dfc2ed88f296db176c3aa4b6b9b4a369c3948d8710552da64b984fc96cf27c411f85b3045d29c6409840b14e2228a37fc96d13c61a8c37f4b6592da13fa5b1c059136119ee4f787010cf61b4a2bcc57913d92d86048861c96bf1a3c4b6890a90270d1c41d89f681ab03544094b5d87b6280a5adc9f1047e034c1174b338f120c3a513c117166521a62d486470c3507260e38a270391065e41d88688327064c0cb841696b3211c46b889890270ec4409436393ee0d8c513836496af102c5814b558fee1fe428c4a5592da13f2434c9a914592196434886518fe320463b8a5518d52cde1a383410f212c36456883b1149045e30b81170c292abe4bd8534945b27e43e18aaf0f8922264f88175145905660a481588bc327b45ce879f01f50de61bc85e085c70de444442a5854a0b8a445c221188117862f0888a95ff178470646838a5a36846dd433d86aa26bc10683a10d050cb619689af067a34ca57ac32d1a5d2a0e1968d2c8a5b14b454143579b7e0d5a566c0e3166d177e2ef89ec8bf717ec4f647718ee227ba2fcc5f913d92a2e06a80c70ff22c32147c0db0b762a2c147880e93d325b44f44a9b8f2e05fc3b68afe94f7176c53d4a598a2a08fc0698175123d26f61fe840b16a627b2462c2d1069223124b8c0e5159923664fb84eb11b1148e4b885228fb71f6c52c47758fca26f231ec4ab093e27bc356863c8e231dd44f845c3868a029404385c28547106c15188e08bb31fac2ec442381b61c42164c2c908462a6a424c57115e916fe42485be95af120456b4b01883e0d0c142865c93b72c044f841a7834e038c1a785ca93b30f9c4ec490d88360d3415186408ea31d444f84839921a27ca2d0c8390b411e864ed85c190be1e8225dc5a50b8212ea5a9c8b10bba227a5a8c01d002e105a5a7c7f90fee060a5a6c9c10f892d2e38b87c2969312dc2628b3a968f01641844b45935227e25a1c5e90efa1c740684b419b7a0d5a59fc5770de504864b68120967b016401a4b3b848208ec5014b3993e6255c2b187d0966f03940bf4b358ac615941784b339192061a598c83713f117662b885d8965f04cc0c34b2d947a0be24d1c7b71346061a504c0e30fa91c4606b80c90e222822443c88711112cae3f389f280af22c444f405580aa015c0e24b2992d61eaa593cda5155b2a0c6dc852c95271d84556470d85862a4c3864b258c9e27b2032c05f00ce071202dc05b00ca0712591c61914fe186a4f1c70513c52c863bf875486b71ec445888b713ee0d6c14689f2963f1d2c4f64b1d8fe2236c44c49b393661f3a556c7bf155a1d3219cc7f111450ca66a68d4b06520ce458dc9f50dd227ca536cd4b14da3532419c83306a900de3f480369633164c70d8b179bfe381a3f7c9f511b615dc3f7463b93da236c31d4b1591b62c4e45888a4952327c43d48a910ea52c46359896d12892c3e3fb88988bdb17b45ba80fb17392c364b6820b12792c2e4f785630ee21b3202ec1c100ba071a515cc731911199e3338a2a9613236c4f64acd8bda2b32549c8ad13e5228e4518a93113127f64d689fc8a471e3c291459783da165a350c17d001a0b3c01e86a0960f27cc2558289059e00f41784b0589d60a2c33949e589522792581c9f5058609b2580c235146608b20d4c1a90f8d29864fa829b14c202e22c1c58313d92bfe14f834311c12bf64e0859c946f20ec51b46a182fe16cc01a45758aea1a8457dc55904ad2be645b85630c2d2bde41d88b111350bbe3d888b705dd2bd635088128493092411f84b5896a27c21b8ce271c5218e41b84ad195a2226252dc9f305ea296c1794af3875a122a2d6c9f3095616b256fcadf095627ca36bc7b1116e22c44f986d713ed2b5e23f8185125e2b5a578c7b1113d2bbe2f08e0a95db163444d87e90a4d2bae143818495d30be417a85650f621852573ca5b06c12b964fb828b14450e3e34887d6871b0e3c530838c944727dc1b28a2306bd2b8e145818495c3055c0ee4adf95be27ca54ec267054e243e48a8a9d121d2b7e486803f0b892b7644f82790b612b6e00183a9030916b64f982c30b5913ee4fb88ad09f52b660a481c095af000c0c34ad593e60a342e44ad3899227d2568c7f30ced2b3e2f48acd916e226a565c9f3007e)))) (q (q (ReplayFast.packedGroup 6 0x1c5c248848513ea27cc26583dd154a291436d82f1062e03f42cb8734899727bc4f68a5f13ea13244b686a30f021c8c39286570eca2d3c26549dd97ae27a2265c7811092132c3d9c7b313b92dc65b88b34982720ec13c4ab98fbe2ae2344c1f103d61a244f948f38e3a23ca520c0ef05e11a2654680a28cdf1c7c344866e947327bc2b18957024519ee4f786a312a219ea200c96d090a27e461f89c113de1a8c41b848d157628e460989f5029a29040a58655088a100445288d713d930fe4e0883713521f123b2c271030e15ac3b24a398fe228e242bce3510ad20a63da88290ff930e62e78810956f1a144988ab6986f27c4356874c8da727bc382855f0ba510064f989ef090a124449a86cd0da6159438082f508020c7c1d981ad030e04b43db87d9925e1f624ebcd3713ea27cc690872f13ad30d6458861494371a6c50d49b581ca26d251fc9f1033228fa1d4c9d5030a366c1d48d9c943b34dc4fa8d2b1a7e2872471c8e30f910c3618688a495b7366c6ce89d515b612e24fdc5a513f530c63eb81cd038d30be27c859c985b2dfc4734c2b969e309e46b88a4984b27cc5468bee9847173c30c415582aa05b260fc7f116292fe64088be506a72fec1a98618970f09cc32e4b7187ae0f0a569cb2313dd288646d8ad3024318ac2e7862d024124b6493892d140927464148186935f13b46d38aad1c0e277c50d869b0f3e2616419820d119704946b8488b9c121e7c4ef88578d36217442b853f0a5227423cfce131c362e1a399c8570a5119862628a3c8a5b20d446b8b52874313bc4d4843c86ab2dc45fc879f0a590cf65b8879f17f20cf2106cb710f3e2fe44458355135e08341d086611b6916462c888ca84ff2fe43cf827e8d2f16444c2469397f21e7c5b8888b0d2519a65b88bf90f3e222c39983a11be228844d7820d0d2e19a2343cb7117f21e7c4458686904f2dc4413426997f21e7c445826889a71e7c5fc84d290f32dc443c452f96e214ba0ecc79f03b113b65b8879f17f2222c276429797f21e7c14b48258f3e2fe4412481b8f3e2fe440d43518f3e2fe41a8451796e22fe43cf888b0a2d1bf63cf86fc950f1e7c5fc8a8685731e7c5fc82b881f71e7c07d448997f21222183cbf90f3e0c1a431cbf910c5002e5fc800b18a631a229fc5910a7d14a62c88528983b2dc46b54c1b97f2314260ccbf9189d305e5b88d6c941302640408a08982b13bc3e140a385f2094c0518596982727043e2859d09de10f2606c68d12152cb65468b2c86a70fac178414f829e1f5a058c5e90ea902b622080ad087a02c422042bb97f22dc43cf82bb104e2ff41a94a1b8b22217450d4c0b85221b6a604c8db0fe222725c2c8cf1709301e2bb89730ded207640e82a48de71a443794b9582922e52602c96d129101b603688e6953f27b446d8a9e9807029c03981849803101c15a4bff82ba239a41fc115107d2ff669a8a6d1a6d21865fc8c5110c11bae63c86ea8adf10342d789f509820b5415383fd0625064e4ab856e832306440c981de925324a43c0875497f71864540861c97f331140cf8c4694e731ac63b8a728ed7352c3b58d4c97ef1114520844097eb1a444734bf38b2e1cd25e1ce1b1b4a2f0a5f8c78113d91b6636c86df02651fce5778e1e8fdb1fb43f9818297df2f941784111822227e25f6c41706bd2fae500876715f104761f4811c97d3208434c411182221f125f3c9f3030a00fc2d640298052296a5f2c56513dd01fe052834500fd2f8e1618a3d140612dc1894a2f80d601cc47342fb851a0be208ec03f05f5044608889ef145e04744b68132945f011c5a7884913d915d62f387f30ae9243e415883287231ed41e2413d872228bc1c9412f825e04f44874be198ae00ec62f8a2a97bf04c409f890e97bb243c09e87fc96bb0fa45ae4bdb93e21454519498391ba260a0a1c14902852e364fa84c905aa0c220f3c59703cd0ac6158879f8f3e27b209ccc6118e62e32096c12d0272243a100c2010a392f665418d4297af1f943f5818297ab05fc052838883f30ecc0fc8a3c85630ac407d874b173d2f4e56683fd174d2f4612d874304612ade4888ab712252f3e148828d13f92f36019802d05e92d764fb828d148511b6144846d14821112546c3d316b921fe1d4887f151911660c2828b08b1250e2f3894295c72b8c20b81850b6e0af2304cd4b0c1235325e5c5fb116e22945844bc9854a322464f4bc7868605fa5e2c973128e27ba5e1caad1c0d2f065058b1c94df0e24537838a976f2edc3e34bbf84c22ab24fec9fd13ed017e1ae805f06c914b6445852d074226bc10686611b750a9644582a4867b222c19e469991161a62159c88b056521b6445886c84bb222c12e42bb91160aea412c88b10490d4e4458352977b270c5af4bbb93ee02444d685a697730efc1e48388976f2aac3e24b158bba2c525d8c5dd116e2292546ca8d03092ebe3d887f10a052eb63b684ab09452eae4f88255045920fe4fa88db0c1d0d1e1a3883f13ed2ea60ae846691cb013c028838885b709cc0bf82db11c92e9e1eb834107a12e9602381ab15352e8e46085630c29199e6a2866697430d041a3827888a327e441d8450973727e442387c69733052c2378442972f1ca46c349cf991a1bac39589ce972b13ac0e04b938f620f741f4889b172320ec4fb4b8f8ae22dba519c9f1147e) (q (ReplayFast.packedGroup 6 0xe966cd8d9d074a0eb4501474584161d12624cca3056521fe0468776875f0ebc43f4c3b987630625eac27317a9311e18b8aa0988b027c0f44c439aaa307261fc9f9135a1c6c3e14c2581120eca609c5fb16ed301e4fc89c30a3217f2198c33116fd3016373848897bb35ec6c74bc5862e0af242bc8571c512e1e38e8a9096e312246304b6b813e259a5a5c267121523fe47f88fd0b4d2cbe3c08b3e965b122440c4ae98a4a2042562c06b03c12ae66cd8d9d13aa21fa557c7410a5119960528664910b34ac69f487f910a21fa317c20b0c5d1bce37981e0954b20645f44a7f9a7e363c529cd55148330746bd4a1d943a30724cdc569133526864d0888a944327d414c83170621284664f82a493d302040c249af93f2270c5aa85fc9347127c4a2498793f21c642284099810202643ea4905920a27e2490c7f1178924162928a01133e1f12030c57900c109f614f827c91e327cc1608b2c91970eec17848b993ae3072445c127165d218605485828d2f0b8c1ab889515de261c34b485788fe12040c24245848a23c2413cd7d1b1e2dac4658da4904b01940c1857304ad208e3568ab88f5f26b450847a1915a1f9c45246f7904a0aec41386d98e5e347a33dc3df100d197641188268c6f034c2fd8b1d13d918d64e689a316bd189e3d789048bc327e44d68b4a8a371f9c4a4449189c228f2242c0ed01d60bc203ac22d00ea08ba1c7c7f1129102b605685dd13d90b6e2d589ad078502b645880ac852f27c435687170e9904467098e090f3e386c42b40f392661662070c9bb0f8902b64f780ad0ec227c40cc89f90222304c69b89ef015a1d8464b8c0f049e08844308c1b0ed2315c631886504ba2ddc690887113ea27cc397887709923084614878b1876306462f86eb19460acc5418d431ab2305c43c8493091e123424884851432384c57b893b1b6227c43b8896d046a03cc12d89ed173a2e2432b82710e9614b461f876506a20c1c6c38c6b01c2322c01d84b90232327c14b82bb09da21ec1528833143a30746c08d7d1b26363c6d48da516822ab41bc8aff112a387c733888a822327e441d8110856f15dc55741cd8d2213fa088c0ad022227bc3b0819913e104464f781cd0d460444056876113e21dbc53f877113f21234249848f12da08d41178b5b04b627b407180e50cae0e3c2bb8c07124213fc4f186910b960b6c56682730002197415b87b50c6e169431a8b230a3614945ee438f81ca123424289f50f860e840a485e0839b13244fa8c1f13d904464f780ad0ec227c43b889f9091a124c247896d033e08d41178b5b13da096c07180e50cae07344218841158a26341d882550222130416d838f13e907364f6862713de02b43b089f1033e123c2498771046a08bc072876916b6038c24681cc8c4f307c4fa438f835618da088c1110ec907361c780910e6a07342e585e0871f25b44f789f9015a1d844f8819f091e124c3b8823513da195c12a86a304b61234248848514321d943b78b230c9a0e3c4c483a1025a2f7c0a48a9b10090e3e249848f091a12442428a190d46067c4b68111078626ec4df8a9b0a8a05241c745e1970e2b322e5c1490fad0e3e1c786fa89972d3c57b44018ab2295a056c9f9107602b21c9c6d913c502b60568c1f13d902b64fc883b12da27bc4fc86a313da14f44fa84c90926123c2468491090a28640cc8c0f049e08844308c1b0bc21e8460c8c6510ca1e2c61086e709123184375886d1a6e1d2c5ce80ad1b622ddc28e852d13e6348449a87f90fee227c6c3872f10e221dc08d8c9719460acc5418d431ab2305c43c80f31712195c61f8c6b007604e440d8c9f10420a9434c89d7104630744138d811afa364c6c7888310622d041bc839313da046c64b871918ae27bc35186d31c2627b43a58b9d0f16303c5c4865709da04646d38895155a2bfc70f84010cf612e44198e67111510066ff8e67135d0e4e60a88b9087a05341fb86cd169e15942d286350c4e0d4a079c23f045e03cc520411b8a4e297a056c9ed13ea132c4f7896d157625b44f789f90926123c2468491090a2d6c26289750a7a310c242848d091e124c24889f914322d6c4f7865713e602b44f786a312a226a433d8a53180a061c47687f90fee27a2056cbf7098a25d4264853d0d4625b43448401015a1fdc27e88a50dee02442d5873504762dc440887b3144102b62648493091e12342488485143210044ba84c517ee1a244f789f90a7a2a945ad86a312da02b404885ab0e6a08ec2e583fd0926123c2468491090a2864262897513de1a8c4b689350ff22d3c08d868b15d21b344978133166a309448884f9076a02cc133839295d327bc2d48b8a8b9713f4424894d12aa060c08d868b0caa09ec59a86c707762f4437d40ad93e62d6c30a8ae90ab22cd42b280ab05fa0c140c183b507760f6c01a827d035608bc0bf823b0b9606d40564c4391722fdc5528c15087a1f0c2eb87c7029a26941fb8b4f09fa22944a688cf0a4a15a4408800716e131062af8649102130fe4e187890d1e04cc3b24b7187fa2cd42b28c25076a0bd427880b305fa0e4a37bc61517f21b1c316862b0ded2a964f98b5b031a169430a8ae9166a159405582fd060a0ed41dd83db006a09f4117817f0476052405649e98f5e241408d8b710c29132e4f689f913de297c392872313ba27e44f789ed14be) (ReplayFast.packedGroup 6 0xc5c2e6495f8a5e21ea461c95f118525fe2d28b22917f0c5c2cb44a7894e0c6c36d41f9862e0c740fc476386360cc2193c597064e2dfa368c763117d07ee126897e83f307ec0fc45cd85320c4a084c10913e5171e18f81b2823f047c36843838122141a091c5db0ec2048c1c14401947a171c17c43838ec230e204bc9f9012e1fec16a82c313e620ec5674097812e27b218ac9f90e2e1142066c40112b1025e3ca809713f2033441d85e1062a0e0c214842b05121e64170438393f2033463842e184aa066449984c918de0b842cc818506360c6427a84f11676017218ac9f9019a20ec5be89f2819b1e5404b807b13f20a442648421085210ac066883b09220c54144853d02ea095428a8199159a08e4499823b0482307c1708c6f0b3213d42788a3c862b176c3b089f315f21f9c4f98563116227e441d8bb10fa223744b0895d12090b862648c6f14c2165c0c28059038602043b641718b2e070a066c097085610a421083fd00f627e4264894311aa03343b6817100b2285418a859710761244259819f0bee1e043a841ff969e1eaa0bcc4f51801025e4f68c850bee27e441d84c919361d845a98799012e31bc2cb817900b2050c14186ad02fe17340c680a503fe1c8c26541ff8eaa1dfc0ca896682f3132464d89f9190a20ec3cc8c6f16a6025c2fb8af7137a29841848b0305c2099c3568c8b02f21c8c39284ca82f3132435687610bee05e43a98755044a1dfc1c181fe892327e438b89ad0f850e0e49984f90b3109162cb8933030a166404484f509e2091439a42518bee096c13282510e9e1dc41c184e709210e0e2fb84c918ce01546378a9704f21f741c140558b2e01540c24c9b93f2321441d8b7d13e532164f684c9190a2974647853c975313dc5d44c8593f2326c39287230522321264dc6ad13f20a442648c9b0f8626944cf8ca1191e250c24f8a5d0bfa27cc3b088c10ac626fc2e98793193e1f4a650c7610ea5327e0b08a008287066c0a14ba9854e2ea264ec17f0b9a050a64dc83b13f10b7646a82dd02fd1d363b0874c96db1d845b64c998fda2c52649c4b3038602445d14c8f82ea323a648c5db0ea623ac647c51509451d36149874c9917096c12a890a990f07b40f78be6917f22fc6434c8985ee1f6c2934afd93f220dc57e4c87934a1f3a642c9f3118231a2279c4f304ca100a485c7610bb61d3a376c94d129105e62518175186d05c60bc817083ff24dc376890a83f707fc0fd818496532d3c45240558112015233ec7f116510e0e3d8867d18ce2f9a1bec38306fa0c22641c57914c10dae1b4836b0611026e0a58184812f025c04d85b09457317c5158a1098fb17043c58c3a862b025c04d831498cf07b46334c7b98de166263ac8cf0d4931c635685f70ec21e6c26587250ea531be0298c6d863a29820b8c17102fd31a64f9856312ae2f5c3e84c67829612ca16ec05905b92a561fe83d08ea71d3454a875298bb17a43a641f799120aca0b6c1f702d9316e6ac88788e572fa43958336930b13b44c246e98dd23482168c2d104f9313e4fa8d370e5e313a058c77d0d6e02c253fcd2914fd19ee273867a85530aa415640b18ebe02c262ac9ad13f10a9640e8c55054914862fb852098b336941ab4bb584c20d5a41fc9f513da1e0446d883e97672bd46a14b0987ca2dfa437c5a910dd07465da81d1176522862fd8b09114131364d489f886031a3c0994295852a0c02544c9f10e2e1d7c5444c3d8b4a169a60dc0fb0dcd2b166ac8be2908b14b45cf45538496154a34bcd95105a1a5a1c5ce091c3638d442580f505520ab4557884508e238ba053c0a70b2e2b140c240a7814e0a641c54c1998ae317c40b8c4c91e736546d4433798ae0d4401d8be886632dfc19b833083f307e40fb8a3c8f4f1f8c06d87a690db1d84479469d81b61c7c34e4159883a06840ac46a18022003c350432d90da0cb212ec25d065921c64368870982f097443842a98a7e0aa214ac53f052921e660b88789807305c6c04be3982e35fa110c22118350ace65282b297a730f460c4bcb97c627d25c7c2c117a52d5e3ee8bca92e3062c0238970960b31644fc4a599076307a411c96b10451ad635a8b8e942f17dc4ad40d5818e03524e6c8db16ad12fe12a84be851f03641474983803e006c582494383322962462c78f1305209e3f489429037127c50b47e18836231217bc7e105ed1dd6420877485470d0c1514261904e0982033c06718051a6640d869893672ab44168da48d2f36a46d28696824f2734093492d925a38a2461c8c313652a1e5438698957b023405f485790ae389a4ebc59703c9134e644881c8273275c09c43318662165a152c4d30549232e46b889e8fff1ffc55e87d290d70f3446546358c6621aa19cc8d30671049e093863491c71e3c471486f90de2012410c489102d206e40d803b104131664d287c48b0b1f9c46b8584985722c42ee8c2a8a53212c2944b5f93a220b2520c9cd0f762d7a0fec1fd06ad275e62a8c888e83275c520452981ea211429f8741055214a4156481f8f5a207c3ff4c558e5631aa60ecc1d0d31197e7138e290232120423f865e888b11fc2224c5395fe387a628cbe50c293076596882093a334844f989f51a6e1cbc32e482f9a96353441789d095671ee45264a6d983a29b45594c4f9a7e310a626c03b1911312e45687e71135))) (q (q (ReplayFast.packedGroup 6 0x1d841194a1b9c5e399c50d4aa18ee228fa157cd9d13aa0aba050c9f7050e2a84050836291b327dc14688d88d032e1c4f846718d0219c2540c08d03851f3654087cc95931fac1318b6e93fb17dc07cc8db01f10d86046839d06c1209620583fd0f2119de2ed88250ab219da412c9fd0fda213c412459182fe29e402c818e85f727cc25582fa8277399c57f8afd162e1642098c13102761ff24e5c6ad13952ac64b587f1128d2a9e4d589f882df06640b7814911bd2a9661089ef181e1e2c60245bd8e4216f2543c9f90e26270c2074a7392da2aea535c139142129964ab8b68899b024404784cc9447369c55649fd8fda2a5a201c05915350cee08b89e2805327cc1fd802902fd0cce41d89f70516100a198c1ed03de0cc4199833b0309273e41d8b52931b1ec44fb84170faa0d9433c8aea8d7f27cc18b82990d7e236c2d846bf81f222744fb87b115410c861908b7e8d7b299c35e86bf008d1e6641d8798925b27dc41d89fc86bb0d74178809118a123ae02f85c88a53384c7048e1b0f3e38d429448e98fba2c3246aca650615234622d827c919725b44a24201969e080242cc17f08b6207653c8b3c8fab27dc573835e8f4f317c5398c79139d1e563f38aa683bb1a4434781dc8f0f16ac45886188eff1774465426d8af215dc1364155830a165c0aa43078b76209209cc2b110be30a461d8c61060e04e412242a586a20a923a9cc6b150d1c464968e268dc71db464e469793ea0c2c53583108cf727e402387c28c532f8c43e86968c27021c3ea459d8f1627ba2c2c9f90e3a2ac22a6c9f307ae2aa2279c71d0f8d0d1e1a383410a3911760a6845c89d327e442385d6891322dc423858488df27e44e08b9a8807204c1cc8a2287432b244f942e193e22b344db8baa85bb14342898a0284a3315c635803b15490916158885f185230ec37384891832315c1a8803b1039025e04b82c313e60b543fd85e9146e27e204bc9f9012e20ec24841619182158c3094097812e27b20a2c14b08de10fa04bc6ad028a17dc4fc883b0992025c3bf8af711621e644de8c8b02c227cc12881990fee1d8c3fc824484a327e40a28c70848b149c0ca41618a9a1d842fb8af915da18b45b64097828a27e441d809702c227cc25584a70db61e54128819f02c227cc04b84ab0db60c7418b8795094e0c641228c5c84a30c7418c831704a209160cc825504890946128824482c305142fb89f91076312a0a2c9ed0d5a0ff44fc83a10e4a1c8c0cf81450f2a0b740b089f3012e32a43b08a750992322c49982e109f226fc4dd84030ec61b8c408864b0c9a1e9a170c4e913f20e8439287231932051424d849709d21f14277879519160ff41d0819f02c227cc210841f099217343b184f109ea13cc56682e1123e090411d81b5147a069c2ce8a6089e70e844fc84e90f8a267c4d287250e461d84654874f0e221e1c5a788b11652233c27945c789c2122a2cec0590ed913ce5028991193513a641d89f88743058465486ad13f217f41fe879509f21d8447489f309921d4c0cc87631076307a0b0c16105ba1d846548563102227e4460867b107618a20b0c6ad05ba27e40a285fd0ec232a42b188110842107c5d1883b0f862694292895d182a23ac04887530332069c566845d02461db40a68005142a165c649414585ba32a43b089f9012e13243ca83fd02c2067c391872509e627cc25586ad191e1c4464587bf12661e1c0a284f91376100c37188110c9a1e9c3b14145812e32a416e876109e627cc25587950992323c4fc86ad0f7e05840cf8c8b0e221c94391883b0b3a2fdc274879513e61e1c4fc86ad19160ff43b08b050f8a267c1d0814d0b8e1734637859711ce1a445a788b1114a233c4c88a05028a084a40ac69112211e9e4c885bb12d625223b1c9330b9a31ea371c9f30aca2cd417a83db07661d8c5b545c793f2267c4f985bb12d625244a68991120a22f4468861717f2159442985c705e913ce4fc816105ba32a43b085631182204433d8161012e32a416e81430ec22e8c2b1881109e618a2344c037176119ee4c487250e461d843568957102a2f5c4a489630a4918a64fc87250e461ab44ab8b0517ae1f144a4899f12c625a450044f3960602444fc87250e461d844208a57123a062c0bf81a70f7e18a43f5895282c31d8426484f313f2132465482dd0ec217f45d185631182255c40886d10a4a20ec3e188590d5a324425585d302c21f4a279c9f309561ab464844e993e612ac279815d08d2113c34481e485bb1b8c20f842105ba1b8c4fc84e907fa23543b6818b00b21e9c4c68527191219ec5c647a79952250c3c0875085bb0b744f944e98dc610844fc85fd11aa1db40c584e88dc7025c0a186e313e62c0c16e46e39286050c65489f9012e1ab458183fd11aa05fc0c5805910462e3413387750a4e1b8a33dc2670f4d187e2d4861e80ab319c02a45098f020342123c4a90a12091c33d4c9f8296327c21d4ca98bee27b2653c5630ba513a629380010e46295c644877504ce0ff446a84e9171932960a484b2864b0cbc1924ca393a220aa613c835184d328670f811080df01bc21e4c9f80e201ac0c740b5885e02d42594c5d8ec23172612c9f30db607e425987350296309264dc9631291321618b8a6089d301640bf44ad89d212b23bfc77f0e3a2db261cc5270f852c0e1a682d08b9b) (ReplayFast.packedGroup 6 0x27e20a7c147029d095e3fc825682b705240ad4a6584ce0a9c5de4445851611122bdc9f10d5a15ea083c1150c7e041c0c34a3593ee13bc1468a98943f0ee43d8851c94232d744fb499b850609f24ccc9ed0bee236c08a496f829a135a0b0c96f0ed216ac5478160930f13bc27589f710761f0a2b5c56b0e0a0fca4b2c7e712c917b6067803d0bd92596356893e92c32c746258d371a422f624a5c71d1641249e423882892171fdc3fc8986920b1a8c403c96d1289155e351896d1289090e1218806855f155c00182ae91d32a8c5f648d18596323a465c26709a9079612d878903c9230e4b6827091270f5c578486f92d624f2420c9f706820d82414c9c106222aac3e3481d813e2af2404c5fb0e9208da400c19918cd1f6e35188ca8f9b194438840bf964a02fa3e0c7ad10111d8e27b8bd48e9b15dc4bd844a8e2b236c474470f93e60b2c4ce46d193e61f34400454d93e60b2c2a646c797ca187223cc1f108f106560ca804713f11b161ff82b488f311e424545b5809605fa2cfc59f0b6a1f02361c01f002e0664302467185622a92333c199047e28d2319c4eb150109fe13f89ee8c532e6452e81448ae3060c2b889648c4727cc1618bee8acf0884607824e87e327dc45983f0808327cc2b380408c2b1d8c4fa4401858610020b1ca5102c50a963ef8a64848b0a941224123824627ba183c8351855098e13183068573035c3384139857204e22f6c011103917ae15c8a6a802b00544684109821227ba2e6c74d13e116fe38b8a7a885b1d84550436186c227da05ac42d016916f62678ba88acb17344fa44a78586129a2b0c5db0a11150e62e89f08a53242c4f8450f98de27d2279c86f13ed02c638780b0895b20a44fa438b871614a2212c99913f10f3e42885bc8783258436841438842050a1ddc76f11850e3642087da855f0abc6cd438998fa27ba1b1c08d0fa90c465a689f885a31a440c086f8852727dc143839906c509464288560826f23744b481368427258c4a541d98d82266a0dfc1bf05aa27d416589f312e62aec4f741bf837e07644f942058d861be20ecc2c1124227d20dfc7fb0bd6255c4f74033862600cc18441a9801227ba0abc9f9138619b2057c4ab04a5028612084ac80f713cc4fc400993f2224c05087c507961f9c4f987f113ea00240d480a1111e01ec3fc87f713da25b42fd80af01a60394591864d0c962b344db89bf1376264403e815703aa06fa0abc5cb0d22055c35185450a9106fe0bd894483530a0c1684163840a085461840a19126223c03d87f90fee00244f6896d0fe227d43f389f307960f3c1e087fb0bf6028427c898902c606a42fd829283532c8c057864d0c9603945648acd136e06ac5a7850f0b7e02a4312862307120e344df8311132213fc35186331236251410a824b04b206fc4d284a5084902862778893111e01ec3fc87f7001227b44b687f113ea1f9c4f9889107960f3c1dd87fb0bf602bc06980e303522c8c32681d9015e034c2778951154e313405086a3128907660ec8935127612ac10984ef13e62f3c62a88ea842702844d2899f04260a0c5668a77029228643eb852308861a441288a008427267c4d284ef087a053410985230a8907662fd80d31646192c32684ef13e60f2c1dd8543133e1a8c29181d88a8727dc3a8828d011a1a8c4d185c8884b077c4fb4251924e244a0ecc991128902864fb89f30ea2023414684ab05f602844ce835d0766165c3b881658296071a057c9f10f361ab4293874c80131fdc3fc89f90a860394071891712da034c4f6888f00f617ec5ce80e301ca17b44fc8893079e0eec00480d313da17ec591864b0c9a038c07289bf137626443b686a3128900263b68b230f8a13bc7098b8910be1d2c0ec822100161fc44fa87e713e61cbc69b8d210fee1fe43fd8e3b0cce25444a68dff0f8e067c5aa87190a4e31ac62b8c970076318c4338c77182e323443b8c491506350c6ac887902ca31ac73389511bfe25544a6849f0c8e192408c874b13ea27cc2b286c7166a165438a82f31866303c148842b084a27dc6b88805063a0c6c18c8c3b04fe24142cb8be104a200240e38a1113a2287459d8d7d15e618a40578d9a82cb18543628c33181e30ec13f811302c9199e35189448a8727c42938a1e85670c7441c41659cce2c8c324864702321fc43f38d210fee1fe43e387c516aa1c642938c19192e0acc1288a111506274450e8d291afa199c43c8165134a27dc6b981250c5105967338a01120a05946b9854295c325b44a2407b93f201ec50f810d13e21c8c5a74ac9853e190250fc9f10d3e3172430c3b304f51f3e61c89f886230dcc1ba87c713860954570427b93ea0c4450f831280f702441e583bb00f61d443f389f280f7169403d87f113ea0f2c3f38b4f13e606ac566828305a101ee07180e50eda01ea03ec76f0f9d01ee56487f101a60f2c1e083bb0bf62bac2d28b4f03562b3403e85a5169e27d44f680911122223c449886113f201ec3f389f30ff6269420d8b1112da066424f894d05f2094c59a83170b2e1cd43b88c4104f521863e284f913f227b458889bf138225344aa890510c20e22575c7e713e602441e583bb0ea12b262d18b4f08ae27e23a8c9f7051a14ea2a1cd9d0c510a4e06989f117e21d42105c9ef13e21d842b1895704161c8c29382931592150c3a74ae78ee2)) (q (ReplayFast.packedGroup 6 0x202c43b86d915051fa6191832084d727d41fe826a8d6b1fa435a42d393ea0a7c16983088dbb1b744f84a27871203ec5ce491d98421e2c48e49bb8ed21d8462b8c9713471e9c624433b8676174a4bfc8db14f925c645b85808cd7270c38984230cd5167e428859e81a31eac56180d090eb005c00f805a8d67149c2b04363882e0d8c0c246718ce2206228dc6b30a3521ce35689ee901721cc43a8bfd1a851b9e4fa88db0f721fb4405464585621b9a307c9f50aee1e2446d87f10c8a183a40fc81f13e525964b686b713451b7635b86dc906b20d45894929956627d248ecc29187522fe45885e312fd22be5a78222861f13fc1878bf48a8f1dec2a3474789d6319a143c9f5003e00843a3401b8042006c14346f392ce1bca2c5c5cf0b152186125825914050e3e4b5838e8b8f03045bf85c6907f066411f8232815f02bc4f9446d88da165a084c9f30fce27bc4f989570211054616181508b1f1c142c7482998ee3232413c957194d04264f988b70ac628e40848a26903725cc59f47dd87f20e5c09e43cb87fa0f2c09e475187fa15923a3c3fd07091d0e3fc867a8e4f310447a8186879f168c1e746cd824a27da02bc83b00ad0a1e20b82871789199e41d86668d8f101c50146679162227a31ec8490aa117e614f82808ab720a44fc4521903602e20ffc96d03fd11be4fc872308dd08ae4fc872509d101766278d7a80a30c5c18e805a8093389c56b842700b90056115873f0e8e17e400a818d01960144071804913da27e4391863d116e1c9c01b8047113a209c2ad85208c7b27cc0c684cb169e1d441f589ef0a3a227402380d50ab214863158616802b005429080e50eda08ac4fc87250e462d3c1114521845627e43928723002a17e45a7863d09321db40c5802512e2011c265889b0a4227da31ec22b13f21c943918b4f044514863d88aa888c3052c5c1445d808e2d5a1e6c5630ec20f04574438593ea0b04430422b845627b21b0c7f110dd098e3568b6c845715844f7422793ee105c3ea42238d6e00ae4b6893c802b27b401589f3002a1fec11182c313de25b44a3422393ea27e401589f3002a1fec2fc83cd11b627f454b889d10261ec4111822707f601243a842278d7a21ba111c9f511b600543fd83cd13f22a5c42789f513de06ac53e891d0ced086e4fa8577107d00ae00a83cd0055083e460846082df13bc3e1402b805627d41c289ec80571adc4f680150ff617e43ab821b13ee27e4015821b13ee00543ab82d30446083c2d9822713f21c5c2fc89ef0eba297a015c8b7159e16042c6802b0e2e1d7c494402b844627e400a82d302de00ac2fc820f045622dc0d58b95008e0244413862b15a508ae0bf804908b9089e0478b94843700543fd85f9146e27e20b7c0150ff617e445b889c82cb255c4b24015802a27b20a8c4ab143103be24f84ab128900564fc80ef13ea005441189ee802b03bc4fa87f1002a27dc4f9828d01de27d4113822302a20f5c31e899d05e22f940b781650e46098c2758001159a053c36741658bf205920b7c5f90e4a05962908a5e82a327d453389f313ee0a345d7863d10261af44b5894909d60d842e4895113dd01b60a8806c81df1adc2df816f002a27dc111820f13de03bc266845c81df27bc3b084eb0456088c10d85f9041e27cc14689d902ca27cc14684eb0446083c1f480ef148a200441c831700b505960b280910e6a070455184e303de07ac0a683b30a02127c25786cd17ca20e41f08a03103605e20b2c76116460fac0b2445d89d611740e045218ec227ba0b2c4eb17f61b1c41c8317063a165c0b2805a8a1312ac26484a28a0f211c3bf450185f20fac28043538d8e0d4a280c2f517ca1b6c30b4257913a227c4288b4e82df27bc0b7820f0bf2088c00a89f7093e255c4a8856113e60a3435687170e4a1c8c275860117ee052c280873503de028c1d983eb07ae0bd45f28b4f11362274023862b04ad14064f98091011e02342e483b307d60bd45f2850689230a3436541c7850a2c0a0b7c9ef038e1c943918b4f02dd071e4f787610bf2297a0b7c6ad12da2522074c7dd0a0101e625580ad094501de4de8614802b27bc4f689f9002a22c411382230bf2195c03c86ad0bf201dc0d4876113f220ec3c0827510921ecc293407980ee039407181a902de17e44fc80e913ea01dc0d483cb00f105be3c0869f0a1221244f18527000205fc2e5869112da1bea074c83b11621e640d4852080f3025c0b78acd1396266c4f9407793f22bdc3fc87f70aa1005600a883b13f101a60478b951535005600a85f901a6312c4f989ef0d5a12ac24f8806802b005406989f9182620ec4f68a8113ea083c11180cf019629ac2488069044e27b411189ef0292172c0a788df0d5a199c34883b30db61e044b6828916ca1bec0c285790e1200fc03b80e9107101a60bf8079090a1b6c39a831d117d005606989f913da2a044fa820f044629ac2fc81c7002a03b45c987f90fee149c4cd85b3130e2b6200ac2270446033c06980cb13da29ac0e389f9182620ec54089f50bf201a40a4817f05060052034c9ef00d21ab42778137130e10943a187250e462b044dd8b4f119e1474457899b0b66172c46f869112da151437d41c793f220ec2484069844e088c10781c1038e017424280eb050620e42d983b300d2172a540c7f113f929ae2fc89f316ee) (ReplayFast.packedGroup 6 0xdc4fb81a9152a09cc0c5809113f220ec20c856f0e7e149c0b18727079a045428a841f08422b3416a8a9504e600f453989f2822b00d42bc83f313c2045438388dd07a227dc1e0875b09f50f46400842905e10f2e09485ce835306ec18a81d681ff066404883eb01fe27b420f8421159a1774591803713ee195c0d489f9107610644b681b713da02441f580ff05aa107c2108acd0bba2c8c326864b0c9200dc4fb86570352095412d89f9107610643b88203035e137c4b68be5079627dc01a85790dea061c1e18129134a1a8c48d43cb8eda02941e586a30ec906de326864b04aa0964125825b07d627dc28a83d10d7629dc3b2818d014a0f0c3088129079626944df81f10a4a14e448d81b7122218ac546868b0d1227ca1e8c1d70ac2058c1e643cb93ee0f0c3088129134a13e44e189bf0a7220540f042fd8d3e0b544b689ed13f200dc4fb883b07fa12dc4ab882312922a0c4ee87e50eba17bc08d41a981fe107c2108acd13da0fac4fc803713ee145420c85dd0cae069424d822c834b02444fb883b012e15840b1896d0799058e1e1898902532f7c0968804806f00dc580851508422e3c53989f2806f145416a8b01006e199453b84eb13460ff44b68129002a2b340a48163136a1dc407386a30352042427e8951123104a65d38ac713e500de4d18341160227e428a83fd05aa1da40d2841908422b345c783d113e60fac2b186d50eda062c4f685dd0f962be42d189f30ac6105422b896d008e00dc0c187a30b9e1a143d6895d124a1f440948910834b1f4c4958b010a2a0ff416a8ba7171e0f5c14680e501c605ec0d2814f175a29cc05782fb1052105c17e83ca9257255c4f947d38a2a0ff416a87d3174e06a44b684fc8fa729cc4f947ad8d0a149448981131256280236ac1a70122137c4f645d385aa1324647433b83321ae43b889f30ac61a8c2c3823101ce0cea2b7c9ef095629cc4f943cd8f021a7c3b2412393ee16a44f789f30ac6176c34f82710246174c3d687070fa60f342b7812e8b9b096c3c0822c8967096c3b241cb8332165c11f84b31776072a2d8c4ab0b9a1b544fa82a7006616c41fe89cf13d9173600c801713ea0b0c1d982a7006629841fe85cd17992b4e0be8a14959327d418c83f90625173629989ec81af035c06c87250b990cc656f833113e511b60f785b708d926d64f886b9136a08c2525c41917ed0ac61588c3b17a6292c32248ed94f208fc48f4627830e23b43134abd807e20e2400caab047e27cc1218801184a0ecc1448839007e015255dc95712092ace5f4859d165929164e18a449547208401d8bc893d727b45ce874b0df922a660780da8f970f641f589ea8d83233c45488a48ad31b042b487ca950727d414c8aa28ea327d4160875088731b6c21b843903810cae190832b0b2d0c9e62486d886430c841934a818eb6278a52ec6451659280e4f98563116e1cda22fca0316fe117a21fc44314ba10fa53ecc6b007631cc0fb475d847e06643ae873f02de015210dc9ed0bee086a06dc0db18762f4c5258c1a90c715cc6148bd3123a304460d425d90c60972068c5e901a129ee6ad8be294cf356c60148799ab621e251ccd591805202e57a880a946b2bd46a248e99506202a2b3c56718c5002e2b3800a84430884631485f8442319240bc221001509fe13f8816903309fc40c45c184fe3182158c2b10b8103ee158885e81b703ec2e040c98192036c06b896d0c5d171e47489f6880310044f940bb8176171a307c5dd0c1d289e28a894f15290d8e1b189f68e4f17dc39349fb8d4e2a02373ca6713f115c606d86e68a130b0c284424580ca15c209cc1390489228656688a088971adc22549a385aa28e23d7c83b0f5d266e53e89f0907f20fc4f84875803a21d22cfc5f10b3d083e10789f2924f26b451a415b8336056a433cc4713e5202615f899a88f3138423c45ed833e2022162c2c50bd920a649389f88573036c15c47ff8e3e2de214bc29713e11fd65db89f88c7f15e412d863e8fdf210c4fd401b8532006a03ec955117601f2253c4a713e5086e10d89ec8efb27d44b987ee84bb21944d1825c8e571a8c33bc9570fce24fa2fcc5610d3e236c54087250ced03563fa80d48ae703ec42f40d58ae603521c4cc6b007620a2058c5f9181e093c1108389181e093c110800b0162315c631886510e21e9c513438998d61cac01d8871191a31dc6318c6518ae0e2407d8b9f13f21c5c53d40b1816217e23a6c2890db517e6607824f0442325c60b85f9071203ec5ce472b98d6002c01d88668df708842fcc00b18ca21921a1c3430bf11ac65a789488d031ac43c0874c8a47148c500435186a21caa14bc75d052d112e3be8680820b112c34586fb020a222a0e7c68b039d1d4e0d688568e571cac3a9473b8ffe27ca349c94d0e750e664fb839915c9131e34386931c610ad626382b4852727dc1a082929557007c00b823f0b2e02240cc87348e931d245764aa793e2176c2be4a6d989e29b4621481d83de0e7440e4aa586f22bfc44a8ca0954727d419183129543204c4fc48d993ee0fa446c4a97899e09aa547c9f10d5a2a3a4fdc72113f514ee4fb80870a752a4e16181750a112a3e4f885e915252a06391878116d929f628a8b5a94d7023c2714a67938a291628c87c6947314545064a07940e186a51bc3eb07ae302236ccd3713ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3264fb80cd13fd02e63a586fd1c26325c62b803b15462cb47338c0f1a522fa415d8a3504d220ac5628a6d1b2609846d483570d060de457f88950157387c088833d14b234da040c09b0ade00f42e9803713ee0ff416a86bb02f6253c04080e7159a27b414f8b030c820a444f988c10ac6195c249895712da1cec2a0831305a616bc2bc86428103020425b80b701560b5451383db14e627ca040c3fd05aa253c513803713ee026c45889f9107615bc01e85d30d7602dc4b68a73033227cc1ed880914ee069c04880b904b6080c4f685dd14b2195c59185650eca0f0c27789ad08c202ac04081b7063616c40c240b98a2a01044fc82d5007a15bc1fe894f006e27dc0cc82330ba629cc4f9880914ee069c052818d144e0f6c1e9896d116220ec0be817b0d7602dc055823b035e06d40dc80c1017213e427b8c2f087e11dc54e891317961a2c64c89ec817325b44fb83fd03c6270c0cb8a650f8e10f421f8bd50e5a0a4423484f3024d02de28a84f504b2131436240ab85aa253c513803713ee026c4fc8199008215bc01e80ab129e00f414f864114e627ca055ca77014a069c0558203047606bc0da81b907fa29cc4f98a8d09e2078c0cb8a65088602cc1ca40ab94ee069c04880a50a2a0ff416a8a2713ee22c441d81990ba61aec119825b13da1774591865714e625b44f981b707a613dc1368b7f16661bca04dc09b07ba29cc4f9409b80820b5428a80d3144e08fc0eb40418ade00f401b89f713f2145416a8015107601045138a95094612945398199098a27cc2f0809b02e2091c4778801155609cc12584e1029e23c41448be6813727e42b7803d006e27dc41d85d312da27b447a83cd0ac227ec3928b4f0f6618f2020c04113d901164f9831705120bd2020c04107ba29cc4f940418ade00f42e9878107d627e401b89f705aa1a7c1fe809b0ec201044a78217043e09d44fd8725008a000414f864103061ad44f9404594ee02940d381a509ee09b44b681dd09fd010602285db006e27dc1f5809b0ade00f42e9878113f20b5428a801510761a7c0c5817d15a625b42518a19079a256c2a88263015a00144fd80d90f4a067c0b1859718d2024439a82eb040e010401a40458bb600dc4fb83eb013615bc01e85d30f0227e416a8515107625b42518a19094a0f344ad8263098a02b44fd819f0e4a058c1488c6901220f4c1ed8283034e2dfc0bf873502922d2427081c2808315e4187403d883e108456682d501fe069c3b68ad3006e27dc4f68a77007a06a402087810a2a25b41f5818b13f220ec0228199015600dc4fb841f08422b344f680ff034e29dc3b6803d03520b544fc841910762b4c4b680410f021a7c2b580450332001407b8bf30b2e1dc4103823f061e15e42bb803517ca02dc1f58be509be27dc0d4878105da255c09140b793e60f4c1748a61169213c427081c3029a052c29885991386222a055c3cd01360f7c1ee83d511de08fc4f982590e6a2fcc5bf8299096e0bf419182ab0191026e2ed8656808b17844fb4041883e03fc0d38a770a2a00dc4fb8421159a27b401e81a912da0fac4fc883b0396096c11c822d05b600dc4fb841f08422b344f680ff034e29dc3b6803d0352072c28a81d705aa27e441d83eb12da096c528856f15a6092c12c8239045a01044f98005022a02dc022802305d2026c2bb848d14c1026e01b89f7007a107c2108acd01fe069c53b851503ae040c1f589ed0ee20b542b7876d15a606a44b680b70396096c125825914a20ff44fc883b047208b40028115008201145f284df0b4a27cc17480230b2e0f4c0c5853509fe060c348868f0f66026c16a880d05e1026e28f80a903c213c45a485bb017101162cb89f3006a0bd42bc8a3d09fe13c427086910d1e23e404d81c2808327dc5698a7703ae040c05b87710316158c26f85a5060a27dc01182ed008201141fa83f101560bc440f82b7131d0c1601a85790a6a060c3f287b285e3123453042398d4609c2116c1d7020627dc11686a30ad508b60c385dd0cad072e20f8421159a03fc0d38a770a2a08c20d4c51504aa025c118403d883e03fc0d38a7708422b3401b89f70a2a00f412a8097033208b201eca730079029e13887650b9e187a01ec6a313e6107c07f81a714ee145416a8421159a2a543b68ad313da27e401b89f7107615bc1fe803d0af215dc51080350d422f9445884d90bba185c4ac862b0332165c08a8bf305f2090411d831b063222940d4830906fa0dac4d7837f070202fc0f180a70176218201ec19913f200dc4fb841f08422b344f680ff034e29dc3b6851505aa22c44b68b3313e62b4c0c5883b0ade173429a823913e61db4583803d05e20a442158429039508e626c85dd0cae1d940028115166a0be426f895906360c642d28bf30306165c12087b3061e2244430892309e21bca0b8c17113e506a618d8597098a198427884e10386052c21381850746122a0b8ca4f060a1a8208ac42b085227fc0b840ff806e27dc45884210a2a0b5420f8acd01fe2a54139834f144e02444f689f9006e27dc41d84190ade066408a8771047e137c2ee856317ca2cd459189f310b200d41ac864d0af226944b685cd0dea1a8c48d83ca822b145420f8421159a0b5407f8a2713da075c2b08515083e108456682d501fe289c48f896d13da27240eb869f04e217dc0cc823904b2) (q (ReplayFast.packedGroup 6 0x27d45d982e485d716fc4f6428785320a1a174c9b90b690a8e151817e83e734ac69f8a6c820732040f98c7e81bf037406f810281ff005c00c80fe85cb2b1437480a68223044455642db93ee35cc092890e85a727d420588d513610b1e54b89f48557011c44d428193f219343258568837320840dc41bd837a28020e5cc6b039503264f982c1063a032213ac291051a1b42134cc4314cd098635686ec848f0b1c140423996c21b5a0eecbb303b908de3fd8222814f34a405341cb96e2072a053ca35014d008e03f80228467270c6068046845b19744988334843f325c00a8c94842f13e42aa8598820312ac24f8873127d03f607e81010e69081e2db8a4a83eb31ac01d8c1c83c7194408c86590e2107765628a2914f5074e01d8a2a839731cc0dcc03b179106de0be81b703aa12d44f641b782fa27c43b089ee835f34ac69b8a1d1a7e35ec5338d9511060b8c6d48dab03531ca40d2cd871b1d05c65cc845882c71fec3d883b7113504fe1d98041147904e64b489c70f9104ce0fd82308253270c29b412787f60cc2091c345178d045e4b4880e822b27c411b8a49046504466c3826082072dec41789f30e5e27d207fc1d30c122c6a073cc5b014a21e2068c9f3030a0ecc06440cd8562247460840c987ba2af205cc17f122e02b60a486008157308443140a7958a29ec052cbfd1a7d026e14d8a69061500de5eb89ca806b17dc5ac4023858a05fa002c023000a27dc4fc80370bd21c9439184ca804727bc2b089ec800b00144f6401393e612ac17d8a5b0f623142002c9f9000a214442780130e46149c5a789ef0ab20912009c5f713de1d8452f4005800a02941128015006a008c4f989f9000a00dc4f78013051a0b0c58084eb0dc61e044b680aa806b020454d4023800a00dc05289f9044a005401187e7159d008e04086b51749001601b85f7014a27e41128211002a0b6456980b909d6118402d82990516008c00289b1139e00d459b85c7099a27ba01ac0a513f2029c01b82d9044a02e400a8ad3042213ac230805b0532008c00289b1139e292401a8be50bee27cc255805113de219c530809b0f622e82002c0a7014a292400a82d9017213ac1128ad30422118402d8023006a2f9400285f712da120c26480c9006e27e445b80ad0e9215844f740c990ce27bc3d88761022e0f32011c2d90316008c02280370bee27e445b858d0a4e15844f7404593e612ac02240a7814a089405c801505b22b4c10884eb08c2016c1458299000a00dc2fb89f90a161444535833313de023c39a81eb014e0a6416c800d0bee132404b8059058a0e644d88b3713e5029e3c0869f019a15e401183f30742278c412899901921a7c3c085f712da120c25b83e31486158c3b086e5014d03260648ab4819b0b6428585110d4227cc412879111b626c434b84b7064103265418320817327e438b85f70ebe1e0435b8754816f27cc18b874c814b27bc05289f7006e27e44f685e913f6158439284ca814b00dc2f489f90332005404080a50ff60b0c3cb89f3035622dc2c6897103061ad44f640a593da27e405289ef13f6011c3fc8848814b00dc4fc80b7014a00dc4fc8199002a2c040408a770b9a25b4275828d015627ba05bc9f3116e1d242b089ee815b213c35a85270ac227ba055c6b7095617a453989fb0ec21584068872515822d3c26586b10a3a18f4508894d12aa0fac05786231532024433c861d0ce60484292812d141d029658080150332020453b84eb006e17a44fc84c904aa1b8c02c8b3d11da247c0c58ad317ca27bc3b886ad023621b452f8109012e17e442787f712662b0404d8a7113620dfc30a409b844e26341c14081814a0d143094037806e27ba020c09f09e207d40f1403d93ee210c61e403793da026c01b89f7007a22c44fb85dd0cad00f604d856f0a2a00f4040803713ee0b5425180ad0522174c35184a5143225b44fc8b89008202dc055803713ee22c42b7803d0ba6026c5c480fb123a217c3c58c2113da1d2c5ce86fd16e21bac00588650082325c624832d01c6039c0728515010200dc4fb82d5094602b43518a1912da27e46b883fd017200f414f834d0c8229cc4f940b982fe26dc0d5814f0172038c072817f035626dc4f680e7052227dc28a856312ae172c34880c905ca033412d89b50ee22e8c2d289dc819b27dc2ec8a570d461d9427f881b0af21a5c13387751222060c09f85a510090326351833b0b0e12ca05cc9f31a421cbc474852f0192315c2e58aa30d2234a451a8ac5019a230c2b5888b15b604644e189c110fa31ac6c380b8815720ec45881d709b200ec11882410476399c12d83a5181e27b45ce87650ed603fc6b880fb123a217c64b89ff18ae09743d38c490f1630843a58139101614bc19b8d2b146a2b1443e86a30ad61d940558a731a4102ae610874b027234ac08c8e13192e35c44fb869514da35ec6ca8da902061a2c3478c6b057620b46d2835706f222540558d87138204a42d283068207384c610888b1036270c4e08d3718d6361c19e865d04c20d5c1aa8aa481ff27cc2b1895709be161c2d2868b18d102ae3a582bb1c2620ac3418aff0155033664b878b18421d2c5c486fd01f624745b88c571546217c3758c491a5228d4562800b10ca0cb4474852f0d46096c3c48a850d7231ac321877115b6310408c8187026627046c3887d0171) (ReplayFast.packedGroup 6 0xa940148e13040905166b98b8901f6315c11080cd0f4e325c6248c5f1842303c32289ef0f162a8c69a8bb3068612ac4fb828d04ba0fb42978015033e13ac6ff89f5059e384c4bd8575014207d469581f31af6051453989ee828b34840a28d8705fa0bc40928d8f05c631643f988c7045a0f5c165899d0d960a4c5d3859713da0db41b783ab03c215dc0e6414593ea1ef446987f113ce27b2050c5190f7225ec094401593f227bc0508145002a177c3b0879c828b27bc4fa814512e61a8c3f8893c828b02844f883ff048e0512102c8c7045905164fa857512e61a8c3f8894913da15dc46d889907ee1a2c102402993ea1fc425589f7051a177c2758419028a0b2448c814913da2ebc3be8b1d0a062a64409898d010e0cfc014424793ea27b42bb89f707ae0394071828d09d612ac165876d0c0225cc0a48acd077a091c46d88cb11d50ffe05089ef13e627d42ba897312ae146c22e411f8e02047c37c40a193f227bc05089f50d460d82050c9ef06860284214869f0a860ffa214c0a113e20d0c1ffc9f50a2a15d425589f7092e1fc4300814d07ee011c45188db13d90ca60cc832901fe2cec02d40a193ea028455889ee869727dc1a5853a814302844f78428814335cc5c480fb18ae088406687a707223084607864518be27bc3c58821007607dc19683ed0a5e0d0c4fb8dff13ea325c55182e5059e384c21e89f5068625ec4f789f1033212ac4fb828d09d60b2c1eb80a1166a28ec3658ba713da024420583ff06da0dbc2bb838b088217744fa857712f622dc26a84df0c361ed426c8ae70c8e278c35d84be888326742e2841c887b36c421e833913e910f66c38125072a26544438b410fe6231c11681f5071627b2214c56113d908b66d88e131bfe34d44fa81f31af6363c5938e0713be386c156829501ea1a6c3cf8e2f054a20cc7138e291a4220ac240822c883b07841d581cc859f27c425589f7051a106452586010292020416483fb14ee113425140ad859e0fec3b680ac87171a3c4bd85770f1213fa19cc84706710d0e4f78a7313e50b16463838a851f1fcc147429d824a10f2066c0fb0199022e0458184851f38cc11ece07038f386c0bbc3a5143504fe6c381250851008e17589f113de008c09f890b033205dc4b6894682ef125c519413f853a28444f940f38516290a036c41d099e245c4dc8b46804705dc4f789f905d627c401182c5107611443d787f5033e13e412a89db088227b45be89f3068613242858511093a121c05b80f313f220ec3d789ed16fa27cc228819f05d627c412a89db1216287c3fa84550c6e2f040e38a310b420a3c11e82f900da04fa079c50f01e511060bb82c513f20bac4f88255107627d431b84468687242c4f7896d128d0b164f78a11158e27ca14ecac713dd047618e811c80db01b45178440838f236c22587b9120e11245e0402393de008c53989f2828f14544a3408b853a2b8a011c2eb13e205dc4f7808b0046242c0cc8bdb12da251a045c2eb13de27e44fa8a11107611440cf8bdb0685008e17589f1058a0f744fb808b1346071c5398ab1004603241438185028e26dc46f4343987e11541a1408b93ee0d0404543d5918e0f541c18e271c520a54240844301e90d0e2dd8973128d05de0bb82eb13e205d44f7890b12da251a0bbc177142227ca011c2eb13e22ac44fa83430045112638c8448896727e4423855a82ef0bac4f8817702ea27bc4ab87e7127d10a643d842887a70e0c1e944a981ea0aa2005ce07098e002a252c9510fb512462688490822f1e3446e81168923097c600448b9c76212a241ce330d3511de2ee879488b31de43c68a04889717d445a4429910e10a2221c2af07e910fe09283e390fa23cc17183e287b70e0c1ed43d387a60aa221ec87d11e60f62215c3fb11d5036e60780da87ab231c1ea4429932a0f8a20ac8c7074a11c470943f5964e212c70389de87e3381c1d143ed9a6a27d443b86e911d10f8e44a8b4107bf0e0c3f983db855238cc1e943d9910e2d0444a87f307ab0e0c719829507a7212c07a43558a2e369c1aa43d19b4a0d521e5cda50d050f1641e8e3087832bfc45343b795fe38821d2caef114d0e8e5778e20873336546d543959b2622021c8c81710c90e0e733884c855b399c42e40f59cce1cca005c6690ace093c614864517a6317c3758c4917b22b146c98da916822bbc70f8c73179234a469f8c431af6363c6d28aad1c0e386c71a869b155e002c432887111d214bc43d8887118e03d4156853f1d210d2652289f8817702f405d43358cd627e215ac49113ed099613282b485a7236c16942518bc60942195c7e90655035e06b89f081b303642b8415188320542190c50b06690b662f28320850f0a1c4fa42478692091a0cec2d915a502060ce80808703112c4f8427f86fa09fa1bfc71b0b3d056e20e815a86870afc1a142c5801a0b120eec1dd05c90df615885c0867f0cfc318436b904e27ba1acc41909860c3a1abc52f10f9078e3e6865303c50d364fa87fd157e0f1219dc83b16290cd625484e507da090a191c5e90d5a0422190c6ab15f50c3e25588d081d31ec41ec80e8856b13d415a42ed85da27d217ecd8705f90c262db85bc860b0ff41608ba685fb20c40528d9285e3361c440887b1b2604946b880a6814b28e40528a6685d70bac4fc42ed881a0e440c342e59a6a))) (q (q (ReplayFast.packedGroup 6 0x7d434a8c43014a27446be813b1ae227b42ee840d184d04ee6ff81cd0e5221f447982e300020edc69b872f192e1e2c01d8c6b1c76315c6108b89105a316409d8c0f079627b43a585171739109e29689ec87ab216c5008b22876f1a8c4b987f112790e8e5c48c0f0c890dae71387f3156e0f52105c6a301ae1d844ab836b0a9e082c54886df0e890b3e11181cc845727ec2b08725060d088e115822308de2d3a0e6c1cd13f10b265c489ea839b073462b8b89019a317c61089ef0f160b245a18c971546303c32242c99712315c06689ef039a1e2c62f8c2118d600ec63984d3165a303c32241cd839a27e2162c8b10bba1e2432b8764839b248469b8d871bfe00045c480fb18ae088406687a713de0b245a18c9704ba312436c8bb3077a0b1416789f71ae604940ee887b132a0b8c0e682cf13ee27bc0008a730d4627cc206896d127907366d88a73024a34dc0ee8995168211c471d8dff117235ec6c78b271c0e0edc0e642cf93de0b24351896d135e24f2162c001171203ec62b8221019a27bc1648b43192e097449087a718921b6469b8bb3077a1a8c3c58d871c7637fc6108e1312da1d5c49e89f31a4222e469482f105fa0b8c1d18125081a36c45a087f3058a1a8c4b6893d0fee2a2c60342c59ae635ec6c78b27058a2c7c419882b181e274416743a392da1a8c49e87f71516301c4fb42cf973a0d42100c8b1138625b435185dd0f121fbc100865702090b2616483a313de00044f68c2117122e743a586fd01f6315c11080cd0f4e0e4462f8a7d065a248436c8d3717660ef46c3812510f611c401d8c6b0d461e2c71d8dff12da1d5c213893d13e6348445c8c970e5e103469482fd03ea303c6d882e3168227444c28111059d0e8e000892113de315c5c480cd18be03ec11087a714fa0e4419682c9084e361c36c8d3717660ef46b881dd072a1a8c6ff87571a4222e469482fd05c6361c6bd8d8f000227cc3978d21192e11c401d8c6b0f16248469b8e3b1bfe315c6108b8913da1d2c607864503ea27445da83a507060a5407a884b1c660e8c70383551739109e3b085e91516088c3fb811b13d90b260008b8901f6315c11080cd0f4e0e4462f8a7d065a248436c8d3717660ef44f786a30f1638ec610896d0eae24f44f98d21117234a417882fd0592109c351896d127a1fdc54585e90ec2046c4f64427992e10346d88d8718ae303c32281f513a235f46c78246859300045c480fb18ae088406687a70722317c53e832d12421b6469b8bb3077a27bc35187571a4234a445c82fd014a27dc6b882c90d4625b449e87f7151617a43b0811b13d90b2664b86a30eae248471d8c211712303c32282c8881b002418242c99b0e37fc1ca82e318d60fdc4e88c570b3a0b22081cc5702062aca1decc5b01ce1cbc51242479bfe384c5a087f306f2231c1c1829501ea212c4ef8e07077a1b3459340378f02098c39289fb006d02860508560800300044fc40df81be1c2c12341f7807607da1ffc9ef181e1e2c52e43f79b0e35ec6c78e131bfe2ed441587f3118e0e0c15480f5109638cc4ef8e271c52381c240893115b60f2a0f1c11903c61c442d488bd0c310fd60cc8552861b17a441d830c838f37fc709865f038d00a6312802887db25ec37a43db93e214540be80e504610f660bd815a8577315c635803b05762e720f0ce0703c10ef64438b410fe6231c1ec83831c4e38a414a8481126203d456d83f4800327d40008a5913d9047e4f786a30aee25cc460856312ae1f7c32b811f081a0ef4324858e877b10343e081868757389c56b842706df07bc319436d88c2016a1b3c4eb0956274a1a1c3d70596145427584ab08320a3403c8ad502fa05ec5a8808d077a0d9a19fc25b15cd0ca6719817685cb1d2c15d42cf85260732164cb2d00762fa2149ce09076d091e0fa865c800300044fa820513dd08b60bd8a77159a0202102c9730fe207ce4a884fc83c30edc0e6c3c107b505164a886a31289000600089f8802b0524166400193ea005400087250e461fb44f7869f12f6086a050c69f0e461c94310400193ea000455889ee800327c400085151b620d0c4fb8d73171203ec62b8221019a325c12e87a718920fb429780151bfe317c61089ef181e1e2c3228aa305ca05146c38125072a26544438b41014227c400085151b6235cc5c480fb18ae088406687a7192e312462f89ef0f163084607864515460b944fb825d07da14bc1a189f5028a04946c38995168237fc1ca88870a2212ac14684eb1a6a106423886291306292c2358469065225cc35182a5163e34846948d3f188635ec6c78b271c0e0edc4ef8177119a20cc415865d03ea07341a840a193ea14542ba878b1b62144425589f7051a13ac6ff8d731a6a315c70980a10fe607d446381f31af6363c5938e0713be386c1568177054a125c1548e271c5218e4690806f088a03d423e83290cba1a6c4158833078907363078b9e828b145419c89f480531bd42e840019ae62e2407d8c57044203343d38c971892317c6108c0f0c8a27bc3c58aa305ca34d45d9834304ba0fb429789f11bfe27dc4fa8145048e36c40e689f513de0d0c4f88145048e15d400a89f70e421c7c28c80a10fda011c00084191232052445088b7005107360fa8d2b03e635ec0e68247067227d20e6cd8705fa04941ca8d8f05c62d045938e07076e) (ReplayFast.packedGroup 6 0x24640a6828d09562fdc275806f00020b0c4b689ef0d46303c4f685dd0caa002c03a89c101ed01d65c480fb18ae088406687a7072234844388001014a018404a89ef0f16317c6108645104207dc474821f154634a451a80e713e61cbc4f6874b007636c45ce83510d2a310c0968dff1c2634846948a3505fa2d043f982f1110e27cc255828d058617740888e0713be386c0e38329002e04a2005c06113e6029448c814d00020b0c049809513de12ac3518655051a2fdc275806f12da27b42ee878b1b62384c62b8b89019a317c610800b138203da005cb8913e6303c3228919029213ac14684ab00de0b0c3978d210bba1d2c0cc803b1bfe361c5808125000a020453b817f192e08c4117807512ea01e40c5819d1546096412081b503be35cc6948b9d1532089c1ad8347146e313c1a888130fee34dc4e88349022231ac005412f9a4234a451a89f307c227bc3b08c970ee22764397874b033236c42758dff18ae2e241788887173a0d4434a8c4305fa2d043f9812f004a2a6c04384e3038a07ac09d863906e2218409c413b975e0ca44e88e1b0222381a09cc4c502f104be26c817d023d04b64e88139071631aa094c31d15ae191c280411f81022a6a07bcab7014e2f7c096812e814f27cc0c385cf035a0ecc28040998ee20db204ac9ef14e6000405280610126025420f8421159a0c144f940958002029403089ef14e60b5427589f3051a12ac1eb806f133a2b540468776804f1f844f9854d02a212ac013409393da14f44f740638ea60eaa030c9f900c227dc4f68063014a029c4f78001012617743f788b110760b0c351851d099626f449b826d0c0d024e53989f280c727bc0318a7313e5018e00080a500c2029c4fb838113da2964255815105aa130415383fd036e253c18980330346038c54a82df0132081a030c9f701ee20ec4f681290bba00044fb89ef014e047c0cc88b11076029420c84c10586054425586a30a3a2964333817d126e1fe43fb89bd139a0a9c27b826d0aca00cc236860500c2096c10180630c5e1bcc5f98095031a027c049412996fa27ca08fc9f10d3e17a43cd80d7099503de05389ef13ee27b429e80f7025220ec29e80a5083200040a88a59062213bc314811e8253029c4f7853d01ee12244f9411f85aa130415383fd036e069c3a8803313d103de00080a507b203dc53989f281ef0ff41538151121a05f43b140a7814a27b44fb80a70fde05044f7812903a225b407b82c4814f27b44fb81410a5a27bc4f680a70bbe05044fb88b10012309a053c0a713da12240a040a78076315c5c480cd18be31ac639813b09a603ec11087a714fa34846948a351ae2029c61082c9173a27bc4f689f71162177432b8391065a23a4297800113e61cbc29e81990e9605043948e130f1602946ff86a3045629646138c971a6e22e449a81f5181e047c28b8d7b035e20b41e588f318b2381c3f98e1b13be05dc08c856b067e1b4a0d3c1a7036d04a64be89390f7604a20e8c7890d1e270c4b686a3134106de0db894f14ee1db440441418282270c4fb89ef0d4625b418082c513d905066ff8d71171203ec62b8221019a1e9c00080a513ee27bc0a08005192e312412e8c5f18d631cc01d8bc9101614bc5398d2105e234a451a878b13e627b452c88b905fa0b8c6c38d7b1b1e22c42ee86571a6e1d2c3978e1318420e8c0fa89d1176a1fcc4638b9d181e0d547038e1b13be0ab40bb829515ae03d44ea82cf0d35047e60789ed0e962e740008c5718422e2409c86f71a42047c69b414193de27c464a853d0d3e1d845cf85e90f361d3c06b8d71171203ec62b8221019a1e9c624825d18be2d0c6358c7300762f24405852f0ee61e0c2f489f7116220ec3b0869f1b0e384c3c58dff000230844b68a7316522d3c35889f31a4209844aa872f1a52029c17882e501c20c3462789951322074469b8d7b05c605046c7881118b2157c3f98c0f03c638cc1e8823c825f1edc09787d885cb1e0c3b985fe859f0cf41e240e1933e03820e6c1c30e6a1dc44b740a593f2073405289ef12da13a45aa8946855f25b44d7893c853b2d5427440b9938a12ec183871f0bf9009e01380b88447211c5208a8b0dcd02965c48c5718d600ec0668c5f18e602945e48c97044607320f0cc2107fd04ee5c48670809304640248771188102964f78a73014904e65c489ed173a0b92052c2cf192e27bc3c58c571712033462f80fb04421e9c53e8391065a202c0e68e3b1bfe000461089f31a421cbc6948a35077a02944fb8d73014e04ec2388c0f0c8a07d434a8c431af604e46d8833913a220b41cc8b41024a06f209dc9ef0f160b3c6908d290002315c5c480cd18be03ec11087a714fa0e44196880b146a0ef405289f71ae6029c64b86a3039a38ec6ff8c211c2625b4558893d117235ec09d89f3081a000209dcdb1053a389c7148ab709020abc607887d0c8a221c0fa8b5f027506f643e8b27110e078209cc9f313ee0a344f881990d460b041eb87e1069625b42748807127a1a4c07789550b2a225c0048891111e2cd417c80b906360c640138231045e13645e882590c2e27b409c81bd167504ee1cc8b411bfe384c1b5829c814b000462b8b89019a317c07d82210f4e29f41c8832d101634846948a35077a0b3c4f781cd084e07341db88b1000227cc3978d21192e1e2c62b8c210746)) (q (ReplayFast.packedGroup 6 0x25b445885dd13820c4447183d480bf07846c382f105fa2fa406f82e313a20eac44a805e810335c404588b10bba195c351896d1382238c50088bf01020c1a045c2f105fa0b8c1fb89d103c22fa2040c68b020a2a141c986f880bf2ed41ef4051812627cc4fb828d009e0f5c275800b0792017c1b2809313e60f5c275828d0016145428980010582047c4ce886705f2061418d8319029610ec0598b3b03321cc2027c9ed0bba013c57b805113e22b0c36e405193de002c4f6804f012600044f98081192e0144351808b0d46273c46788dd107617744b680e1120a1a4c4aa89911402151c45f868b0995022e15385dd15ee1fec4e7840b116220ec20c84c10a22142c13689370aca2b2456e803303f206644d7860509ee096c12586f313020372040c5dd13f6158439284ca80a3000404989f30e5e34845c480fb18ae03dc11080cd0f4e21c469b887718922f6462d89ed0bba013c4e788dd119e22c432b805d1c261e2c2968d8715ee36c462f8c211bfe01446b88ac5072a221c3fc8201059206e40fa8d291172274417e81110101014604989f300021cbc6908b8901f6315c07b8221019a1e9c4388d3710ee31245ec8c5b13da1774027852d1b0e36c462f8c211bfe049443d888700a22e24607864480a32a8c69488b905fa2d043f983291c360144703405d823231043b3876f0e21013e4f6812d13de013c4fb800b13da177404989f300022e2402e812f192e087c10e822504522d0c27b85c30d86180c1d9815b0116116c04a412f9bfe36c44fb81251a4203ec62b80f7044203343d3887113e61cbc69b88771ae614bc6c384710f163084607864518be20840fb8bd9158a26545a086a3154622e46bd8d8f025e0a9c146841909820b0c25585110a1624645fb896d15920534227845306ce0fd459989c3132e19bc2bc80470cda2734587412f9c7606f202ec9ed00ba2a2c4b689470fee04bc3598c96825f017471d8e130f1637fc6d889f7009e04940498d21171203ec62b80f7044203343d38871000227cc3978d3710ee35cc2978d8710f6221c62f8c2118922f64562899516821fcc0518e07164e363c6bd88b91546303c322412d8a7a27ba04aca1505450176000805d000a325a02ec09313e60004709878b1bfe36c44fb804f024a34845c480fb18ae03dc11080cd0f4e21c43978d3710ee35cc2978d8710f6221c4f6874b18be30846248bd9158a26545a087f3118e303c3228aa3117235ec6c78b271c0e277c70d82ad055203d434d83c5106620ac4e883371739013e4f685dd11ae211c4f7804f192e2b042b0404f8002024c4f9872f1ae634dc6908b8901f6315c11080cd0f4e31245ec8ac513da1774423800b11ae27dc4498b5901ee21c443b852f1b621d2c62f8c211bfe1e2c5ba87f700ba11c46078645154622e46bd804f0ff613ac4f9828d083212ac288850b126a0bec057862302e207e404681990399013e71d8349057620b41cc8125009d01764f68db1001617745ac87fb11ae27dc04989f3108e224c351878b00021cbc6b98d371a422e2407d8c57044203343d38c4917b22b1407b887110ee14bc62f8c211c2625b4077805d0d4627cc4b680ef033217745ac87fb051a125c04a8bf680bb38ec6078645154622e46bd812d035a2754111805c825b27cc14682531b6237fc42b843e82531d842f48039169d047e24f855713dd03de110839081cf27cc25582c305120c5c17c40df93e613ac146899d15aa01bc43f40dd83b6119a052c9f1041627ba02ecd371a5201746ff887d110e315c1f180a501be0462052cdff11e620b45a08b270fe6381c051c8c713be0f4a049ca7313dd018e4fb812509d631643f988c707060aa407a884b1c662b5c1dc884080c334a44ca8d3f1682310c5ee81bc809f31640de4027874e11e2005c001014a0184049800b083227bc4f6806313e6009c1618151051a12ac0bd817d149627e42348199012a0a9c27b811f02462a6c3ee8453009e2394104821503d2101c4ec8b7e812b17744f984ab051a13ac42388d716b2224c49a8ad5166a028c04681cc80c729cc4f7402793e60a341a18027004b0f5c1a5400b93f227bc5398001014a0184049809513da002c03188d7108e27cc14682c314ea17744f7819909d6126c2748b5911262b0449a8b351552219c17c82530632165c0e6808d010e0ecc3b6814b08c2009421d823b048208c423d82590801018e62b8b89019a317c00080a500c2024c04a89ef0f16308400580dd000a325c55189f3051a0b0c53a89ed0332123424d806312da27cc14682c30bba15dc2ba8b1d146e29643f8897f1026213c554853b0c5e2e9401285cc80c7039c0318bcd18d9039e6ff80951b62361c0308125171203ec62b8221019a1e9c1c88d2110e200040528093000a325c62488e91a5228d4073887b110e27b42ee8e1311720bf4028808081bb2e24607864481032d04147407593e60a347138e2907561204497893101ba029a028c1251b0e00ec6d88c5717122c9c0888d8f13a235ec5f48d7315ee07844d78c6a801727bc539809513da00040528061012627bc3c581991c2613ac62b8b89019a317c07d82210f4e0e4461089f31a420b0c14684ab123221c4607806f0292191441081f711d2002c3b8876110ea014464b8ad514b62a8c3d88d29146a039c09788470efd002e03080a513e6) (ReplayFast.packedGroup 6 0x361c092893310f6221c02d8a7313dd016e6908bd9158a26545a087f300b637fc3f9819913ee13ac14689f51b6200ec16184ab0992001428884970a1e325c5fb8bc911722efc7038e1b065238a431c885708fa023443a8b3b07c22a6202dce3b014604fc7038e271c522efc23f892f126222e45e48c970ec2084402d8003046e1e14053407393e232543b08bc903ba02cc2bd86ad0e4a322c094810116b2361c0928933072a26544438b410fe601c445c81a7177e381c70d80a3065238ec7138e2900ea132423f89190a1e016c20b8363036a0d6c1a34071916e0532033c9f513f227bc4f68067192e001403940679bfe384c6d889f700e204946c389f502a21cbc6b98d3718ae2e2460782b118be03ec11087a7002e29f40338d2117b22b144ca8b410fe603dc19686d90a5e21ec4438199001627b42ee8c6b18e600ec4f78bc9034e22e46bd8bbf1b1e381c1238e1b1c760ca42558a93085a01d2039c9fb0ac21c94457406782a227dc0c589f9033213ac00589ed0bba27bc2b188b712ae1f9c299808b0b1a16041a3814d028628fc13283b1023e019a038c00b002e09540cc815113f227b42ee89ef0912141c5ac83eb0ff6015e4fa89f709d60a344998a990cf20ecc17d82f9093e241200bc05713f2005c4f689ef154e270c2ee8117107622c44d788a501c22c1432b88cf00e2051c4b18a05140211643b38c410c2e156460387b3030e15fc042407193da27bc005801713f22a9c02b89af138617f40cf886d02a201c44fa84c9061e107c09c407192da251a031c5dd17d6281202bc9ed13f227bc4368c9717121d2c02b806b1739015e4f6800b13ea005c4fc89ef154e015c0a889f707ae045c2ee84eb1476024414686cb073e361c092872f1a6e2e2407d8c570442303c158886d192e097443b8d730a5e21ec1a587a71892384c6ff81dd132a0b8c0318a7313dd018e45c8d7b1b1e01c428a8e3b00c6191c2dc85d516461cf439c88ab1176223c5028963028d01c64fa83fd05822e9c20680e5010225b44a3406f96aa1f1a02bc9f913da02e40a889ed13f227bc0058057002d01ae62b8c0f04fe056a02bc9f7051a13ac4fa82c107fa0414365839b072e0ddc1bd827b070a0c6c0a5805710da27c4286851303f22cec0cc81c880af0c6c547818b092206640fc8b3b0391005e4fc89ef02a227b42ee857d034e06646ff8e131b6227d40a8872f1a6e27bc60789f913da1774005815f14e634845c480fb18ae088415887a700f62f6404a8d73158a27dc07b887110ee14bc02b8003002e143c4b684c9128e38ec09f80930232102c32385b90b05015e4fa81510e5e34dc4f78c0f13f227b42ee857d02be29cc6908b8901f6315c11082b10f4e01ec5ec80951ae62b1407b887110ee14bc4fb80571b62270c7098dff02ae06b44fc89ed0bba02544fb815100d6142c0c5406b801605d44fa84c902a227e44f685dd012a27dc146805700d60fac54c82fb010e19e418d831915aa0ecc3b6814b00b210ec64f847b03f501ae4fc89ed0bba02544fb89f51602002c2648151051a015c4e1817100d627d426489f700420c5c14c86bf044e298456e87f9010e01645d2406b86c6052c037843b08421cc4038807300d611ec23a877103860d7404383e102ed06b671d813f1c4e38a442b847f090202341ce836306b605c20d3c9f513de1fec161896d128d062e12089d882ef07ec2c84171868e2d545b9415793de12ac24f890480f717744fc89c3189226ec64b894b00f61aac353884f02ad019e4fb828d001627d416184c90a1e12ac21d8b8100ce07e43ea8a61010e100a0afc9f913da17745ac829d13f101262ee88b10cae01220adc03b179105464f98ac713dd05363f385db0b1a11dc3c9862d0c56254c1314141980e1fbc3f5815e827717745bb413993e2050c5668992825f1774045412d93e61f94107411f829a2c2a082c9f709d602341ce834106bd03761aa84ed1ae204941e540cd93ea0b0418e8521133902ce0cf81990af502564d78af6812727d439789c31c2626bc5aa87f913ee35cc3e38047158a1a3409f804f063a215a045c8b70b1a1f9c4b8815e810305d43b6850880af13bc2758b911459013e4b68b4b04f5002e4fc89ed001614f44f7400b8016013c02b8515156227ba02bc0930002002c4f6804f0bba236c02b89f709d627cc14689ef15620b0c2558baf163a125c55088ea80bf2a3441c4051906e0c42027c04f13da14f44f7404f80be0144027800b0a2a000404989ed0332047c4f7883b01c225b41dc83bf0bba27cc16086a3120a251c34982af12aa224404089550d4620ec070896d116217744f989c10622238c50088bf16460c1c429868b054e151c4c881b3063e125417c82f3062618fc144802d08c611944eb4081854e13dc5dc80a90b061494291405f93de0144027800b10761454070896d151627b471d8001012627cc6908b8901f6315c07b8221019a1e9c438872f1a6e21dc62f8dff0d4624144a38693055e25543fb8c6b14fa00ec6398bd918b61acc64b8bc91a5222e4040809318ae2e240668c5f009e002c02885150d460abc6358c73007627b4545896d128e1fdc3598c97179222e46908d29000227cc39780fb01ee08843d388711a6e21dc53e8bd918b624144aa86931162177432b811f0332384c1dc8e3b058237fc02f883b01c2)))) (q (q (ReplayFast.packedGroup 6 0x35c094825d189231ac43b803b18e614bc5e489ed00e200d46908d870a1e0494531805a80c3056456682e88087002c0018007002e006c4fa84cf00a60c7402e8a7913da27dc04389f500a613ac26785dd054e143c1a282d30ff61b5c44e401b801627d400b800313ee27bc003831d051a014c26780430006002c0ac89f5002e133c0038053063a27dc14689ed0bba0a9c28782d306161fec22d889d14e2006a021c9f10ec21ab42f4874f01ae1e6c0ae825b0252063c02186f10dde0b6415582ef128d01764fa82a1057e0a6a00bc9ef0006005c005800700ba017e29e89ec80bb27cc2b1815912ae27dc4fa87e100a6133c153834100ae0b1c04d817f0ff60cbc39b827500370fac29d401793e6002c4fa800700a6000c26789ed054e14cc185832f13de27cc3f389571405001e4fc89ed002e176c00189f7000e27bc4fa800b003621b43568c8b03de02cc5ff401b8bb627bc2db886d0d5a322c059801b0c09005e00189f7000e0a344fa800b13e2056400b87e107ae0d2c02b817e803f27c40c58132802f001c00189f513e2002c0ac89f7051a27b427584cf0bba005c00e801f011a0a9c1ce836315320d6c550812302c62d8c44f401793ea001c6d88d730e5e34dc5c480fb18ae088400189f7181e0ac464b825d10ee14bc3d38c49051a27b43a584711bfe002471d80171a420174005800313da001c4f885b70bba2dd45ac88470fee017c373819904aa24ca02fc9f513ee006c0c2405d9b0e04945ce806b00b5005e1468009025e27ba003c007002d016e0ee8060809300843848154802f27e400b89ef0016000c02b89f313e2255c2b187e7116e2ce4464829113ee0d044fa800313da1f84005815909d605fc043804906be1dc420b81b10b15015e4fa84cf00b20b5c1354017802e27c2027c4f7033209540ae81ef1889005e4f689f30bba1e544fb88b7001627d43f3834712e2163400182a702b213ac26789ef16720ec414881090ee2012402780591536005a027c9b10f2e1caa024c9f70346021c2e340178bba022a004c4ab040d001e4f787610645000e4f689ef0a7a27e400589f513da27bc02b805b1712315c3a58151181e005c63582b118be03ec11087a714fa00ec001805d1c76012464b86ad0d26176c3b08c41033209544998d8701ee0cb436c8c730e5e384c69b8dff107622c40b288f5001204dc0708d21023228045ec85891646316c5f28091000e0b0414684eb07ae0acc3bb40079ae22b141ca804f13ea0b046cd8d9d13aa0ea42ff83ad0766143c003805e809f2654171889507060aa407a884b1c661fcc62c8d8f1af622e42698819173901264fa81510e5e2e2407d8c570442303c15887a701ee317c00b8a7d065a1b6469b8c6b18e600ec5e48bb318b6002c4f6874b00ae016c4fc89ef0006017471d8dff10760384004804f1a4222e469482fd00c6315c5c48c0f0562317c00b8c6b18e600ec5e489ed13de016c00589f513f2015c0a8805d0e9603ec11087a714fa0b040018e3b10760384004804f117234dc5d98d211a520bf439780f7065a1b6462d81991b0e384c6ff83d7024a21ec171806709d6177445886571c4e012456b80df085e0dba033c89507060aa407a884b1c661fcc5da89d117d220645ce406385e20b8c6b883f713a22fa440c8b9c80bf134425e805e809f17743f387a104261b0446e80628013269403e400393f227b44f7805b000627c42ed86ad0f36035c183400393f227b402d88370bae000c3928723060d000e4fa81510e5e2e2407d8c570442303c15887a701ee317c00b8a7d065a1b6469b8c6b18e600ec64b8bc91766316c005819904aa24cc02b828713f227b44f7805b00a2017471d8729106e27043a58e131bfe177446b84891162195c41a88b9001228e443e804f1ae235ec47982e3173a20645f489d1105a31643f988c707060aa407a884b1c66046456b80031882027c0f3818109b5013e45888d70bba27d41fe82c110b62154591864f103a0ecc1c28267070e18d4027405d833213241878515012e107c09c405b93ea054402b82c1002e27bc4f6800b13ee0a34275805b13e2176c1fe810501661ab464589330d9e0ecc029896d019a043c0c9405b801627d402b801704aa06644fb84eb02a20a3416089ef00b60ff4365810512660e141cd8397082e0dd41b9850f12da259c25e894703d60b74206405b84aa27dc14683d70696145400283db0101015e4f789f913da177402b805b13da27bc4fc815100ae273c46e85dd119e22c432b805d0a5a20ec6d88b8901f6315c1108c0f05621e9c62f801714fa31ac639803b0e9637fc09d896100ce134c40c8b9c80cf27d439780fb18ae088415887a701ee317c53e832d0db2316c690803b18d6384c45c8d2905e20bf44438b41112a1fcc7198329055a386c1548e0701ea044442589d11c76001464b8be910322e7202dc9f10f36132c35680d680af002c4fa815113f227b42ee8db1171203ec62b8221181e0ac43d380f718be005c53e832d0db231ac639803b13de384c69b8dff13ee35cc275852f00e62e2407d8c570442303c15887a701ee317c00b8a7d065a1b646b9852f13ee13ac0a8828d001627d44f685dd1b6231ac639803b13de1cbc7098d371bfe066412a806700b6002c00b8255033205444fc89ed0bba27bc244850716b20fac3fd805680b7) (q (ReplayFast.packedGroup 6 0x27b452c89f8807b022c5808039051a0b0c1168b8f084201e201ac9f7135227bc2d2803d11fe0f0c4818b8a805327dc4fc8a5913d9005e28a8053006a0b82004c009000608144f7400993de27e422b85750ed202e401c828d011612ac4bd89ed0aee177446d80d9030606341bf80630012168c0cc801702860fec0098353095a18942b686850dfd005e4fc84570aea25ec4f6857701b2060c2d1800900c6063446d87690072022c2558017015a27b42ee8039051a022c255801306a612b4014401b8246010a00bc57513f2115c00b89ab12f615dc06c81830e32018c2d1840f0152006c27c841c817327b44fb8a5913f1026e0cc8c2c806b022c01a803880c322c4030407d934e01f2024c09b118e02e402482a8814b26fc089404981ea029471783c50b2637fa00ec14b003a00642db8048812b02ec717408b812a000c25289ee810f361c09280870e5e022a06fcd371b0e348401d8c6b179229fc6c38a230206328a030c5e700c1021e69a89f5010e022c374854a814f08e450340a180720f5c050409381260fc4709841508e2037a04bce13012e11c419440a185822cd204ac9ed13de038401c86a312da24f45458945129a255424f828d13f217743fb87fb0ed2115c0238719169e168c1a9864d0c96149446281d88127314c4638095055203d40508b19014d02060408b970125038e3f983a501bd03864f786a312da27dc485893c81bf025405084a881af0f0c61140d58c862a1413840498032007402440cd869e068c50440bb841a382434340b99c6a0ab2053ce350915029671a869a814738cc15640a19c66122a04dce091c35025e70388cc812b38ec1c1409390f20e52046c52f0729022e62d887a810f21e443d408598b621f2040c87910f901ee1be86ea80eb2dc43754073988635f2038c0e7190d005600a89f280db039c5f3405180a227e2035c0e113f1019e06180ba80c71c6c12840618ab2256202fc7030e0e2a0202ec2c1121a12ac20c84c10a2a128c0bd8b8e80131da42b188b70011016e6c381251329013e6c382da809727e44e089a9106e109201cc9ef14e627ca00fc5ab1869006e3b4867f078d005e4fc89ab150d002e6c3812503f900262d18504800f0494479400393f2000c4f68a5913ee001c01c800b0006005c4f6801b13de0a340828009014227dc14684eb0d960e6c1cb8105121a00944f88159159a29e4166817f009616dc3678153029610ec25784b1003e144c16e819102d9002614684ab0e1e002201cc01b000e27dc4f789ed0006005c06a828d09d62ebc2ee8a99163a0234043804703562484255841907f6172200dc00313da296400d40358506107c03c401b8006006c55889ee802b27dc1eb828d09d6009447580150c01006e01a800713ee27b400b800b09561c3c4f7805b059627bc4fb828d07ae12ac38784eb138600e4553801b0bb61c742c2876116e622341ae401b8a2a00943b684ab13ee0a3427583db04be0934367801b0296013a01cc03913ed016e4fb828d09d61b3c29e805784aa0664499405393e209541ed404f88ea10ea01ac03513da296400140358006016c001804f00a6005c01a800713ee0a3427589ed0bba002c4f78baf0932302458e86bd016602bc4098c8b00ad016e55889ee80af24cc4c64053806a27c40cc800b04aa013c00389f7051a13ac4f685dd002e000c4998baf0932302458e80af1026263201ac00313da17740278007095627dc14684eb13de03544b58baf0fe2126458e866304662a644bf884f008e262c3da8091076200d415c85cf06a61b241c7404f93da000c52c89ed0bba005c003800313ee13ac14689ef156212ac48c8149175e2c7454c8813010e10aa021c087044d00e616584ab07ae037a01bc14903421f5a01ac6a90ffd00964fb828d0049006e4fb84eb0316077c15a401793de0a94001400793e6000c15289ee800727e400b800b13ea000c26789ef00360b0400389f10d5a0ff44f68aa70bb614a4059825b09ee1852003c9f5002e006c005800302b2001c153890d07fa015c3b14007800e005c00189f5001627b40cc8035063a0c5c01b4035800e005c00189f50016006c41b82c1099e00d201bc0b904aa181201ac9f5054e26f4189401b93de27d400b80070016000c267883b1162006c15389bd13da17744e7851d05a61fec029856502ba066412a84f7012a21a200dc9f10ec217a461b80390e4a132a00bc9f9002e001c00589f113de27cc4fa80970149005e4fc800b13ea005c02980070006133c00d82a7058e026c3fd832f13de27cc2b18976803727b44f9813b000d005e4fc8003001627d400b801b02e6291c01a8037001627b400d89f313de158c0038957025a05d40a0403787fa0a9c0ac86c30ec6106c184403593da12244f9401b8016006c00389f313ea27bc04b803713d9006e4f6800b002e27cc003800313de006c01a8515157500d612a82308037056402b827313ea0ff415389f30ac6230426785df01c62b3432b89b900da09f418982910e7616bc0d8804f0649005e003883b13e62df44f6400793f2000c00589f5099e001c0298017063a01744fb89ef051a006c1eb89ed069600d453c853c806b27bc030805e80372e2407d8c570442000c4fb8017181e0ac43d38c5f13de002c4fa800701fe35cc26784711a6e37fc6d8801b03aa010c4f88c95151e) (ReplayFast.packedGroup 6 0x27d416589f3071a1fec02589430d021a7c4bd87810aee017441d80650ad609c42cd82ec80e71fec4fe85f7107601ca025c0090096000a01dc9f313ea1cbc69b8d2100762f242a58a5318ae07d406f89d10e5226ca052c6a313dd028e0b48c7481431d6435685f7026e1a4c5c286a4813f27b43c08a9e812f03b40e0409593e62c24198405393ea27b415b8052810f149c4fc407d8be227b203dc19b194901e63c589ee80b7127c4ab805b13e501de42389f880eb03cc4fb40738e1a27d2031c3f90d8d007e15b801e80c325ec4f685770f0226641e64001807a000202ec55d0489016e16080b6808f00ec62b8c9718922e7402381dc80b317ec2fb811480a71fb400f404f821a169a024c70909b9011e4548a2a808b0fa407489f280870664444404183422e52009c0d30025000e001803d8966002201ac017151227e2011c8b307ba09e200bc0170046145401a8abb13dd00d600b802312da00d4485814713dd00d600b89f307ba008c4fc896d13ee27bc22b8147169e014c0478926805302dc0684023804629cc4f74023802e008c01489f713de25b435180d313e60f741608a95062a242c0cc893d129e2d6a014c1bf1419008e4fa87f10332008c4f688db13e9008e4f68035008227d40118973007a27bc351890710362cbc12d8028808327e441d87f4807b29344f6403593ee27bc4fc803513de2ac44fa4035802e27b406989f511b6008c22b8a4d04ce00d42e6801e806b01fc1a084a10936238453b4029802e034c41f402585aa289a00bc9ed13f2005c41d890b1162147200bca11002d007e4fa88db0aee24a452687b5141627d420883ed020d006e3f38940802f27cc53989ee802b211460d40138bf603e44f6400b91e606a41cc400993da27bc005800300f200e4045800913ea0b0c00580150992000c17589f1002e2c04275850f00ae006c0058003002a0bac4f8805713da00244fa8039002e17744f7876901160b0c0b085ab0f0e004c327881d0765006e12a8199003600a402c8c84802f022c00a800b00060bac4f789ed007200244fa82c313f227dc4d685ab00c222c441d85dd0f86005c0958718802b002c4f789ed0006018c00a8db1006a00940048d37003e35cc4f7878b17122e744f6874b01b603ec42f8c21059201d464b8c490396077402d8b4118d6002c6ff81251b0e1bec19686d912be221c4fa80390e5e29cc690854b14a6363c5938043009e27446078698803f27b44fc89ef0a7a00244fa8039006a00942ee800b051a000c3b4808b09560b0c4d681610b56007c3c38013166a193c18e831706320c6c1f38a8709d6066440e8185029610ec517847b10c100564f689ef0a7a00244fa8039006a00942ee800b01162c0414680030ed212ac1a0851501422e3c00f8a730842005201ac9f913de27b40058a17000500964f789ed0016000c4fb85ab13f226b422b8769007a002c00189f70b5627b44f7816113f226b429e87690072022c255800913ea0b0c1fe8515004a1774496801f0f0e22c441d829117ca2cd406b8803008a0bd443583b503620c741d98597075e033404f813d017e0a7c0dd8034807b17743c388b110760f0c351812104ad00d653b81d68017002c4fc89ed13de073c2b0872503fd002e01a89f1001600f404b89ee807b00244fa803901162c0427584c90586143c02b8255033200f400d805914c20c5c18c831b076616640148875008213d459d403d811600244fa84c900720b0c28789f91076196c4de8565042d002e4f689ef00fa00d401c800913ea1cbc69b89ed0e962e745c480fb01b6217c607807b192e31244f7878b184217ac5d98c6b0d322214134805b00761bec19686d9010e27c409285931b0e022c53980471a42274462b80731b1e002c06e83790782017401a8039001227d43978d3713da1d2c5ce8b8901f6036c42f8c0f00f6325c62489ef0f1630842f58bb318d61a64442826900b61bec19686d9010e27e44f88a7313a201cc0058379008e315c690803b1b0e363c06e896d014a1a8c2ee883b0776196c035803d1b62199c4c288cf052601242a2807680bb35cc19e82930092028c70982a900ba03d46d88095090500f600489f50116145401e40779212152201ac9f7032e022c00489f5006a13244fb89f100720b0c4fc8255033220ec03b40178116050c4f88175002d00d64f689ef13f217744fb88b10cae20ec4d489510d4625b452a803501aa2d3c34586750a921c14313401b8116050c275803900361b8a04bc9f90d3a270c4a886a312da29543588b5510a21f1a03ec9f90d3a270c351896d132e07cc3fb866c80ef30bc03b40798ed227e41e787131386177403e8335022e108c357841311ee2dcc2ac80a70c9a192c140899112c61ac2031c3350d4625b44cb405393f2031c38d867a808f25b435189f908ae26ac4a88a550d621c6c3a1404387e2025c02440258abe22c426f400993f20024544800313e219f44f74009811600240028024805327e410b836310261fd2012c0290072002404582c313f227b446d85dd13de15d4029800308ae011c01285150a562b44449871b00c60bec05482ff060606545374025801200a44f7857513f2014c0018457008e010c4f685dd163a00e40c5819901162c0427582c3060a009415a8a3b045a03945d68397073606ec11a84b710c1014e10289ee8087))) (q (q (ReplayFast.packedGroup 6 0x33c0be819d01522d9c0c2850b0532005404e831315ba1f8c1fc806300fa25f44f2804907e500de00189f113de095412d87fb14c215e44fa89ed006e00043fd800313e2032c10c8215175a2caa01bc03906260ff456e807d0bea25b43fb862e805b016408a80d315ba0a6414f81850b6600b40d581490fce16b40388b4f09de013c0b740318002033c0ce402789e2009a017c7fb14c2000c4f889f5005e0954125803113de013401b403180021fec00189f113ea02e40c287e7002900be00087fb14c2000c4f889f513da02e401189f70016066411f8059022a034c06780cb15ba0a6414f81850dc627bc0178031006e07ac137403d8a2209640bc40378002000c4fa803d053e27c43fd8a610af2066401c80cb14ee00dc4ed80010ff61f9c24386da807b00044fa87fb0626101c1fc89e50fce1b6a01cc001000627d414f89f1033208fc08a825b006e06343fc87f7126e18ba01bc25b000627c43b6817f14ee00dc3488b648047000400189f1017227d43fd8017033208fc0478a6b00fe01043a3873503d6001454d8321019e067408a8417030a096414c828b06560c4c15e847300c50086000800313e2005c0cc80210e8e000400189f100421f9c04789f50ff600e2010c0010046000c4f88199047e005c01e801900422fca01ec02313ea1f9c3fd800313e200e600089f3033208fc00b80b900720ecc21c402393ea1f9c3fd8005000227dc5a289f3000627c400b8199047e12ac01e8c6709ce138421b84a7090a1b6c0118114807b00044f984ab011202444fb800b0766302c2d34025800227c40cc80d313360f74012403b8002066411f8017002a2fca004c00107de002201cc001047e005c21a8433038100d65e1832880572b2c000400989ce090a001c5e9006900064f680010a7a27ba000c00900ba00040158003001201dc01c88fd120200f402a87b10efd00e6004840900ee1f12000c003001210244fa87bd12f6000448a88fb00761f12000c08b000227d4004803906b201ca01ec03901160b0c01e84eb051a12ac0cc80af007d015601c808b058600f4275828d095606641eb870f007f188c433809909ad00ee03b8008805727dc004800316622d1420487c480470c64430400b916622b403640078016001c4fb401593e612ac05b4005804600540cc89f1003600144f740238036022c11f89f1000a27ba00ac0150bd200d200ac01512da05144f7401593da025c046808713e201bc4b6808b002a00ac07787fb06c2008a00ac08b011a025c04389f1002e01bc4b6801b002a096c3c7877b150a00ac4a280ef13de00ec043836080771fec4aa869313ea02dc052802900d6281420288cf007627d400d808b01922d4a01dc0550076006c045805517e6165c277809111ce0f0c401805f05a100ee05f86b90bda028a011c25500ae02e44fa80b70766061401f850f107212f4268818907ca0fbc04d4015810e0d84046808b002a27c44b68087192e37fc04b89ef01aa006c2b584b900561fec0778d210162005c0378c570ace0e2462488e9017227d469b802301421cbc0648bd9014a034442b80551ae213bc56283110f8a02146c3899505c62e74454805b0a96294c6c78c5901c6384c484801d0a9100564b6808713e2325c6ff808d012e27bc06a801b0ad612e401587fb01de348404580b1002e01bc62b8c210ace0e2462488e900f231ac6d8836113ea34dc39780b717b2303c127891d12f2016c2a582690102221c0528d7114a6002c5a0809300762c9c00a81a4814b023c146811d17e5025e0438756811b021c3ab89f2810f1a8c4f7406f814a021c037802a810f028400d4075811a2e5c1ab407181e2025a029c05313dd016e63581d28037022c00d8a1113e5006e00d89ee806b27bc05d80b3006a01d44fa800512da29cc4fb807103e6029c3fc8087018e016a038c9f30586000c1d083e900e203f2063c9ef000a284453989f2813f01dc55088d9001101d64f786ad011601d433b8a1113e501d600289ee80b713a4004403580b600d400489f3142200144f7405b904627ba01ac7f111a601dc45288b700ea1fc402d80c7006a1adc04f84e9033e01dc4f6824900aa13bc18840758fe2031c4f788d300ee22943d8800500e9027e064809e818f000c33e89ee813f031c4fa87f111a601dc452860d013d031e4fa80030cfa27ba051c16702d6028a01dc0350075029e3fb87aa8087010c4f8406f814e01ba05fc98713f1010600b80408177005c14b89f88173005c55540ad8f4e097419340a993e229dc4cd4017802e00f201ac0350079001600289f880df01bc4fc40a7938627e2050c83b13f101ce19c89f880cb0cec4fc4061866627e202ec48913f1016e13b89f8809721444fc4029907627e2002c83b0bd201ac01486ad000a25b4025878113d9012e3df87a90eb21c9439186b1169e25344c88405114a233c4f64029826e27b2011c9f500b62b82002c9ed000a1ab401187f110dd008e41d80050d5a008c3fd802a8047012c00b800515561ab403589f5033200ac3fc87f70f9e13bc63385f70d5a19dc025811b12ca00a40504005804600144fa40238f32017441d804b13da17dc38a89f30046236c4a1869f0f0225ec2bb800500c2086c029863b0f6a12b4098888f02160d3417d81350c1501764f6807305aa0b2c4fa89f3071a0bdc293807305aa) (ReplayFast.packedGroup 4 0x27b42fd80cf019616cc3b682850dc227d402280131485001e00189f1000e00a400d89f70ff61fc43f3800b13e9001e00280070fce27ca003c001000627c405c80070fe227d426284b70ff6005c0cc823f0956123c3f38493091a002404a81d70e6a03b4075806d0be6053c2d9400b8002023c015803a800f1fc400180211bfe008c4fb8d710016001400380010006002c4f880170332319c2778a2c800f1f9c0008d37192e27c400b8c57173a15cc110838900ae02ac02d80ad18d6011c03a89ed13ea00f40cc8c6709c2139c27780b90032215c0f687fb13e61d0401289ef000e36c41718b410f8a014427c8d871b1e24ec49b800f003200743828e1315720032007c5490d220fd40f28a3d19060fca006c7f30069002e00280010042008c4fb800313e202e44fa87fb002e066411f800b007a003406080bd018603140f884f109c2117c39a807b0122020c0138185006205fc3b6829f0066003c1d6880505220da413e400f80ce02d421887e713e60b9c036400d8002000c4f889f5017200341d987e713e50036000800313e2005c4f680b913ea008c4fb800b0ff6066411f8a61005e0a440168001000627c405c89f5004627dc00589ef006e000400189f104aa092c12d802f0ff629842bc89f5007a02e401189f700160664006800f0022)) (q (ReplayFast.packedGroup 3 0x94458851c8013001c52a40018002000c4f88017033208fc03f80090052006c00580cf00d2000400189f10016034c2fd89ed13ea302400680090052027a006c8b713e5002e000800b001200a400d800313e2066411f811504b6010c0258001000627c403f8017033208fc03480528017002400080290036000c4f88017011e066411f84eb013e27bc03089f317e600c415289f480130014000800313e2066400b808f047e1cd4020807f000e0c8400489ed04b2284c005851d116e049c4f9400b800e000400189ed13e2066411f894301a6268c08a89ef13ea096c00f40098002000c4f8823f011e01040038199022a) (ReplayFast.packedGroup 1 0xa27bc4f6800113ee001c032800912ae27cc001800113ee00a400389ed13ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884080000000000800020000000000400200080000000a0100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884080000000000800020000000000400200080000000a0100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884080000000000800020000000000400200080000000a0100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 55, 87, 101, 114, 157, 175, 219, 226, 231, 235, 250] 0x4000884080000000000800020000000000400200080000000a0100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
