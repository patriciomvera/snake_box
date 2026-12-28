import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3545a875)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13a8c4)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x720dc1a833)) (.fork (leaf 0x13623c45883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x133836)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x13de744e6)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x79072)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xc7d8830e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13365f4bc)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x17a2ec568ab)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13683c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe3dc037e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14968b288)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ea1d432855) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12e8ac)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xea1cc32863)) (.fork (leaf 0x1a224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x110e1a268)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x143856)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xda1341680d)) (.fork (leaf 0x2022043c871) (leaf 0x1508f0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x105e04262)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x122814)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13866927e)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3ac738e3)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11c63126e)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xeadce252)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x15069928c)) (leaf 0x1ee3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xea1cc32835) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12d82a)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13b846)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xea1942a845)) (.fork (leaf 0x15e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10de14426)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12589a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x14167b284)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12620c09803)) (.fork (leaf 0x1021fc3b86f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x102dfe3fa)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xcbd9031e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13f8ce)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c678c7)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xe214426811) (leaf 0x118e2a26c)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe75c738c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14ce9228a)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x4e01c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xfcdf23e2)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc4581300)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f65727a)) (leaf 0x1151dd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c5788f)) (.fork (leaf 0x13625c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x113e2026a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x146685286)) (leaf 0x1161ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xde19c17827)) (.fork (leaf 0x13224444809) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10960b264)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x123816)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13ae6e4da)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x11a804)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x139842)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee5d53a8)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x148860)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 36 3 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1d439865) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xf45e1258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2b44888d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10ce12422)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13f6774ec)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x640a813024043084)) (.fork (leaf 0x1021f43d86d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca13422843) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1346614c0)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x17a2ec5a8b3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11762744c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe5dc4250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14585a)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 37 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x5)) (.fork (leaf 0xfe1dc39867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xfbdf025c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc2d7e23c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd619431823) (leaf 0x12d653278)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f44087d)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x111e1c268)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdf5b736c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x145683286)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x18622c41803) (leaf 0x151872))) (.fork (.fork (leaf 0xa212422809) (leaf 0x107607262)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd1d9c244)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x139e6c280)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb1d5c2b6)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e635270)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xecdd2254)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf21d432835) (leaf 0x14b866))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf85e925a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11d88a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12964b276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1348b8)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14267d284)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1322240c809)) (.fork (leaf 0x2022043f879) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x103e003fe)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13766727e)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c668cb)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1298a2)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14685c)) (leaf 0x2023c4768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x6704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfedf63ea)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xc658523e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13165b27a)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2d4568a5)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x114e2226a)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x148689288)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x19226444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb5d64234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12263d272)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf05d9256)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1576a7290)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc738d7)) (.fork (leaf 0xf21d439865) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x125643274)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x154878))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x10c611266)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd7da8248)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13ee76282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc3583b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca12422843) (leaf 0x130830)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x133e604be)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3ac578ab)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x116e2626c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x128820)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c288)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xf21dc39867) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x11e80c)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12c651278)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c440871)) (.fork (leaf 0x16224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11161b268)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdedb624c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x144e82286)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0d40e815)) (.fork (leaf 0x12622c41803) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x106605262)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd0d9a244)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x140850)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb0d5a2b2)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1388c0)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x12a824)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x14785e)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 35 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf75e725a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbdd742e6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128649276)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xa213c2684b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10e615428)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x141e7c284)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18620c21803)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1035ff3fc)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x121892)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x136e6627e)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c6b8c7)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13783e)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xe7dc838e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x14d69328a)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5602c)) (.fork (leaf 0x1021e434839) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfe5f525e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11f80e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13065927a)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bf))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11462126a)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12789e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x144858)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x620bc1682b)) (.fork (leaf 0x19224444809) (leaf 0x152874))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x109e0c264)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd45a1246)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb4d62234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12163b272)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12b826)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1566a5290)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1d439835) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf55e3258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbbd702de)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126e46274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x20230440841)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10d613424)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1428d4)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021fc3d877) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x134e624c2)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x11862926c)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe65c5388)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x14c69128a)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 37 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x10a13f) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc357f2fc)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13d84a)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3345688d)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1358ba)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe05b924c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x145e84286)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x15a29416825)) (.fork (leaf 0x18624c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1328b4)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd259d338)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a66d4d8)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f637270)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xeddd4254)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfa1d432835) (leaf 0x160eba296))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf95eb25a)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbfd782ee)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a64d276)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x20238440861)) (.fork (leaf 0x14224447889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x110619268)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x142e7e284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19222424809)) (.fork (leaf 0x2022043f841) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1318b2)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xced96242)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x137e6827e)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c678cb)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11b62f26e)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe9dcc252)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x14f69728c)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x6d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xff5f73ec)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xc758723e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x132e5e27c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c578a7)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11562326a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe35bf24e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x148e8a288)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1622b41882d)) (.fork (leaf 0x11e23445883) (leaf 0x153876))) (.fork (.fork (leaf 0xd613425843) (leaf 0x10ae0e264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13d673282)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb6d66234)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12363f272)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf15db256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x149862)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 40 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 32 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12c828)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124e42274)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15626c45883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1338b6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x124898)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13e675282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1ec3583b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x133e6027c)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3ac568ab)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1368bc)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe45c124e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14968b514)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea1d432835) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfadee25c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc157b2f4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12be50278)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xee1cc33863)) (.fork (leaf 0x14224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x110e1a432)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12689c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x144681286)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xde13c1780f)) (.fork (leaf 0x20220438841) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x105e04406)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x122894)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1386694d0)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738e3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x138840)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xeb5cf252)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x150e9a28c)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 35 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ea1d439865) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d8aa)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbd5732e4)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b8c6)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xde19c27847)) (.fork (leaf 0x19e27c4788b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10e615266)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdb5af24a)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x14167b4f4)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14620c11803)) (.fork (leaf 0x1021fc3b85f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1035ff260)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121812)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13666527e)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de39c678c7)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x118e2a452)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe7dc8250)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14ce92522)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 29 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4f01e)) (.fork (leaf 0x106a0b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12f82e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc4d82302)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12fe5827a)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c4f897)) (.fork (leaf 0x16625c49883) (leaf 0x2bd))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x113e2043e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12781e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x146685508)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xee19c1b827)) (.fork (leaf 0x15224444809) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10960b414)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x123896)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13b66f280)) (leaf 0x1ee39c53867)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb4561234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1398c2)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeedd63aa)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1488e0)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1d439855) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf4de2258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba56d236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x126645274)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e27c4888f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10d613266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x142854)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134e6227c)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x117e2826c)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe65c5250)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14be9028a)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 37 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x85)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c868))) (.fork (.fork (leaf 0x10613f) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619431843) (leaf 0x12de54278)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1a22c448889) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x111e1c436)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdfdb824c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x145683504)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xda19416825)) (.fork (leaf 0x14624c41803) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10760740c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd1d9c336)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a66d280)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb255d2b8)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ee36270)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xed5d3254)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 24 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf8dea25a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbf57723a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129e4c276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xea1cc2a853)) (.fork (leaf 0x12223c46889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10fe18268)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdc5b1360)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14267d4f8)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15222414809)) (.fork (leaf 0x2022043f861) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x131832)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xce595242)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1376674cc)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac668cb)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11ae2e26e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe95cb252)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1468dc)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x6a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xff5f725e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xc6d8623e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e8cc)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc578a7)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x114e22442)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe2dbe37a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x148689510)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1922a444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd5da4246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1418d2)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb6565234)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x122e3e272)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x157ea8290)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf21d439835) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf3de0258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb956b236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643484)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x10ce12266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xd85a9248)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13f677282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2402803004003004)) (.fork (leaf 0x102a03) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1308b0)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13466127c)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1722dc5a8b3)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11762726c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x149e8c516)) (leaf 0x1de3ac678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023c470881)) (.fork (leaf 0xf21dc39837) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11e88c)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12ce52278)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023e440879)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11161b434)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xdf5b724c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x144e82502)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xba1540e815)) (.fork (leaf 0x14622c41803) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x106e06262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd159b244)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1408d0)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb155b2b4)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11de34270)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12a8a4)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1478de)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xf21d432855) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf7de825a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11d80a)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x128e4a276)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xda1ac2684b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x134838)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xdbdb035e)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141e7c4f6)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12222408809)) (.fork (leaf 0x1021fc3783f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x103e00260)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x136e664ca)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c668cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x129822)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x14d693524)) (leaf 0x2023c4778b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 41 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x5b036)) (.fork (leaf 0x1021e42c839) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfedf625e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11f88e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130e5a27a)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x114621440)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe25bd24e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x1448d8)) (leaf 0x1e23bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15226444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c416)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd4da2246)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb5563234)) (leaf 0x17e2844f89b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12b8a6)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x156ea6290)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 77, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xea1cc32855) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf5de4258)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x126e4648a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xda19426845)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x140e7a284)) (leaf 0x1de3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11620c05803)) (.fork (leaf 0x1021fc3d85f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x102dfe260)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xcb58f240)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13f84e)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba354668c5)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x118629450)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe6dc638a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14c691520)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 33 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 29 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x87)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13d8ca)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x13625449883) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11361f26a)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe05b9370)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x145e84506)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0xea1941a825)) (.fork (leaf 0x18628c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x108e0a264)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd2d9e33a)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13ae6e280)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb355f2bc)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11fe38270)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xee5d5254)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1546a128e)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 42 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0xea1942a835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12e82c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13c848)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd219c32863)) (.fork (leaf 0x16224447889) (leaf 0x15787e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x110619430)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xdd5b324a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x142e7e4fa)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043e879) (leaf 0x150870))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x105603262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xcf597242)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x137e684ce)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac678cb)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11be3026e)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea5cd252)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x14fe9828c)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x73066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xffdf825e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xc758730c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xda19431825) (leaf 0x13365f27c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1622bc568ab)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x115623444)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe3dc024e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x148e8a512)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1622bc1882f)) (.fork (leaf 0x13623445883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ae0e41a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd65a5348)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13de74282)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11b806)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a844)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1498e2)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b02139c273107514e620883fe8a6f20f439d87228a6b1eac2a885258f8e1e6a21cc3170871146e1fd8840898309ec13b82ac80db01b4260883a8a2f0d341aa809b06d20ac224fc27f093d145637e826f0e01144e41b88110bf113f616e85d30a3e146227cc0e906ad138642085d309bf1fdc3f344dd9062081c02e80a489b716ec2e084a089b3081c0b681f889af14bc2ca44d585ba147c2aa8518898b05840fe44b78ce61bf2259c1fd111207da258c70311aa1c02257c6c511a61b1a255c83100d2081c05244a98eba1d7c15744a78d9e1b3415a44a58e661cf442644a18e161282251c72b0e4e2132139c2730de6128638782b4893f09f4156449d8b3e22f42cc449b90021fdc1ff41b7906e06dc43981b284e720ec37782730de5120e418830d00be0282240c2d905ae0ab221bc437107911fe15c82bf056111f66538cb6875b0eb457e447b875a2bea23cc3ad15f111de1d68af688eb0eb457a43398672283a239c339141911c619c8a0a88df0ce4504446d8672281a1a3c347140111ae1a389fe88d30d1c4fe4467868e27ea232c34713f10e561ca89e288c70e544f04461872a277a22fc39513b911761ca89da88b70f7c4c5445987be262222bc3df130d11561ef898488a70e6c4b443b7876e2562228c3b712ad0f561ea894a87e30f544a4437f92760fc41bf892c889f0fc4494444d8e5a20f2224c6770ee9111e41e84378e761c7221ac59f11621672219c83100820282217c5290b39101e2d185210b01020604082ac87db0b6c25d84b487af2c4433d8b12875b2bc40008af287571d843b182ae824b04942c1402d851e00b414b439593ae0b744ec434793ea27dc075c5350a6e20dc075883e867b279443689e68677284450981138226154c41a433994060b84502400b801626cc4e1400b880e0cf41ef898d07b625fc1eb896f076e257c1d6833b068e0e541d58339001632d465988ee8017002c47e43398672242a1d5c3ab12290e561ca8922868f0d1c499433b8676250a1d6c3ad12a10cf61ef83db07360edc1ea899f134226444c5897b12fa25cc4b5895912960fb41bf833d125624b4493891b03aa24621f6c93b07da24da203c9a313610fc61f88917056e24621f8c33d12350fb627c883287bf260416f898287b70e6c1eb896c87370f6c1ef839b06fe0cf449e893f126e24ac4968927123606ac48c43df87aa25321edc3b712b50f5e1eb83d5075a253a1ebc3b712b90f564a28003128d0ede4a982db12a90eb619d839b12810cee1a3833b12610d1e1ca834712410e561d5839512250eae1d583ad196632c447643ad801623ea1d5c33912110e6e19d837f125d0cee1a3833b123d0d1e1ca834712210e561ca839b196232bc475439b801623e21cac339120d0dfe19d833d12390cee1a3833b121d0d1e1a3837f195e32b4474437f801623da1a3c33912090cf619d890d067a0d1c6558ca911c90d1e00588f2867b0ce4480433b86760cf46568cab11cd0cf600588f48677240c19cc82d11fd002e41488f080130024455800a86330024454800a862f0024453800a85cf0024452800a85cb002444e800a800f0024446800a800b001442e800685c3001442d800685bf001442c80068007001442b80068003000442a800285bb0004429800285b700044288002856f00044278002856b20bc4158848856320b44148846855f20ac4178844855b20a441688428557208400542a78fb2002a152c7d500150a863e9800a853b1d4c005429b8ea2002a145c68d000d0a263458006850f1a1c00342738d0a001a138c683000d09be340800684db19fc003426b8cfa001a134c65b0005099e2a3800684cb150c00342638a7e001a130c53d000d08fe29d8006847b14e4003423b8a2a000a11cc4df000d08de26e80068467136c003423189b2001a117c4d7000d08ae26a8006842312cc00142098962000a0f8c4af000507be255800683db12a400341e9894e001a0f3c4a3000d0796250800683c7127c00341e1893a001a0efc49b000d0776241800283b3120400141d588fe000a0d5c47d000506a6003847b0009069e00384790009068600384770009060e00384750009057e003847300090576003847100090566001846f0001055e001846d00010556001846b000105060018469000104fe0018467000104f60018465000104e60048461001504de004845f001504ce00484590015048e22b800882070f5c004410184e6001207fc271000903f6137800481f709b400240f984d6001207bc269000903d611f800081e708f400040f184760002077c239000103b611b800081b708cc00440c384620022060c22f001102fe0808004817b03fc002409b81fa0012049c0fb0009021607c8004810703d400240818186000203fc0c1000101f605f800080f7021400240798106001203bc081000901d603f800480e701f4002405980f6001202ac0790009014e03b800480a301d4002404f80e60012026c0590001012e02a80048093014c002403980a20012016c04f000900ae02680048053012c0024027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x20ea037c4d3105a01ba3e4c00104811bce379883a895b000c25644af895e20e2364c6c910711b1636288388f831c8c41e47ad8e3e20f218dc2dd01890ba6174883a85db0bb441d42ef85de20ea179c2f310750b96172831a8a930b842a4479d85b6016a04fc09f106102a605488308143028441840a3814620c2053c0a7106100be15b802e84eb001413a435986b220fa1b0c361107d0d7e1af883e86bb0d7441f43d985ce0f62097c12f106904ae095883480af000c02b4127824e20d2096c12d1069146616e8518836306c441b41b3836620da0d7c1af106d08d60038234836b06d441b471d8e3a20f22bfc57f106916062c088348af715ec41a47958632208a3c9c00910491e463f288408f1f1fac420478d8fd221023c5c7e710810fe61fc88408a0b1414419450385b612d227fc4ff10651406280883288c3140c4194457906a15443d5857e87ab118422b89cf134620cc4d989b9134e0f544c7899109df13bc41e44579366115a32bcbb50cae2eda094c12910690a0e140828305591dee2e184a08eef20f438e4773948a16ac5234591873e0ecc3df859086530ca4156442f8b4610ba11ec49d047a169c15a476f80920ac23b6c7bf0f2d1b36366893888af115c4de4413882631ea3b4c41318f11abe35789648d531aa44ba475d8f661e7a3a9c03d00960a423a8cc5518ae1d441e9883e8327063c4378192877b0f3c1de884a8ea331543e08c568e9f034c05f81908e972d941608b668e832a5c3078a988e732ed43888bb68e6f1cfc4194721851e03dc148471b8b6e056c15a800505611c6656b822315a91c4e5528aa7152e2a64545888b15051bfe5b286d116cd17e62fc8836879b1cb43948279051d0f1e1e688390f9a0f1c41f46fb81d20d7a37cc2970def217c14946f584a620ea377c837036a06b41af80530d211bb63fa87f110991bae3fb87fb1076094c1a646e3907a128c34446e18f8e1e5a367c253083e0d32328c70d0e1221322b4c24f06d20d422b3c8310152217c052455984a6103c1a64513906e13442894109879604241cb45558aaa15641574223844620dc328883289eb082c0fa44d7830205fc156448589a213fa22cc5330b29114e08881f487bf1efc26b43db81ae06321cdc2ff0e2220ea159c49709320acc41c43958ace15a4157435b864a0e7c1a6434786b620fa19ec2b709090ce62b1855d055d0b165b282c516cd023e38e883c80170cf43678339068e0edc4f9839508b2114c005839b07b60f7c4e989d5134613d44c789c512c2023c41844f592d225f43708991138e25cc27a88328dc3262c4bc8989133a26b44d989be88a7114c4cc89a3135511664d18459135a270400589d48d9f0cec50e433d946228bc3678a1f067a2882367c3b713de11ac23984638676286a1dbc4630d9e115c4e083b708b226ba367c9d108ae26cc4de4457876e268c4d543d586fe26521dbc37f08a6266a1bfc4570d9e1b841db83d50d9a0dfa370c6af12cd1b3e35489768d9b20cc49b849912691b1e571800715c91b0e58f800516411af641e8be70e822f92210cc4b07663132209c42118ee104c63a44218842210235dcc970632326222dcc9f0012328222cc453133a116c35483db12f5114e22c86bb0d5e114a35dc6a912f11abe4b0883100d6258a1ebc6af16262c441eb825f107d1abe41c8b110cf22c4a356c1bf031e018c41841ad835a20da355c31d0a2d1aa64b884d312e51a9e15a82df05611a96294859a894f182c30484a68d471ea43cc437398560dcc61641ef8b3208f40f782b4847b165411e85988d430b5416582b08d3f1f94420469d8f3223143d043fd87fa210234dc841101a1d543f24699906a04441d2812a8afb15f441a4697852e00b41aa834d01fe026c15846958cee1c120b2c16500b51a4e1d0832706991a461b4836b05611a36044808b055908be4198503045e13fa345c47f05211a26390883c8d0f06fc15846858f561eb4129828e8d0701a405046818e321c6c15a467f8e4620f20c6c18d10ca064229ec0d10a7919f61b580d106a519ee08384b28cbb0d84438835a8cb72e2c36f8b8c8c2720f438f442198ea31dc21087f9107518463098611109919662ce88af0b35195e38b8715056919563b087988c931d643ab82ae8c3b1d1430e46479496298231cca9703862a6231bc54b09ad18d633282b48c5f2034316c6730c531c1445986fe8c4f1bdc41d4621864a14e229dc6770f9614ea30fc705116a1c0a30ec6531049180e62f82e718c117d644281f48be730ac61687870f120ad22f7c2b50cca1bda2f5c73f096117a62a8879c89a7134c41945e7970e2e722e7c5510f8e1e6a2e6cbf105ca2fca2e0c7c70f4516be64085ae8b77226c1ff45b5864a0fe218bc317191516be18b8c8885e30bc441d452f8a9614bc27e4587863e161a2d6c77b107d141e28385048b2707dc44181f28a0f22bc28345918aae1e7a2b6c56d106d162e33487028b0f2104216853885e30bbc44882f08af316942ce45778b4a16a4426457598560db4616442198ea108463b4317990a0c5c64345738bc6178415744a989521f922b6c80f0a6617e22adc5df0bba0aba2a9c5510f45151e41b8603119a17ea131c23704c60ad22a2c67b107d150e11c82b48a83200c405884c8a7f19bc360453d86a222441a945399082059c29c453b9072)) (q (ReplayFast.packedGroup 6 0x15443df879a91bb29d4545453b892e14ea2a1c83309a21c0428a85430a090efe1b283bf06bd2366419874711b1236e25082b50cd21c1246cc83309a2125c27f487783e621dc0fc45ef847a20d2133c26704c21802139c83b04e6128425f85ee91af21040b6841507f1234e266850287770eec1cb48d18aa2159427a88349193080c10d84b2918b080c10c81f8918320dc29984d1103617e245fc3a5007e0a3a152c29b109a0a94153879a916f18ac2a68624825f20d4095886b025d0f1e1e383c308951ee605d80b91095043608682ac8b531ee42d485988ecb087c0ff41ef88961b1413681ee890f121c19e475b86460c8415643378eca210419b875b107d22ce0648105063522c62b086838f8e1e5a261c291111e0a5225ac62b0aae1892194c4c309690c9e1938328844f20c41098682843b0874113884a915703541d882530d9e227c1a548a9848e1f22453c83b082a018417548a59062084c02e80a0913b092415680cb065a05f444dc0e306350cd619a8333055921d641a83b101aa049c43a8128912305140a482b0911b01a4175488584a620261d8828e9003103c201465d8cba20fa0b2c05d02c91cb62728502861f1cb4187883a8ff720c4054886701451fe603280a48d5f30bc35747f5981630823f8cc0b183911e66008bdd08f11fae5dc8bca87af0f5c5d547e997222eaa3f3cb9117491d365b58b7e8e632cfc5aa46c7967e2d6a361c6c70d851c6e54e8ab08e332a7455b46bb88ba2a1a353ca71150d180e5388a8c8843108453042d585aa28f223aca25147911a616a8a3688ab289451b43d787ae20245c943d787ae20045c043d787ae1fec5b643d787ae1c645ab43d787ae11542348475160d0f5e1eb8b4088ab180c22a87f91591180e23687f5156511b623287f1153d119622e87eb1511117622e87e914e5117621087e714c5108619d846d14990cee16a846514710b56210833b144d016e16d808900be05dc02d42cb85aa1b4c36b82cb0d4d113e2d881530e350c563a6873080e30c54038437f86fe26e422786bb139910861bf845d0c0626ea209c4210825205e40b8412904710844114883902e208a438cc27187521b66148c3890c7309c61c485f980e305a42ecc071829216e5ea86a890b32ecc5e3485797622f1a42acbb31789214e5d88bc490a32e1c5cf484f96c22dda424cb6316ed211e5b18b78908b11dc5a543ad957a0eb2421cabf075920be54a8aa8905b2a4c554482b952a2aaa414ca6914f9002e0058a58904f002c52b437f904e0dfc4cb4827932626a222dcc8f08b511ce646845a88d7323c6494463991a324a1dbc3b7148111461db8a3e80170edc0058a4287ab114451443b7904e118c239846b07aa0edc4f8482788a228b2412c4511455116e648845a862f320c18b441398e6104a411cc7108251da66378768904331b43b444219892108240bcc4708411b3662286cc9027310c36646af98821aba35ecc3f0d5d1aa65f186a888f72f8423d45cd97be173435e8bea8b9b17345fb480996fa20065b487fb96a61c661eb8b3c88ef2c3423b4471961611c2237cb0908dd1b0e582846887af11d438c86c316060f5c58a46c38d862c8a38ccb2f16610eb656883ac88cf2b34233445f9596117a363cac708a911d63fc84750d8e2b1438c8ad88d8f1b1c57347f9955e1fd654d87f1950a1fae53787e994be1f9e524846d946a119619d8a2288bb272c227433b8d760cec236846513d2272422e433b8676285235dc9b70c07264c4d243f1924e0fc223ec92507e1116e23e845b0d76327222dc45b194911f623e86030d76326a301c45b194510863018c5d0842314a301c60318cd1b363668c5b08423142366c60318c91abe3578c590842313a357c60318c51aa635486bd17dd1aa62e68bfa88f711ec35e8bec88f717345fc447988f21af45f444798b9a2fd223bc47708f20f5c58e44798d862caa23bcb2f167111c6238847707ae2c6a23bc6c3165111c65978b3688df11bc23883d7163111c63618b2688df2cbc59a446988d211bc1eb8b1688df1b0c5924469965e2cca1d6c3ad08d21c6457044698d8e2bba233c47b08ce1c6456f44678d8e2bb222fc47908be1c6456e445f8d8e2baa22ac47708aa1c6456d44558d8e2ba2228c45108e20f544f6846888a30cec50c444f889e11bc233845f13d5113e19d8a1687e3115435486af08a20fc422786cc8fc3010441847db97b62f643ed8bd9061e2f6a3edc44d10751f6610280d50321197e00086710cbd1f5e08884f4896b0b6c25c84b4897b0b6c25e84b48d4b168c35246f58ff61fdc37a8354818b0b7419180cb0189059616d81648a7b0dac29e42418002092419082408fab0b7408b80e501891f4e00488248c3b002430e453b8a7620e23afc80d107e204440984f9106d101e20388348453088c11444c5840e1312391c5b102a6271c4e2850b0e3602c4418471f907a1c7c45b8722880307d443c81f881ef03dc07f835087f72104200888907f514be3af852e810f0b7c04343ff87fe21021fbc3f710811f36200884086af0d5c41f46018c0220da2fec5fd106d17fe2ff88368bf717ec41b45838b0620d2175c2eb10751dfe000865e8efb1dfc41f47798ef220fa347c0050d1d1dd63ba883e8d831df441f444b8d8220e218cc31908950296052883089c70b7c27146f18de2) (q (ReplayFast.packedGroup 6 0x2bc05a869081fb03f41584191831601cc0c849dd906e2a043a089db95162a824ecc41f00d206524ebc14902612756408883693a70eac3bf47d38ca61f4a343c1bd0d0d27462d185270b39273e2678502939b0b5c1238277126d272e01a828e939320f427689628e272a9c3898a811515184e41e87290c2526ae0fd886903e5258e41e873f0eed141e28388328c33258c41e4545952e186454c425f84be1512345c39f0d150de61b68379107e0ac43c389aa93870c2442547538e421d4c15849c1932e30424dfc0e7123126f627984f1055d26ee41d825110cd26e639d86fc936f20443f646f7873e09e423f86f70d2d219e41d82f310ce0bb245ec30f0f591de641f877d117a1de2035c06b106126be41a83a5135d26c62e887f70fd90a4e01d8292935f00fc094468b84f21a2a4d6c0cd031526ae00182b49353026c1a349a784a61a5a33ac6730ce9032606489a58426062a33ac67506ad26863df893a933f00ec14846958e761a524cec6730cea0d82494c03b056113be277883291a7139c46943bb901e1e421ccc0a100b2028a0adc63f1251054e1cc83ba82572914523815302b60ac2042c129010a04aa049c18b0126063a4afc24d052d225e08082b090b7191445b45b59082103c2da467986d2093c1a54037906a035401b810f025112a6420880f0951097e33c825f107120964d9837e902f0a3444b82948fb71054175447d88fa205a3a8c7db10b511e64af87db08f11abe23e86ae8d7b11f435e45cd8fb61732361c751104911be47886c288db23c423743f18ea20fc42368ab688e323c4238484591e22112228c75108a10f563a883d485ab0fc43a882d4876f1d441db46bb8ea20fc435d44658ea20fc4232446987e21d44234499b87e21d442368ab088431d441f8842086771d441f8833a86ff1d441f8837e88bb1d441f8845d151920a6005882887af1d4447883f107ad220e23e8882882711f4209482388fa208a366c47d0d99204e23e881290bf257c42f485d92be217223dc7db08f51aa63ed8bd70d5126664af8c02932f257c602499581ce0c6a4c9c83d09ce1c724c6c2b10d2209441a7498b825200ac0964989822e04641564987907e261607481b49307047c09082ac8c3718e455246198c36186415a49818c8a158431248cf8de2233c3794875906a00fc109887485972d941658b6692ff00d4050497d806a130a4bdc839092e1f2c2254979952e074c54c4977857e00ec14a49758f7e20fa4b9c83b00d2107c17449719082176c408879092df081c2004601906e203c299860092db19142cf496b823625a610f81fa92cf0fc43a8833b0ee6191a4b2c2bb057a212a4b1c7290f59219641880a310ca029a4aec0d512b9089e418803f061a089a484c41f1211257601f83b1026105ee2e585d1106e05ec10f81fc92b720e43a58b72918f0c5c41085af12b9209e208816d031917e62fd88c70bf1002e3a8882712c628cc4b0895b0015258e228800a92c3053450f495f97fa0cdc5ff475193ca035c4f3447d8ea220e43e38c5687e30fc43f0847c92bb325422d495b87aa0eda4acc4e70996140a4abc11112ab0f0c1cb448789d6124424349539062022c1058033014125463b98a20929f0f0c1ab4943906a00cc1d080d50251010e08789428063010c018802e860f0c1c188884a929b0c3c38f433d901e1d543f64271855e0ce42758491067907c613886c083ab07c40ea82ae929702343d6494989ce13ac1574457906a169c2a88456928f0abc324853109a92516408881f0f99250e019802e83c7078c0f48500835707540d584fe8a0b14140f084fe92832104408878c927f20e43e38497067207ba49ec3c5072d24ee3d585529273092c49b48f590721f1c24b844a880f20d42a884068a470abc19c852311e924de12d87c8926b040418282b09267168c294859684e309c43ba40bd817a0ac2498c5a30a4e10d2497c80d12350b0e16182b0925b10b42014407906a168c2908407115a160a12ec21f04b924ae2d182b4925316942cc49279022249626886fc8f6330d461b85751832307a330c6610efd0c5618a87b0921301a44844923983e30c2490cb9517522ef21bfc9a306fd247e5b7891d96862d622dfca450b7e291a014c0a5005202820a6ca45029a291a476c8ed1071246e2508629096219b426382b491eb0eac47a4919907e0d1c449835e922f20d429085bf0b01245641c84970e8e07bc489c70f098e1c02488cc0d183d243e30b82b48afb15f42bf460d88b214cc306490d948a16dc523490b94da29d2484c0d50315241e2088402920b2a5c30b8a988d032ed43408bb6920703541a94235815a08d2480c17502ee0ab247fc16902d60ab22e7c7ab0b9d23f652285b1148d23ee4068431107d239e1b388e691f31c1411986fc8407083c101884a847f20442688513047e17fa47bc5330f7e1164306c1e30b39181e303860c87b3125c419406d80da0282058c9c7138a02c405b82b082a305441ec48f5855e147428c460d8c1a2132479cbad178123c657f82551601097608d81f283cf09743e441df83ce077c28048b5916a128438048b5916a132446d48ef8f4a1ea442648b989121eac2d3845788ae15f645c857c91db19dc3de86c891d70e6c15848e98f8a1e4a473c365109523960f281ed0a01238e30582b4877f0efc41f48df8f56) (ReplayFast.packedGroup 6 0x65c07588770a320f6c27e883f09aa03ac1a38357017e27942a444fd906a20fc2fb80e108fe0ec437c43db840e035c0c5809709b213b44b689810d1215ac1878835007e0a521dec3bd097a06343f1847f0df20ecc278834506c10ef63ee883d0e7e20c441f883709fa0c3c18983090d1213bc2768949118a0f6c1de883f076613c41ab80eb0a050ef637c847f01c20d1c1ab8371077913f63ee8831107e13f441f8837057a0aec23f80e1068e0d5c0da8371079e13c410c820312ca0ecc18c44fd8df20a541d9803f09e220d41ab836101d621dc27e83da8fc720fc07089a887b720fc1ed818d0a3203ac1a38357013615223efca2d107a1cfc3b187df0fc60eac4a484cd11a61a2436e870090ef20f439f883112921a2418789770d211f7641e87290e3d17de41f834706ae02fc2a4c4f108fe0ecc37c450389fa140a1f6c5d507d906c607581b089e30f0c3cc44bd8ba6175415741a38346222c41943958a4218242d18548867b088c32084d88347068c408883d000220cc27584e70ab60eac3f641a383460fbc000833d106620f427787dd09da13ac27382af1062136429682230a250d6e18989c2867b0b5c41d8833107a1cfc26886890db628420eec0ed01ea03541d8834c834720f41ee83f507de0b5c41d80010346154441a835b09de077419e83ab09ce20ca19ec9b701aa27b40ce833d10ed0d6e44588328347068c418433d89e20e52149c5cb067907fe501883e8347000407a80f101de03b416b883d07de0fd41ee83e70526204441d82070bee12f449f8a49107a17743b1852d0a32035c1ed834d033a068c1d988f106ae15741ad83850e52252c0ff493f855e28b441945f790721cec21b84ef127e20f421b85f7137924fe20084d91066088c489893e945b20f4275888a812f025c04a829491e31f441be879e8bef20442ed87630fda23c42fb851901ae28b41a64503876220d225ec9b7075612f441e84eb106512f64458832852720ec2818755107a20c426785df149612f44e784470c320a4c41c4503907a133c2ef88110fda292c28186e70d121cfc4194a0387a213a2149c9e3107e081c5248a03031611fc0d18347068a0a4c3484a4b89ce20ca1adc35b01a61bda524c1bf00c62812478c83d0e76284436d87c090ff2b0c10b8ac0876f23c41db862114750ede1db8a528c432914523887f14650de661583791859142e285850d056913e6440818887771d541dd44e9907e10b427c44e58c422102043c4e509d20aba027c05913ea013c04348c38f42230c3cb431b89ae0cac18d414d944211d441a8a4f14a2053451984548beb088c1ec859883ef17d40fb4a4389de1c72520c3390b291d960b08764947f088c10f85fe947b173439c8bbc8aa71f1c2a94a39840e1a340fa4a378f7e24ac2a885a0893312644194775907e14cc3df8774946b01a40c5499789420ad43368704919b192c22c488b907a1cfc38e482f952e073c54c482b905e20ac54b8a99151e2a0c4458a8087f70cac20783fa83ff081c0b681fe8c6f1f2c31b485f90821e2c466878e8ea303343ea46ef8dde20fa354c75110bd11b6354885e88bf117c236445188a2294a478c3b714a9217e4cb885e88ef265c609447188e223c423b8b4c946311c45a4481f88e22d1a092c7e102491f461e987bf107d10c640f8431106d0f4e1e987d11071085e10b8830926f005449b4a2f8f7e1d5449d43bb908205bc1dd49878976234a224c449107d223641d841f11191f4e3e287d28a9f204441b880d11f6261a243c54f090d2576109895c847f08fc41b4939864224e2468c56111a128b61cf83b1076620d42ab87988df720fc21686fa928f05644a349cd866627321bcc37b06f1233e467883a8087022c02144758d8611d2515c2230c8612ca3fcc7f9106128561d98a14939f17244e7408d811a20f439f88328bf317e441b4a29901a1e3a513c3af074e212a081c103109506de408880d036e20fa512c841088a0fe223dcbd108f51386420876309c1288e24b8594943b0cdc3aa83f894371334258402f808e00ba50cc3b50631285e4188035014d0b8e1d58790811b0b8c03c808c926f0cd449b43a9875228561b28354942721043fb85cb128128464088700941f1d544204a0d907223d4337893e811b20c438e808d0955166e2d3859a8f2b1ffc3ca459f83d207842cf4a0b8cda23dc15a49ff903627fc41f4a09875626da503c34f06aa035c1d9857a925b05e44964a0582da280a4dbc7f7136d280e103818e936f172c4db4a01928e0aba195c32b065a0ab24ffc81f10220fec18f8840939f12ec4e7494782aa04fc2e3894690bb1d4442e49fd96762d0a4fdc89905a6212a4fcc33b0842191c0a68a3293e727cc39c883a809f013c029818e93ef20c4031856693332ef42e6c999179a17324fac07500f6063a02cc05900ee063a495c5a712551dee5228a470b7e1dea2ebc5d90bae0aba4f9cbb5060a2eda4f8c021003e02c441849ef907a1d0c38e45f38aea17cc41f42d396ca0b4c5b3489996ce0b3c5b247eb96ca22645b344798fd611e24f6c18d106127ae41c87430d8b125c36249e989e613c432449e790661d0c27f45fd8bfe22ec2fe49e587a60f0c3d585510f35278e41f836b01c224622aec55d0f7e1d643cf44498f7a11224f0c10b021e0ab24efc7bf016b0ce43cb40af91ce)))) (q (q (ReplayFast.packedGroup 6 0x26aa508c63b0c9a23ba347c7870d1d27e651989f8923f2d4441c8b3b0e96247a4fcc46913f1280e41c896b106d27e63238951096116de3a487928b6316c42db82b491f723ec216878e93db2a5c0e98a98922b1cfc3924211906620e43a3849709fe084448a499b85be0ad248ac839092e1d1c1178a0c8ae315c42cc478587860f1448a4201840208640fd47838f061e1442646d38da60ad24b5c6770e8e2086268881b0df9109e41085ae859f1f4421382cf13d5109e1e48964880b2104202842707fd259e2028409109512c64b584b113f121fe4b584b112cd1d365bd874c87e312c44b583f090a32dec42845e796f6179a16ac4b105a91aee258896b0d751196258896b08c911a62588468905312c44b5899a884312c44b58420867712c419d437f89620dfa323c96b0c8d11764b584b108b91c4e4b58828801725ac0058a6914fd0f5e5bd896b096221fc1eb43178e260c5a2d7c7130b5d27965bd8b8293a325ac53349cb92d62992471cb7b1709221e3aa880d0f1e108c1a647cd90821f3444383f88c13182447149bd81aa10441a649b78e8e23d2463c7131046231a4d4c6391501027e01f809e93232a8c53686a683df08bc0f7476d8eaa1db22ccc4970f8e166238cc71908bd032e41a803f0195090e158847f04860a52065c835019604a61d881288b23033427e44b5820202fc15840fd8c86171425a404980f2012407e43d390660f4c1e183c510721d0c24b8645045e16424c7c3b10519260606a84fc8fd72d3c3f58b508e271c4c41f8c7d103a31fa389cc7d086231fa307ca910e25071e30781c7106d074e0e981cf056125b6065889a92d7296c0b78a5c8c3720dc5418a8f0c3521de420887707ed253e1aa886f06a124fe3438192921700e415849039382308a3f0c7e1051d23a618689ca8bd31eac2f447798ac21db208ac30d0ef1043608a810c91b31c6c237468b856200ec34548d584a6103c1aa48a184a60a5a3bcc03b05310a2613682890ef1071654b81c515310a2e1928411114109be137828b0ef123464e389c50a22143c42647458e8a23a2466c77f055d209641284b1931e13bc4c8428794ee2a2c258426b84d60a1c3bc48c5892e1d1c36548c1907a1ca438f48b18e861b2a456c81f16b922861d0890290ef22841fe41cb88fe072c4b2476582361d923eac3350fa916b62d688d50d81216e41b864b1181114e102816d08a515a6127856910de0d52421c2b104a2145a350cb650d422d9a3f1c45f15422ad23efc3f507de07d236bc94913dd16962d287908d2f032c1a6407585d601d417945f781ce031222fc87f08bd11be43f846e88cf21fc23345ef90fe210a1d6c87f0759174e20f80d50696227c1a645d1881e0c7c1aa45c39022172c3c845a591961e3a2cdc30f0e3d07ce10f81f28b2320e43a181ee8817102c18c4583888a097205ac7c70169137e26f88408ae7035410288ff00c2062a2b5c15902aa125c520454981a60dac1a94503954a1c4c3a0890a89fb107c0c5448f891e166a12ec96b10d20972279ca450b86291a278cb650dae2d9a258c6391541126e46c864b10651036206831887db125422543798c9614cc30242c5985630b43c4837885872d945b382c505850f7e2c188ad0b010f7648988da87b7123c2d38598877b274445a4385861e1ca445f42b3907a13cc22341dd800a0ad20d8c5d110b5068e02c89f6824b12844cb84c9096103c604d835481df124446640ed929e20fa067c5a30afd025e0e081bb1095020e00082d71076020c3ef88328107020c3e3800101ea03c407682d71076068c077883d07de0fd441b84371062025c29b87290e4e1cac18784ef07ce0f743cb87a30fae0ecc41a828f0f4a1a5c1a68a49019e15040d884eb1065033e06b8631019d03be41e83ef07ea20dc21b8831012e14dc39487270e560c3c1ee89bd0ec61f1c45887a3117e0ecc41a828f0f4a1a5c1a68a491362147c3158541019f1694092409789de2342041c83d10661cfc1de8689061e000407a82d710760fbc1fa83e7012e1d544068a2d036220c40778839034620dc1ee80ed01e2020c52481dd05661a5a041c833101a20dc52480830aca154419c89ab106a1334111803f0a0a0a541ed891a81071efc4bb8755106e020c3df8977101a244c111821f070a0ae423f868705c2063448d80cf0306122c2f743858f7e1d5437c83b3073e1e7a041c9ab01061be41d983850f3d0f6e170847e810720dc15c847f0d0e06d4041818c877b000416b883b107a0fbc1fa8097101a20cc39f883107ba13bc276894909ce25bc26c833904461efc1ef848b123610bc0ee88348567164441a41b1893612f43f640ef812e0f7451781dd1069025e0d183e707ba0fd41f782d7107603b407780f101ea000441987dd107a1cfc4188837107220fc04b8837106620c40d888d1067213bc26683ed149106c641e88331062018c41b81bf040e063c0ca80d7056613bc525894909d6159c1d585d30a3201440d842b3906620f439f871c812f025c2b088d10aca15442778869135620d43448219044200fc1878295143211fc4b280e106e20d1a04bc7df145a1f744188837107220fc1de8a2d0fba20c441f85f701c2065c23f86f9076613c41b082b30ae612f410384d9012e0d140c542b3907e07fc41e873f106217dc070847f0df20ecc27882b306c2) (q (ReplayFast.packedGroup 6 0x158c1d541f18d8207c413382b48e6b23fc51c43d987b2279a22dc83313661cd218bc31708b5295e277849a8a7720e43a3853a94ab20e433b874712f5294e24b822e8b2b19142ca4a5194622d7222cc6410abe124422c4473810a0ac2231c46308e5142e4ee838689c7271c28589c4897f12fc26484e2949f228c1fc4a4d86fe1152525cb5d147b2dcc4e84969820e25a20c7c41500d2063a3dcc9c70f722712414c7e914791ffe5368a750c061ffa2dbcbaf17810b3640c85b6858f29b423288d9135220a20e5c097059a0b1a0e4c1cb03922592227c44f1489292603181949483278425949d3939a120c15645b1948a16c452348e38d1a20c218dc01700260c6a3eac17f00261f522b9c015001a15ca3a8c14102ae274a2f7c32302d21d42238c5ef08e10eb61d68470908b17bc422446b875a211218bc31708d5118e18b846290a3238c4284a0791c62e6a4e8c8e31731114622889d0876f0edc4e844679576119a4e5ca51139526de2cb8a068daf1b5c41e43fb87f62102291c4bd0a4524de4db88388b37166c41e48f18e7e20ca1f6c3ed107106c627681b08e8b004449b45f5843e17d20bec32d02f91c6e329874487170ecc4784287850e0e2a25ac07b096911be38d846e943b17343f48bbc8f9b0cac3e64a0382e601740c54887938e271444380b08f071e0c61647c997822e845d6425784ae1f22414c82908dd27960d680530369231e5508718850f231c14342c7858e1a1a22fcba117510fc61f8845e93ab20f4394873f0d111f3620784810f9923b639d88ec83b31cfc0ec49c3881e120450e49b18c8e180a0aec1a102b91c6e35d86390e35264641e89718e521f022cac4910b2925b641e873f12921a224afc05d06551dd641f881b0ce61d5c3ba494f907219dc4db491f906e206c268864b0a6617e20a6c14d139523d65b889e4821720c401f820b0145032e41a820b0216032a312c5610c49231e4638aa090d711fc14c43bb923e0eea3c2c8390e8623d22b5c64b0ad51cd63238785148d199e4e389c50cce02c22cbc35510d60d3a0f4c83d0e4e1cd43e041e183d207842cb48c78e822a0a24ac4950c911e16510878510692206440846e910f0014285417d820a05f223bc4771845220620e871a8da72cec41c8b510e960492278cb6516ce13c436946718ce225ea437c68d09e921865ac87248177271c05d89c48fff0e2c31c8aa08f5b20f439487ac8ad714b42b54129906a00fc09447fd816602ba3d1c3b3129d1e1632384b10e4629123b4cab908cd1d3652789ca8b930ae44af444f889e291a25dc4bb0b911c965b789e48def21043fb85d50f151ab6031847e8ccf0b8428542c7858e025a309c4550c8d178e0b8817305591786394871e852725944e182928b9317244ac45af857209d22c9c881035d155e3238a76883b191c353440d8d7a0f4e3b485ae879b2d145ac43c596de0eee4f28b94871b2914523812b05be16c21c5ca77071500de41a8205006d0b3e4e08c6b059d0e2e54089dd151626421c4cba913310e1e55a845e870b191c53b8a8a86fb1a1c0ca42cf984630d440988c68567210425e84de853f10744254295923e2792149c29710c20a520fdc41101aa0ec4195834c83df0ec44de4099813207bc41e88330ac213b41e941ef90620e2c41e81ef106a0e14419871e83df02641e2855105260f0c41c883d10620e341c487d10e7620e4103816d106607ec0fa8497044613bc0f74293907a0264418838b078620e41498835070a14da149c09910620f0c41c8841024615441c683890fa2164c103822303ee20cc4ea878482fb05f44b6425d8fee0a4a10ac2150626103204cc099107a20cc276873f0e390766394872481ff1ffc3fe884c81330e2c41880ff106a20f41c2820b013205b41c6838903ea13bc419873f0d110496398874c824713bc4f7883281ff0264418838d071203fc0b689aa81ff20fc07f8837107a15443e881248207076432440ff907a03fc04c883f10620e341c481791356048c10c883304ba0e344188389013205e44d588330fa20864091883d01fe24ec0814125824a20ca12ec7570eb2252408187290e7e1c92081c38706fa0e2420281030812083c18983188423171c2e482ae824b088c333873f0249040e1be838b0df20b3c081415d82ba128426385ea824b206c217860d024903fe04c816d071a20c41c48099070e0df41c5820703ea20cc27787dd13de1be441c829f08220d340668a3901061f2204cc099106a20fc420838706fa03544434099907e21043aa838706fa1f4440680ff0aae26c434d88870f1e25c40b785e30bc221bc0698837042205bc41f8755101a26c4418838706fa13bc41e84470c2620e43d686f701320f32108c7a30f56097441c86770a6e0acc37288cc81ff210441f8831071a0e241088161107e20c41c68389077621044068755106221a407f87f70f1d0eee10381f4842320dc10383bb0421097641886f7040e068a04cc0990d5908460fa883309de222a07fc84110620e1c1be838b071a0e2412e89ab03ee20cc111883d0fba1cfc27786f90d36221c344894f042221bc06986ad089a03fc34541c7952e071c54c46678796087c5014637892e18da330c6670cc11466296851887bb1d1c1ee423d885e0ad4245823c8b5b19b43144529907e14a43c485ac8c4b19043124a198446) (ReplayFast.packedGroup 6 0x2ba161c83916a20b0c427464d968619345ca4129906a03540944ab98ac22ade3df8796956b1cec38e4ab3939220ca558c39f12a927e61298297114227e23cfc3b3073e1e7a20bc423081e1e2a1e5c30d007e2212180c39f07960e5a12bc83b082e0c041744245848a095a4ebc43110220ffa01ec03d13ad28a64208755145102f60c880bc955f10444d64995906e03a4377452b8a56150a230c44d051d08be066899483db08bc23081ed0569071e187871e838b071c0e2469384921a4a555c35f08621e42554c835076204bc12782b9051921de218880d10ed286618f88e706a5169e15b88fe838b1d042a2883700060714158449d8916169c24e48e191c228642fc4aa7907a1ca44b64aa182de05e442d44bf8c12128425f82b4953f2104218881b07fe05e441b470f89921c3c383408b811600d401741cb89a2206c0e547a18f42155446747a18eae1e82215c5550c921e7a0d7c84108562104220817907fd01460288077035d266e2df899b0255140641984970e8e192c2688500953b1d543df879e95371e644c983aa8edf15443df879e86330e643b784c285a30b4441c420f841e0c6254ac2af0cde23322bec8350aa224ac2be4a938cae000c44646698e760bb225bc4a10cd212da548c43110220fda546c06912e116d642084d70b6929fe4a98480949f0eac4204145828a0344098439b84a20e6c174498b9082103c18f851a924720fc216831f13c524263df842e920b0ecc1cf88ce90ff20cc111821f124613fa43ec7bd0f2d164e2c981ac87e705bc1f9481d901a28a44658790835713440d543f387e61e42311c4ef0c4607f21fec841149e0ff231ac31f0b2f0ac4348859689cb10c440d84e5106d08ae41d8627045618d2080c0f902020d2a109c21312111f86412898a896321fc25888348f5f15244478a7e8e5f1f441e188c2886310c440e883e8c2f069c0d084e3106517a631c8905106d16ee13c87e088a3114452283b707aa288450f887d148d108641d8831061a1cba1a6c3b30f5d00be008802e846710841194173869a20f2063c325066e0c7c4ba85e880c305cc030400f801e031a084c27902110fde42085bb07ed17f62fe8836848309dc12041d38c2e074a166c64f05991f5600787d4911b22345da4a5f94be0532100c17904011b163628838945328a44204a89803a0064095401f8046007c09549f98766233a096c4e7075502f61a980bd025903ce3d585510f350206079802701011b3e06a83b10d9d12a6420855b095102be057883a8b3f167c15a48ef91de1e7a492c81b124927ce1708656931727e43094705901a1c12475c831005229ca439c41f04961a4a1b0c83f06c221cc1ae459784a2165a27cc0d5083e13e44c0488d976e27cc47546478c8e29142d58a46817b262c05e47fd9076094c44640af848e0baa056c0af0ffa02b43484a8584960d3a0dcc07b00aa06e2520c755135128d641e84ed137f1d0c04748cf919e1e6a023c2ad1312011c0a148a1873e2282120c25b048126a63de88c29137058408b80cd113526963a687730299184e5198835143e1dcc309499d840e10540b68a3492e305b420a809292b320fc21689be8bbf177c4ac48c58f96231249dc7bf0eaa24ea4a1c83f150a0ac2485c2b1049e145a357c7f10d5d08ce11983868a7f0eac3d58552896f1cec30f42d18e7614fa164c99d0efd072e39f84b682a30d240a841bd837a06fc0e582c905a20ac2470c8370c8617e2349c0d50d25146e28d8840919f23843cc409f889a027a33dc20b0cf5171e19b88c30f7e0c7c41f45198b8e1462017c989005d117653a861b1522140a1f8c20b1481027e418820b013d0bb64b8883c80e701ec03982ec850f094c17a4233904a1b0c51d874d14ee117414383f0845708ac11988ce86530ca415a47838f0630aa46bc05d13490186006848100c21e72360c73f0d8104ae0958773106904be097808512151ffe0b5896e8e3320d4109894288cb210422288d687e320943618a3b0e9a115432387ff14da11941f889a90e31255e1d28956950f097c1ab482f905e221a28dc42d0a352a16348825906c129f653e883294ff034c1b5834e815301740544a7d907a13b439f871c8873106421c4a7394b2013a4d2c0d513490d36394871e81e303c41a6436384b20d8a538c5150c111ab606986ac81fb13b407e4a6f8e7e150a535c6d90e0529a612d875e94cf179c429443b857a1be210ac43b0429072615c82bf0391150e2828542839b22440a141c9839a0722287c9c70a1e27122d6c4a10b5a0ad2491c4d1106d013e343804f05610c6e2df84f3132d036604d8188818f031c06c831a83a320fc60d8575124507360e881cd0561299626884a10cda206c3834a6383be078c2bf404f80c6013a530c4cd0df9276e41b842d01d206b24c2c837085a26121d1ca7513b60e1a084c3a5021108561d1821494bf11d43b9874c94bb034c0c680bf06a5296e41f80df06d6246252cc1bd01a60632525caa108cd074e30a81dd03a5279e19b8796926f207c525456d904a15b22ffc4d10bfd21864fa82b08c1b2dcc42846018dfe2cea2b6c4750e9907c641f875503e1125624a80b483e320dc41f880f0a6615b4300860d046207c240cc90512f2113a3c9c66f126d1b0626887008c9b20e45a8874b10c1158e39e88190c9a1e4a133c7a10f36))) (q (ReplayFast.packedGroup 6 0x1bd437580d1015a1a4c41f87bf13d5140e415862a81fb1b0c1db85cb02f6140c51983ad14761da44d280fc8d27111426f883b061a09e40a583a5007e11fc129829888e72724419410b84f220d41d2810b073200e4239886a8c27052c24cc20b15ad052e55686c3076e287c52f8499075a1da40a58613043e046c26246858ec21d8c419883d1292258a323c769075918ae4f983ac8c4b15442e2c7ab0f3111ae1d683270ed103f653d861a8087010c07e846b155a28d441940fd81fa28841ea83b7093220940a640fd81fa0edc41286c2852720dc5418639105903f6021800b0b8a010c3128a6d01fa11ac1498aac8c4b140c2358aad146a20ca2e2ca79105611ac5568a351065116e1bf86c2852718ac149883c829729ec53b860e81fb29b4021849915fa052c07e883c82970584103883313660dfc3618a5f15a6287c24b821f020e07f441e84ef090903f63a080fd136a0dfc36183b7001620ac4168a79150629b432085c5029622da021c0431079115641b8a830c72194a0a3c9b306fe268c52f845514ee191c22d4043828e010c1ea83b713660dfc52f849914f6211422e860f0c3629b453b89b306fe20cc07e89a308b6115443a8a328c3320dc54087410ca50de6268881b06f117de12786f8828f010c1ea83b7155a11ac24c882514bd010e41c8043143e2884105814704f209dc2fb883d106613b439f808e8bef2ab423586190c4a002c24c8afd1056240453c8a6d13660dfc3618ad3020e087c0fe80890d1a22cc2e388410fca17da0a3c14714f917de2fb883e8c4b0edc41286c28c33140c1db86c313660dfa281ca83106e002c31c882c8933002c53d882a828b0ec40a2432794f62a3c28142938b8a18940a5c4ed1065051e41286c3076e002c50f820b144220e40218aad08d62bf44158a7914f629b4569863902c2041c10f882d12d207f4541883d0112126408381610416087c0fe808909de25a4221843f064e22cc34686930d9e257412484191076052c0a386190525126644e84ef02c21b0c5108ad3143e12641f588b315be1a3224cc5cb143e1f9441f86850932273c41d841f11552276420889d03f51a1609f813d035512664208a1f007e28841d58ae910760c34342869c808720f413d882515fe209436183b7001609ec57d800d155a022c0218a33093220cc51d84ed134a29ec4158845090a186a57fc46b0d860edc005800d105629ec0a6808b15a52bf65408837001620b4415874114da29e257dc6c3076e002c0068a1f14be29ec41588450c1e022c3098a76803b0084011801d0862206c4a14af9907e0c741b040c581ca031257bc03b046d14464e3851113890f7e1ef883480c3004c0304af582ce29621edc7cb07b610bc15a4171815e0ab2064c069082a05c406445e3802a00342f188d695e720ec186825305d51d763d2875c8d5f02fc0c643d38d5e0f4a483c167120d2bc618282e895df008400c82070d0e018c0b0819295db12f44c3467f907a1cfc33f4473906a09341d284728af7010401f857a95d7134439f86fc93b3034c34389d883cb07942254aa5954a20da574c8410756137a573c16f02c2250441b44fd80d213f2572c84108220c7c0b3851a91eb1054222832f08051cc639288f50fd61cc2019c03310750126024897c8ffb20ec18687fc83e320fc3df81f095c720dc325852d0a2507fe41f825b03fd2b8641984e709960f62242c8330e7e121256fc015049207ea4bfc83100d20c34103897e860309e408d830095bb00fc24145f7920217dc15648bb9022156c3c8448f87b622ec2474adb84a60e7c18e80f10a2e11fc08a46158c2a070c41b4ad996a220e43a5884e8507093c1584033861a02ba017c16b02d21a341568283006600ba2ffc8110bfd2b5e08881f695ab135c22287d695a728cc3b988e893e711743b4492188620f8c3c841f3931207ca2e6c5cd052a2482407c74313251f9640785cb0eaa1f923f0c7e10d4d0e0e1d983830d3926e633988cc881727cc44643ed907219dc3e583ec876b19dc4dc4361907e09641b48360841b083421e83b50815229e41d82d9114d2126208831f07fd211e42388490fd62d72462c67711892b464128454959f12ec41d426d90721e143e3826d13d519c6338883891d328ec3a648178076205a390c41f14b118d613f88e886330084011801d081e18d211bc0a30e420c620cfc19f0332050a118c231046e141a496c31f12592b3640687ec88730864110884a827304e404b84389597058410381f8825f028c1cc812e959315a43434ac78f8e1e6a562c73b0cde1bf2558c279156106ae0a088330c9609c439f81aa954b192c26885f88ca72a3c552463f8c7e194c4264ac389de20cc41e873f0e390e56293839495831cec45a4abf908205e41fb44859066192c2424abd948a291c2d985b91099288e3e38a22933713cc4cd48bf81121a3424f8247117d267e4cf868692b71cac393857690b320f41878688903b0ecc54e46c9808a05240a146bd903a2102326cb5114622d74423895b0bce27445d6885910ba218c5e0847b1382308c61a88130826118c1e986bd1862307c60685cd177a19345d441e583ca1b22537c8330c8613445374abb89a21cfc28a44c9856a18242648604950f2a1c38143f7908210b41fb48b381c622ca448cbb505f62eda023c891008d02be41d8069082a) (q (ReplayFast.packedGroup 6 0x19fe18e8ab0862310fc18845938b2620da198c331107d11ce1f9847282c70c8c0b1430b83060c2a045c00d0115112e4cd8a7a87e70ee41f94149807e0dac1b480ad0291087641f80e912320d9c1e883bf05760afc10e862a820720e43de88c30206112a1bec16708220df231ac83f07a2281a1a3c25f068d18863108b9485ab0b543a643338bce21520ffc83f066607fa309c3b11279106e20d883c86e31cec33786ca86df0dc41b780b08b7f20ec1868253053211fc4b2806504ad106e394867e866b20fc19a81ff055905c641d830d090205c2062c17f01890e76129863486230e7420d8311041d0dc605883710f71014602887f88527002c14944f3913a23620eec5bf09e607722ecc5d90fd6184a54fcad10891146e4b3851a8a9310442a4890a94f72d3c41c8a5114f5052623f814905612a6654583f314ee155a54bc4110f5d15262088548828b082c01f8144951f2a6430a8a9689e3008c01086a0834f069c0d484f08033006400d86a094f728f43008936845b271c234407180e208b20eec1dd025529e64e6885091db23b441c4a77803e221a530c4690891297e01f830d04a60f2c44a898e9463206c26783b4839b27940e649b193660dfa4cac9b109111df63988b948b2b28ec2ca44499506265441b4261907e19dc3de877d04c21122353c6a70e82292a353c5570d4d28be5c68a3c92731c943094281850224e2503ca5b12852776129840f00e9274642882eb90760c3402f82ea933729444cd49cf976a0c0c5db4937968624da4cac557132927262ab89b0926f169431147b58f6a1e943cd46978e9624da196c32d0d2d0bce41d8253081e0bca175c83b04a6103c17540e1907e0dac18f80e1085a0d1a4dac8a505591c6618787c087230cdc2b283910f2d043641a82ad021a1c62440c837150618e444049a5882229ca4cdc74b14790e8e31c83a2932b2a2c244c6390fc5115e244845692d310c44f1493d84a60a621e1c83f07862be23edc0690fb505260a4804500ad249630c8a6d08b9132e5a184ca91eb046c49e48bb8e8e2492363cb450d8d135e26b89aa914720cc4a7487b874226f206cc83f06b2228c1ae40bf817e03620fcc1fd10f607e2278c4f10e9620e245bc60d0fd6180a459c3b915a62882349ca330d2522764cd841c8c4728f431187eb8fd62d6244bc83f06460d82447c21f01121312435c83d09da222a428c08b0559212639288c7123917de15c85f6908f0c241cc4845888a0c941cb4825889a1c7a054c831040e02a220cc1bf0d222b2214fc419053d18863f1829487730ee43a689cb0c422b4233ec67d1215207e489823c901f11fc01d84c28fcb26c43f183870eb718e436145958e9a25841bf446b883a258423543318662096c076455f8abe1652396c4b10c351c4e4208445157d1bd6216816711e91bae41e873b0e391b0e540841c8d6f093c2d7435386a6223c1a746b591aa03c444b46a7906e2a0c31c8a8b14951a6641f80e90df62aaa1bfc37f0e9a272c3108a4c8d27116c51d89cb15a62884526456d906a287c3b9856c8d0b0fcc2ab87731441140e38985028c8f11d4258882b0c32191a334c475096220ac30d86468c57265441f42d588b60b52311cb7513a1184e5ba8a068c072dd442845d996e6281a2e9ca31108d16965188b5e8a7b207c42344cb903e2d7a233caa308cd0e1e551838688a3114453c44b788a229ea005c45100150ede1db8a7889630edc53d4475876e002a239c4b10c0511ae25886a687e712c453b43b9904a11d21cdc8250d850dfe1bf8474827309e456d4133826604e21c7c8bb10810e061cd883a869705b45734327901e20f2117c8491081058e0b1822e861706a425b427b8cd220f2106c80d153d04160b78622811709ec04540c5820a03120d8c5a5108105360088ade82970c2c106414789961764396410b8e7e2982084c33707e5003e08b800e81a31adc34e402f907a26cc1bf86c3076e034457e8a81106e20cc1c080d1106e26cc1bf86c3076e2bf454081470416042c06888370b9626cc1bf86c3076e2bf4540883300862cec0d88487155a0eb43b4832715a6041c084814d088a00bc19b814b075500be26f883b061a01a44398253083e00bc4b983b101aa094c0ca803d096a0d2a0a6c4870c4a0cdc0a583aa8213121c517883f029a0c74084414d8c4a0cdc0a583aa828f28840a6832708e2119c4ee814710ea28ca1c0c835143e06c452f8aad08d5052e3678ace8217034441b8043167620e40858833090e192c570853e821726cc1bf86c3076e034457e8a81106e053419384710ed22ab455940d19066010c59d883d071e034441e804316761a14419814b061a0e0441a803f04160ee41c08835041600fc0a5830d106604441d28699010a042c277896287731a7435b80cb1296094c41a869d077211cc12988350d3a0ee455c853d036220c456e88348a7b0e6441f84c105320ae423f812f0a7a043c3ad447383ee15943b685d3107d0e3e07e86b50e3d0e06068883d00862cec34289b306fe20cc31281b10c2613bc4b1414b907a010c59d883310761ca438f40d180862cec342883301a21a7435b871e81fb20e43e389ea81a320cc06884ef12c503460218b3b107a20cc38f86b50fba20ec186838f0702111421f844310f61a144d9837f08e62ab40a5803f0416028c1cc80fd0f16) (ReplayFast.packedGroup 6 0x2bac12f883b107e0c7c21e844107a2273418689d101ca0d5c06c83e111ce0bec17941ff907e22ec00341e58a6a2d4206fc007137605b406f8837043e07fc0bf89ab13121a343ff40df83ca20f406f816d10661cfc41f80071376086c27a80c509de022434689d50d12113401f84c10492202210dc83f02da086c2188811045d086e4dd8aad02da07944d5821f1366116c50f837f096218643b48647107e15d406f883313462f24268883d0e721cfc00383d118362e8447086fd0d8203ac12f80d906d20dac05883f30a16086c27789d510fe1a2459d86bf0cb619fc61e8c090c99086e4dd816d12dd07964dd8119022e001c0f281ff066a1a343ff41e5906620fc41e816d01be26ec08b8119023607945c58575020e287c1ea8c3d0e72001c60d8ba1155a09ec5e4821b16760ee43a58043096218643b4853d0bce214c14c84ef0d1a020c11288f308f611b443187eb08c61d344098c351812240a14cc9bb12dd09ee41f89bb022e001c12088510d1a1ffa112c3d5096218643b48a3d115a126c5a8421b8e7e0bb20f2c31f097622741fe8a0909d6245206fc16d000e26ec0f2816d106626ec41d80df05b20b5c4c4883d0e7e081c0fa84ef0e39079641b821f03fe05fc346896e81bf26ec0b681e51356086c112821f1066134441d883d0e7e001c41f83d1063e103c4008a9107f2109447085cb124e03ac3e1825f0006036406f8365060d079641f8007137621e41a641b992921dda0b8c7b905ce234206fc83b107e0c7c207894515d61b0412f82f10d22037a0a2c2bb06120a62003c83310721d1c4dd80070cee25ac41b821f02f2160c09184370dd619ec0818834800f20e44dd8007106e087c0a28171106620e43a389bb000e20dc0bc883f043e276c269858b085a03a44f28583187a261454187391366116c5a78ba1155a047408381170232287c1bf86690e5a1da4300831f13460efc0f285450372110421e8bc904f61bac59d88ad05a6146c3e3879685a70b4c3f18a8b07e607043dc42d398120c0c5a1885310ba20fc3c4847b11e6188c5c58481131506e641c89bb02f2048c4b7414582461312003c87502da20cc0b8883d1072268c4dd812309760c2c41f87391366116c3a38b4f17422ab400382d3041600fc33d84f5043e08942498445087a282461e8bc904f61f0460489fd1676113418f814507622e2c021839901461a84056884f0bce214c42e878908f623cc51e88ad0ed2186425881b905a90b4e003816d106605c441e8839134626ec09184bb0616134441f87391366116c3a38b4f17422ab450f837f09622f2413d84370f822cec27580431412081c4b784b3088a087c61e861918121da42f78601115a0b4c4bf870085a72e2c2f3885310ba1e2423d88f314f628f428584f1026506e62b486668267199c1f9400782da20cc0b8883d1072268c16684bb09a220fc39c89b30e8e2d3c5d089bb155a046c08e8107022e21e408c8c3d063e1ed450f837f18122f2413d843703d21f0459d84eb0e56010c5048a3f088210f453880070a1e0fcc4b284110ed21ebc30088ad05a60f842408b8b0bce214c42e878908f623cc53d8a3d0a1622644fd86a101d2239c0dc813294e3213432888070d811c062408700947f20e451f84ef093528fe4dd896e93fb0ec401f820b063e052c3fd80ad11a9227654886df0d8105c60b888371376087c41c883d113a20ec08b811909021ff244ecab509de13120b8c8391066227441c88330e8e05c4277871c82e320fc41d87fd05b217bc4bf81708f8729c451f42cd8f860b32249c74709d6124c43f451b945a0eaa169c83f063e302439c8ba10e022e2c2f3885310ba1e2423d88f314f628f4285889905a6146a380c6df081e27fc38046eb907a139c3754795945a28220bfc11702fe26aa319c72b0c661e524eec30d00be01944e0c4c1065619724d3c7f70eaa12f456646ff906a194431884db0b010ff6207848107f9162e385858a8b5f19dc39d870e89af306448143038c1a22dc37f89fc85fb16bc17bc2f705fa212a101cbb5176e0bec1818202869b20ec04589cd1176135a182cc0906090b3e167834d18551ec660487b08f13302441f8c1b0aea28ea143c40f050d19f61d8867c8cbb103c4d341e5907e10b400186910df619743e8825f03c90d36416885d1752215c23d890310e20b3c3f58c2d062e1e243a68a9313810c5618a834c93a3022c41d848113a122ee08b808b1076273424082eb1311227633b88ba8f6322743d888130e9a277418b496192c223a2503c74d062d0b3e4168ba910ba215c16749bb907a20cc276873f0e39003e007885086bb00ec15f828c85ab0dfc4b082d4859f218c23d82ce81bf0d7406f89ba860b303450342f19076019418282f093770ac417f89ba947721b41674a07981222743d888130e9a118c4eec41313b321c443689cb8aea30624e0c999102630343d849b9981a2272300cb4f1072213c300853c933719bc493496587aa12c44d9860f13460fca49eca3b13951fc63f88c3290db2704436489d9382309242bcbaf178520b65d6885688eb11d4416482b88ea20aa005c00b1055220e6348882904731a4411442798d2109a3f5cc6b11051f6e63588228e9b31ac213413793720aba00dc01b13b104ce09b8132828b041c0a246cb93ba20ea0d5c7db107504f609e813f0355))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc048843110ee013409d81ac812320cc007801d00121d5c0ab814102b219cc466862d0db21c7a004c9bb009605e410f801d00122034218817f10ee25bc29c80f50d1900264dd804b02f2087c4d58107143e160c007883313460ee45e483d5106a05fc053883d003a057439f8c3d1676010c003874b01161ce45d08aad0636002426984cd09a2276c39687690a7a037c27780890d1a1a244d984c1089a03141d98c0904921be414782c10122271419d8449012a2d0c09f87590b4a22dc4d388530f9a21745c58a3d11e611ec04e82950cee1ef413088b1091a246a062c835018a04fc3df842a81bf26ec025821f15950276182899917522e5404e8b8a818b1cfc01582ae801326ec0258179043e26ac0838a1f0b06003c41989a307722f241ea8835023a05fc053883d0e7e30f459d8043000e1d2c0458739003a2e8455683b50bd61bf428a8b51109e002409f8155128e147c541872d0ed222b43068853018a13bc044868d0d1226cc260872b0cb628f4195824911e6079c23d808308da037c21587bb0f661bfa062c9bb0096087c5654009814e2cec02180070e96003c4dd804b107a00741da8b51109e20cc2f58179043e26ac0838a1f0b060ee45e483d5023a05fc045873917422ab44a4896d089a196c2f38853012a0b6c4c384bb1312130419585d515061cb42028769115a28f4479847b08da2b2c43489b30bca2e8439c8c3d143e2f244d183b50e7e145406f85eb018a20d429082e1049225dc38689170af61604261828f0486136c2de86e3057a0aec1d78009012e08d442540c5943e1ce45d084e307e62a2c06240df8766037c2fb81331515037e1d983050bee26640e286211751031631c83050fc6173204ac73f00560aba025c0a7001e00740038833106e134440d80c5020e082c01f883d0e7e072c25d802b012a0abc02582dd145603661d880e4818b20dc007801d106620d441e89470e7e072c25d802b055d029e0078833107a1cfc176409d8902016c3e6400f9376003c1058107106620f439f801d0e3a13bc33d8223043e029c41b815909a2206c04ac83709de252451585310bf1003e41d80071376036410f817901be103c062808b061a094c04e83b306ba045c16b82d909022624007832b02fe038c1f089e50d6a11fc17480950519045e41d8253061a103c17586cb10ce0cac35a409d822e001c04580d910761ff41f4889b0901025604a809d0965045e41d89bb000e022c06c81790b06087c00e817f1356270c08e8798818b26ec06c821f106a20cc41e873f003a1eac062877709de131206fc835106620f439f801d128e072c4a4877681b320cc48f801c818b046c08e88ce814f20dc268873f03962524025c837103614ac2fc40318c7a193c426402b89d61c7200ec0df087a11044448833107a1cfc003883f07a20c7c00e8837043e03a4216836109d21bec4ed86ef09a6011402b802b020e0732015c833107a1cfc01584ef0eed00ae41d8835000e26ec00e8837043e037c444883f07a20c7c21680e90dde01144ed84d3087a110437d80ad06ce13a412f83bf130a20cc41e873f0e0622ec0cf88c903fa15442d5804b0056239c183821705f60b94154803109860f7c05380d700be031202bc045107e02b412f883705da1c0c388821d0076015c0a788e706120b9415484c2818b1f5419a401d937620cc41e873f107e001c0ff82ed003a031401f83b101ca19ec10f89bb01be20cc41e8007003a082c083883f063e10f422083d10cf6232451580d9007e052442388e681b30364218835f026a2572072c4ef01121a3434484c10492118200ec83d10661cfc00e84ef011d007600e89bb043e045c262401d906620f439f801d09de023a00ec9bb01be1114419883d0e7e07fc1768b3b00862ab44d1839b143e0ee425886190ed214f425d87950e7220fc18f800707a22e841128431003a296c058822f0e7e134441f831f07a2086c0ed80e5150d08be5c585e710a626cc1f9850b045d08964dd80df088a20cc41e873f03fe0bb459d8043155a268c1cd8a1f077212c430c87690a7a045c25d87950e7220fc21e8441000e0f445d086c103b62e2c2f38853040e28ac4d980d906d20dbc1f9850b045d07ae4f8863483b71b7c38f411781be001c045883f063e10f422083d1022e076c0f582250df60cd4056805d0acd08964dd8833000e20fc41e81ff01be111439f82ed022e086c5c589a30736287c1dc84b109761e5459d80430e720c7c1e88ba1155a18643b4853d0bce214c1128431003a296c058822f0a1626cc1f9422583fe26ec4198007107e20f406f8445022e086c5c58aad023a12ec3ca874b0e7e1ce45d082ed1676010c1cd8a1f077212c430c87690a7a179c4298224845f2cec39c8bc9187a2e8449b88f308f611b43c44225906a1b04384839b143e0ee425886190ed21cfc1768b3b0e7213445e48c3d1742023c3e084eb0e56302442e878908f623cc51e88ad16a20b3456287b50422181c2fe421b8116103c186825314f2120402f89ff05ea1c4436040d989a22bac2fc825f01d603620ffc1ff107a13bc419873f0eed07fe10d8007086207fc06f843d088220cc41e894d045e075c41d883f063e0f4411280e506be02b43fd87f9007618d2117c9bb01be222410381fc844b20ec4e689d0843726ec00380df03fe232441e88330d82) (q (ReplayFast.packedGroup 6 0x1c4208833008e1d843b180e4808f011c419883b107a013410f80450416001c08b80570362258c41f894d086213bc0748050808f20f40038841008e1d843b180e51065011e02384ef12c620ca023c0e3008a26ec026821f0416041c003884102f607dc0fe817502ee045c10f8107107e03a41e886c90d22248434c83590642096402340e393760114083804d043e20e409184c4809b001c420804d0ec61d8441e80e5106501360038057106d01160228007022d01160038045066e013442080e301ea20dc10f883f01d220cc44f83d10fee23ec1ac825f09c21bdc3c5816f035a134c41e8a2d0e3e1cdc53588cc81eb001c509804d907e011407a80e9000e0cdc0d8843100ae26ec19183210d1a013207ac045066e001c02b883681c7011441a8337107e20e418e87c71185013610f84c50ffa164c026898881870afc08a405f981a30d40e888230d9a109c18b4057908220440d84045800e20f442080450ec21d8c0728832808b038c3a589bb0116001c420802f022e20fc07a80e9043e0f442ba8c1b17922e8402f8a1f07aa20d455681b1086220443af89e31232096c48089ab13ca06d40d6862b08fe134c01d80450aa2050c0618119007620f413c839f088610fc47880570b7d046661e85c51676047418682530232130a08ec83b17161ce43708b51058630242f3885310ba218c4418317084e204c61a890308f623cc51e88ad0ed20ee4396411987060a3207ac007106e210441e881103621d8c3b0813281c7017c4dd88390246038c10f84c481c7001c4208837102220f441c873b0e3a06c43b18761129220ca06ec80b0fa501e607584bd09a9017e003805f108220f4270807901ba1d84072883281bb001c5098837022e20fc1e8811910821fdc06e80e909c221e437b81b111f61d7c0d6825f09a61cdc41987c10e0628b40714079800e017c42084e1107201e43b086d7106501e608e811b0dc1017e003883d022e03d403c805f000e21043b1876110660392099c0e51065017e41f83d11076094c186811910f2001c42081b1086220443af883704b603a44808989123206b4315805f009a0d741a18af2822f21043aa86bc80f320ec129800710820c3443c811d023620d441c8a41024620fc103841f00d212ac4b98029086601e434889b706a617c42f28187030a153c3c640f5907a001c42088350f56047408d85c50ec6195441980e59292222a06fc427062d0376420816f120229a43c640d9815a0d7a062c64b07b1029e204820e813b12442b785a0812b19cc38740918e7e2992046c81b0b5d016e43289f71251012e05687fa801f25841dc4009987a204a003c8331376001c00780a70096087c41e873f001220d433d801d906a032c06f40099376012c0bc8583003a00243ab87bf1185002600489bb179220cc00780a7009620f400e873f02f2160c10f8739000e2e8402d8155143625b436b877b0e56196c046867b02fa037a046cb3b00861d2c5a8884f0bce214c40d8805101a20544d1839b187a26ec5568a1f07721cb43b488ad147a23cc23d846d011a1e9460487b111a230344cc8ba9172a0a5422489b3067502364068c3d18121dbc3b587670189016e00e8009103610c441989bb014e012c41e873f001e05e42c1802b02ba087c003874b01162e8415782dd00b620cc4dd80a7009620f439f800f02f2160c01582af05ba0074004881b100a203440a89a31792087c003808b17422ab404680df0cf502363bd87111676010c3a586490aaa21f45a8884f055e0b743ae839b187a1ce450f809107720ecc3d4872d181202544688769171622b42f38a3d10a623cc42e847b0f6230344cc8ba9172a0a5422489b30675016e2f584d313b606b40d98c1901ba016c50f80df0cf5016e2698b3b00861cfc01586490aaa21f45a8884f055e0b743ae881b100a203440a843113460e6c5e48c3d155a0ee43968769115a183404e87a91812234402d89b30675016e0468b43052a176402d82ce813b1574157405b972a2e2c240805b07f5023622481bf03b90026419883d0e7e003c015801d001205640ab87570ce618b4071871e801326ec0048833001e268c5e480a7009620f439f81790b0600ac21e8441043e001c045801d155a027426984cd09a2276c15782dd011a037c33d408d899a19242aa887d055e0b7460c84d109a6269c0ae873f063630f43a587391742287c06c83b301ca2e2c240830d012a016c04689c081cb2cec021839b07721cb43b4853d16a222b430688531812217451e88f308f61ec44818c0d10e226643f58ba9062e2e543a682951026112461a8c2b185a0dcc1bb87b913660cea06cc55d055d0276419883d0e7e0274273871c813b003c4dd80a7009620f4419873f0056087c00382af05ba027401f80d90cf5027641989bb014e012c41e873f001e05e42c1802b055e0b7400e8a010aaa19243ae8b3b0086001c3a583b516a2213c2f587110e1a269c0ae831b13460e6c5e48c3d01161ce45d08aad143e0ee43968769115a1834429809107661ea4604885d012a2e2c51e88f308f61ec4606899917522e5414a84490e36234404e40e38db2233206fc03f01b1031660c8c2d147502764d9833a812b120418689dd050d0246157851f0aaa19243ae842b0c661eec37f40099376012c41e8833003a05e410f817f1356002400081cb0d1a) (ReplayFast.packedGroup 6 0xb9460489108303206c325873f0122207a0acc007023a154441e8a570e7606a441d8841088a056420884d913ae088c49888b482b3001c08e87c7107a089410b8551088a0604140883d0e76001c40d808d0a660fb418588db0d2a05640f94281907e07ec12083e5066220cc075864b144506a64208445107a001c41c873b050220d408881a9050220d441c8841088a295c22941a9906e05e424c89ab09de20cc11181a907b21334506428190821114140883706c6052441f4363929e20ca140c839000e04743e38551107a295c39d883b10821114140816d10810a0620884d913ae088c1de40cf906a148406741d583aa20d44208ac308190756140883b03aa104c217883e83ab0d8c13c828110760e7c0ea83de86c72104140883b06c620fc561832f02290d8e41b883d107228c447683630c922804358865e850320f4394871f106507564208325088a0a044aa40ff83aa18c407f4457949a0dda227c4ef12c620ca219c27b078a10ca221c9e3128510fe41f8575183624dc199885d01be11ec5d088f2886706d41a640fd907a1c7c4b184e701fa146c16886b30b811036222840c8643129c4624005800a006c4434005946608cc54485b1089e00140328320885f26843ab8759106606e641e873f037110ae41e873b0e521f0208ac841088a081c232816d02291096121824d003e23f4443441390820cbc389436b907a121c193853e85cf0dac47e8384835320cc3a18a52834320dc4198485028625220afc1a90342057c32582e6881b05b43eb4409906e149c552816d152109ce394827287fb201c2bb43fb8c9624c21fcc5510f7e0b4a1fbc4bb01de192214bcc09052d0fce22b883487db18ec2bc43e982c628e21f0c40f090224b208ac11503e90f7e41f891f10650a064208121023e120414085b4877f1a4c5198835143e1dcc5268384874320f427789bf10650e5639c85b686db11a411a436b93660dfc54c8832846b26cc419841d14ee08d2180c6b90f810b0e1b5836d072a2a4a14bc297058e0c5c3a68301058507de4c181f6834f13c40d3801909e5002e1c1800a871f11440054387896e002a1c1c00f096d0b3616684b686ef272424486c3070d0066278801913d904fe3df813e8247048c5d442f391e606d439c82f2860f11ec1834373950620dc31c847486df23cc1a6430788da0c1a1b1c8390e760fb2191c86d13720c8a1acca1f08dd0cd6431847b06690d5e29480fb05690d3642e834388f6037a19dc86d066b240c191c28f05521d3418b42d5863e0fda0c1c93905060b5442e8b8d10c61ce40c1432181aa0df218dc6c70ef90c1e6048008860b11ec00443038e72096a180cc3113961fc206fc90310da037a004c9b913b20a3c004831681bf0a2c15480de85fb1b5431f42fb8a3a1462004c74d055200242ba8c1912210b4e35288af085d0b463c98338816b0b4405a42cf915a247449c8283059e21745c688630e720b4a167c3c504f606d416742d592720f1413d81b505a90bce5c683c485e304f450442e78c120ad4293860485cb30c4161427b974209ea167c85d10c60b3a16ac85d08f60b52170c9030551060e479828f08f6060c18b40f594da03d40bf42d5920621b415f82a9140d0b4e47982cf851e11ec231818392060aa43a64091830606a4048400f8736003c07142cd8d26116c2ca42c7986e1f6a004cc3700110b0e61b86cc857f30d43ed42bd986a104a154cc3500110a666078c1e852f30343fa4295987a1032147cc3d0fd50a2e61e8882851330f423e42838c1a20b213dc603105909be2f3882c84d7183442942618c1a215212dc60310a909361f9860e8487155c307421d8e622e5a082c725172d03d610e80f481cb0414420402381ca20f200dc023003505de0bb868a841f11141074239901a1392062c0c5106500ae015883c846b11ac3f0422f94ba20c206ec74901b908963d48632843b079c342421b8ed2140c30042178f8a158a107c32f03b907fe1cf849f11e907f612682fc83f7260c33f404790821fdc2e5804683e7123c1ca82b483cf0b5407141dd84f2255a0edca1f058d074627d823c839b08e4296859e80bf20fc60d857510c6017a07fc83b0ca203fa0dfc4bd0fd903fe07f86f2836b117c42b41918c2a243a0bec0d5082206440be81ee835b1d1c4cd419f8bfe20da0c3c8110d81050e0a18836830b1a441b182b082ff29b450f83b914ea20d4239833b0fc625e453687e50fc617a40ee403d820e081406a83b1007a05fa0bdc44502f505fe10280d5082205b419581fb032205f614180d30e9e0d4a0bdc325060105de1cf8279049e0ae414b417580b20ac20a7caad11b103ee137826b029d02f6192883510f60a2c07d83a101aa10440b68111040a02f20acc7810ca1053e41f866d05121a3a0a4c5871081050e2ee8ae2826b0c7c0b6841101aa081409a413f867203ba09dc41f1155040608086b6826b064433e413394961d6c233412390922e5208ec7c70aa2123a08cc7cb1265017e604857500bd045616b82d9130504161d5838e81eb03d4082899512a211ca082c48901eb2a0454588370fc620643f240e3873622ca026c5c31081011e42088110f19011625b861a800f001c420883d008e01143b08833145a0142022c83d000e011c026821f008a082c08384df020a023c39f883280a32bb428d4047907a))) (q (ReplayFast.packedGroup 6 0x1ea42b78271158a0dc438f8807054902e600388330c9620f441c87850f8e1d0c2b5849709a219bc4a484fe812b30243a0800b061a02645568841179220f40038a33017220d450f877307aa23a425b838715a2090c3b483ad10661cfc0f980950aea0c7c60d8ac3174202ec41c8b5115b21d2c08e8441087a0bb459d88ad030624743f18385150225fc2558ae5090202b44ac411d974220f441a87730e8221045e48abf150210241c287e3059e2cec3d583f309421b040b68a908177192c10b82250aa21f1c24b8599091e0c2c1fd815b0b5224ac25f850914e102e641e800b000e20cc39f81dd05da297a01bca33106a287c3b98ad10891002e420800b106e02645568007146602e441a8a2104160ec41ea8ad1127a00dc2248a89029a04a406a84110aca278402e837d049e19e40f7883f0f7e279a01bcc09179220ec39c8b8b155a02e451083d50016001c519809915a224f433484b70c361da42e9803716a2112c199885d10721d2c419883d0e7e0bb459d891d078a16dc23d800913322e845d44037908202e441a8833107a0ec401f80cb07421c7c187814d006e26d205cc83b0e7230240058837171602645568841179220f40038a330ee62e8408e88330e7e268c1cd80e3070619a430d84490ed22b4450f83b1027e20e45a88ad90e96299c42e8195088210f41768b3b115a28f4479847b136611a44e389c50c2e02ec28680b90be621b414783170e9a035420882a91432135a0cac0070e7e15444208a33136611a44e389c50c2e143c288850d0822052441f87bf05a6265c1068805102a0cdc477413f800e026408e8aad00160654419411d974220ec0058b8b0132001c39c8aad179220f4519813f0aa220f439c8c09155a2f2451987c70e7610ac0718797167612dc30d80430ed2174c49b8a6711e6217423d883300561bac324811c827f20e45a8874b10661cfc176839b01c60e0c59d86690c3624744278769078a112c5d48999027d06a63d583f3035106563b9883d14661d0c071808f134611245688a1f03aa13dc4d9822c827f2ea4604826f10ae2174182411d907e306c2ba833a81532a0c41b83bf0911002e08e8a2107aa20d41058741171620ec04c8aad108220f40038a3318120ec441980a9148a291c54488fd121a1c8c2d985b90d02085c39f8ad10942268c0ee893d0706002c3a58ba1027e1b0430f883f1836201c18f8575094606543e3856b0cde25b20cacb51136609343b483ad02b21f8c0b682e71502104406a8549083229220accbc9109e112c0ac4101934608d2054c833023a20d41d880cb14420f5401f820b0e8220ec5568841107a001c51988e915a2077410087e302da0e1454081290822053406a89e10d1a049c02e80a9032a00e409f8687107e0da412c810084032ab40038a33023a28841ea88e9070e12dc04c883b15a2090c3b483ad106620f439f873918122e2c5e485d31742299c42e813f107e306c2ba8863051e0c5c3a682a9120611ec479893705da2cea09fc73f0976192c3df88210396057419c813f055e0fdc17d8a0a83bb134441e873f0c9620e43c287c70ad6125c337894909fd056613788f302b106a6139883a823b001c4d98693107a20ec41984bb03521d2c04c82250ee62e2c5568841179228cc60487390e7e04744d18b5103e615d404a8c1b05da2cec021884f016e1da44568a3d06662174431828f062e1d34154890308f62e8447940b7863e0b341218ad108d202dc50f40958e7e192c2a887bf103602440ee8095047907ce41f877503b907562a881d4816f271c4e289f1076202dc2a4411d9066134439f813d042e192c2a8811d0f8e15ac24b83fb0b32140425082af0cde0dc4383829d07f907961d681c59792174c0e241dd8f7e154425d80ef14010716533885d10c60a3c18b874d0552240c23d88f3126e071422541d58ae22b1a0e2c1e5167506a604c80070aa220f441c87c71066192c2b5878504da1d0c24b83fb0d8a07b44a482691185056642e8334813321041928099158604520a9c39f073a0f2c13e8ad481332104222883b035209e40a98835074a04441cb809902b220d4088820b135e035c107883f107a1dd4419813d0976192415783390a31056641b8179106a032c124886e82a721040ac8837088a07140ac883702a621042228148838b052441f415383aa2cec003877302b22ab441e8841107606a441b8179088a10140a98a1f07aa2b4c5198ad108922e2c25b861b15060e14353893704f22e841cf85f70e961ce40218bc91832071442080070f7e20ec41e8225088a19dc39d855104721a5447c88330e1a1c2438583db07f2125c45882fd07b907165a8884f14ce24741e285b7175211ec236899908ee21c40038a3310761dcc39c8b8b03aa21042228aad1792302414b891108f20b1c3f384630da61d341728c2b185a1e1c1bd81c5016223644d989a30d75054e1cf855102f209e4222803f022208040a98845135620cc1e482230e7e05741fc835b093a0a444cb82bb12ce08320c0c9b308dd056641d800703aa2cec02181a90e9605645a8884f0e821dcc39c8b8b108211145568bc91466077441d883d000e15443df81811065077641f8c1b03ba15d450f8ba107aa2b445338ad3096e090c3b488ad147a23cc23d846d10c6052454083850fc624741e28ba9133211dc15f84630e9a) (q (ReplayFast.packedGroup 6 0x2b442b2844901c1029e02f8057076200fc1058005009a20ec02388370fee045c419883f063a09e441e873f01ce17844128a4311f6278c11b405f800a001c06b883280af001401780071466287c1ea88350ee623a441e804d1076011c0228ad115060e143538aad0892174c112855109c21ce43fb8b8b022e306c41f8bc90aea015c3a580cf106601345c58005005e001c5198a1f07aa20d43b988e9107a20ec023804515a22a0c1c286a7155a11242e98739022e20fc02b88371742299c18e83c30fee306c5e480e70bc223ec59d89a313c624dc05888f308f61aa4604890300be26645d480a70635033e60480d10ec203f459d81a905da1ca43d687ab01e6101c06787330e7a1edc07f40fd979210fa068c6e10c4a0342070cbc900f203bc068cb3b16a224dc48e8333078a21742db834280af001400380d7106501360028057106e172c4a0804d106620dc2e5883d0a36192c46985ed033d015e02b8117027620fa03cc83d0e7e264c38f851b01a1015e08b883f0aea03843a58005155a00bc003807900ad02a649c827b05e60d3202bc8350aa22f2441989b300ae20d43b98a33143e0f5447484b71366293412187691066037441e873f145a1544604811718362f242e585d5150602a428d85d313461a8c54d862503621b843d28b3b10062d4446888ad123a11bc49c827b0da6217410e81b50685015e0778b5115b2015c3b087630371015e41a87731466287c1ea88e9096e293412187691812045c60d862500ae137c59d80a9171a22b448e844b086503be3e383270a361e5a03cc0e104f2094c1cf80c3022e20fc18e8311061a001441980ef000a00bc5568007106a1dcc5198a1f07aa23a425b89b3149a090c3b4830d01c220cc03c8ad916a220f439f8c09022e2e8413c8253073e030c41f831d07861d2c60d8bc90b9617544658a830152146c47d8a511346278c058888d08de09ac1e6885d12720bcc23d890300be26645d48105078a1b4c1768b8c81df039c0d884df082e1aac1aa806504ae0d9417484b505f2015421c8161036d039e3b08763004501e6516883d022e20fc18e82790f8e125c193836b0a3622840d882c1054610c41b880ed00f21b5a070c007000a20cc06bc8390a6e20f43e38a2d01ba1e140058497064e27ac07e866f07560a6c15984bd0b821e2c15582a70dda10840ad8314818f202c3e7861c813320e43a184970ce225ec335809881770d1c1e340999292026205cc2dd07c102ce41c88850c261b444f540a7943e2ab45198180813320e4257811903d901d627b84ac800b0014559401b86260ebc21e80a6801720e416886ea800b2104002883702f22a0c0058099155a2f240038a331812103c00d8835143e1dcc2a883d511d219a425b861b0ed201d441f8c1b1586262c2ba831f05aa2e840d78833016620f439f8a33143e0f5441a877311d215443d5830105da0fcc0678b8d15a2195c1c28489038902ce59d853d01721d2c05980bb00ca10f418f8837085a103c1298179061a2b1c1d98355015a1fe450b81d70902039c4f240bb96a222b40c18037123902ce420883712461d2c51983d511d212dc30d87690cd22cec29e883f063e15d460d840f04a630241868bc9012a0ecc5638b51115a02cc0c140b9907e15d460d8a3307aa1dcc474855110822f2441e8839169e1e143e389ef115a097c33788c301c22524568823b070a122432c891d0b460b2c0c140b3953e247204ac35d121501d60028099001620dc00d8835107a20cc39f87bf11861d5c3ac89490e39012e482835c80372104207825302f200fc0a583b1065a006c04a883d1082006c419873f0f7e297c207825307620cb401f820b061a237c1768075009613bc38e4095907e2b0c4c5831f0ba20ea44e682d906ce13041f881450871012e1d882530906130430982b908fe04bc1c880f080370ec4420814b007e082c20782530036253c419401b907e2b0c18f85d1035e012a002c00b061a210405c801b106a032c105803f000a273418c868d106a0ec44e9810f025d0016419883d1082002c04a80b900361cfc2688ba1013220d452f820b019628843a580070c962e34207825318120c345568a33107e30643ba87bf0a66206c48f8aa1136604f434982cd149a08441c3837902be182c1908b51134610940028769075a01d416281590cae122c0f188e503be0784256407580ca29fc03a401b81721d2c00388330c9602545c6800b1082103c1298c090e820264556883d14661dcc2a884d10e7e2e8405d8b51018e287c1ea8ad3096e0e1c08e8575063e03bc60d8ac3136629341218769075a2b6409f844100362ed45db8891139e0b0c38b871511aa0d3c1d983a7144e035c2be820314c601043fd80b30815006e4208007155a02640058a1f07aa2b4c2ba831f146629343b984b704861da41c383ad027e222441e873f0aa22f240f28a670fc621741df88631502081c00d828f062e1d34154890308f623cc51e88ad16761eac18080cf1346221c119413f8aa21dcc4208bc9157e2a0420483850fc60b3c0ac8b3b1172195a077c5510c961efc299881b039603ba08ec5510c9620fc3ba87bf0a66206c077c3f9093a03bc1088abb0991031e00580b91082094c1d88a5f018e26f205dc007013220cc2a8864b0f8e15ac24b859902b6125c3e3883d09a2085c2a88ac70dd6) (ReplayFast.packedGroup 6 0x20cc5568147150502de41a814d016d01ee3b98835022208140944073906201cc03d883a816701a40038835040a21cc20f80850ae6043203dc069000e1dcc41a8205130205bc0b6869a80e720ec418830d107601cc064883100d2001c41f8773106a0814486801f1512260406a84f9083e05bc0c488371022074c08487910bfa165c3b18761099e01ec15780b312e5032641880070ee620d40b6821280e701cc4188007107601a43b98835108203242408953061a20ea039c83b106201a4003883f0ee620d4102890d003e2a244c080d509f2107c0b7816d031220dc420881103a61e4408485fd0ec61d844c684cf055e01cc059c2b7016503e607c81aa820324e448e8101118d04f64608832827712840c3412f908205bc0b0869f102220da096c3b30ad1049e12882f705e90496103821f01de1c72091c8110ab61e3208ec8370a4e18442fd405594da015204cc6370131005600680150e69046627784ed03e9045e27784ed12dd030641e873b0f81006649b8019147901c64d9836c80330064463406f88fe25f2029c0c10332014c03780710451043e3df820d05a6127448d4055878a069c02a40ff8b8a121c09681d881fb00fc45289e081f7088c32284d881e7070c0c8883680eb01d4069835281e31f1c498848f158103be27784ed03f1038e22e821a817f001c103806912e22044069841f09fa062405f816f02c2073c2fe8791099e107c19b83ab150a169a06bc007040e01a4069841f09fa06240b7816101ad0386003883081af073c0cf40d196761d2c021884e819f23fc4d682ac81970dfc519877308ad02de103883513c204a2059c0070426092c47f40b18aee1662053c97f005223fc0d182b0814726cc4198a6d06ee1f8c234809b951e20ba042c1690b2101f623a882b0e8229b41db40798822178a03ac09b0d5d01b604484c080af240c15f891105ca015a032c55900fa120202fca6706dd015e3a6831680ab0f343a583c4808f20cc2768a6e80830e9c21d40379066126c01b81ad0a96252201bc8111066140424d81ad0c96061c1fd8abb039a252200ec999083a048a005c0410afd001e559800580ae032c0238005001620f402a825d106e05e43fb8007076200fc10587bf0eaa2b3401b85d50f2e277c2b280010ce6021443783e307d620cc00e878480af011c002800b00aa097441b8179000e1efc3aa80371185015600280470016001c41d83b104a6103c196805700be01940bc803700aa20ca032c91f1065017e52a883280af1efc3aa893b11860c3445f8152800f0014003800b106a1d5429780570fee2b342ea8833101a20f42a887bf0eaa1cfc516888b00461c7c09b86730cc21b6438384c703a1015e023800500161d5441a80070f7e230c192805704f220342a8879f127620ec053830d04a6235432e89f90b7603ec16f8833058224ac11e8357111622bc03a40578016228a01bc4450fae20cc277888a805f20fc216831f13c6203c221400b9066002c01b8005107a00bc02a8057008e20fc18f842d0016278c0178005006e20cc02a801c80af20dc25d82f0803b001441e87dd0e7e0074516883514be1fdc1d8803f041620944c9823700da028c1cc851b112a2aa44c7856504aa093c3cb86f105621f4400180390942049c29183490591015641a883b00f2297a017c007000a00dc4198079167615440778b51155a28cc023877313661a4c02a883f107a268c05b8769115a1ce4604800b0e9600bc4278a2d0e7e15d418f8c1b1792264c50483ab106e2a0c397842d13c60d8405884690892247449c825b10ba218c5d088f308f6240c1548289062e0a54618891113322ea41e2810517161b4c52f835880ab002c0028551106600dc03c8a2d107a1cfc41f8047153620ec129840f061a0c7c00d83b3142a0d7446a80f110860d9c365806507ea0f9c17484b5126a015417c8187036610e441b400b800a00dc4198839001603ba01bcaad000e20fc0238057041e20d43b98a33143e0f5447484b701662b4412187690e7211140028279017207ec16d867f023e04841cf8575107a1d2c1978c1b005e2f2441989b305e21f740738837150600dc59d85f7134610b44f183e10ba6132c5d080cf01ba28b441e82250aa21f1c0f484970b82056c3d285410ca2017c31440cf81622e2c51e8a6716a211bc4798125063611ec3f487e70d52266423c886308ee0a641728c31057a0c5c60483d28173020c1248744816720fc0238057014f20ec4e6844503f60b64175405780ae011c41c83a1088a114a02bc0051072015c3b087630dae20ca02bc835000e20f441c80050aa61e9402b82250aa207a43e388330f0a1d0c24b802b02b6017e3fb85410cde06fa02bc83f00be00fc41d830d008e001441c87c7107a20cc02b827f0165017e41c8005106a017c1b5883280bf001441d839f008e0e7402bc83d107211144198785092e19bc01180b903410146533893710ba23cc23d804d907e306c2ba80de808f20cc026883b000a20f451680470ec20142023c005009a015c105803f1812001c0538079167600bc556883d1076011c51989a301c601143b4853d01ba1cfc02f874b022e20fc2ba87391716306c0d8869d10061c7c4128a4305561c9c0518399157a033c4d98a3301c601143b480dd0aa21e9407088d114c1033e022876900f21d2c39c8a211552)))) (q (q (ReplayFast.packedGroup 6 0x1ce4568801c806b081c02e8089014100be10f867a804f20e43a58b51167620dc31c87e3123a0f1453688810da61ce450e402597421ce41c4400d81262182002c00d000a1d843b1894910650016063802f00da0014418820710762a340348085004a05b4109862510690096418820702da20ec03487fd061a094c04f83ef090225cc3468a39006a009c02480aa801b00bc41d80c7106201a40368207010a2a340b68411117a01fc34680a10052029402c82b1001a1f7c012848080ff20ec4188083049606aa036c86b106500be01788328063081c0b6841100ea257c049402f805e20dc0c380050e3e1b6439f8993145a146c40886db0fda177409b883f063e02e4384870d00da2a6c3cb82a10062031c2088831040e05b444584ef03460ecc2688549000604ec38d811c80db20c4103809680a7025c341402f800a20c406380c3018e2acc3ee8411016e001441880c70fba01cc103809715de05b4208802f104a171c02980051062031c03985c7040e025c577841115ea0b7403f806d0fa21efc44b883f056210b439f8a2d00462a6c3b0867507661dfc12a835c80db001446187610045014e260806d05b6017447580290142093c142851b0a2e25d43cb402f8fba00bc0098053104900be3ee8831018e10445778af508fe00bc4be859a805f2acc41887dd018e081c04b8aef08222bd423f80990d1a05b415682db00ba28140dd81c10a3602f40028831040e025c00d83b3074e0e2c54e802f061202ba05ec5f711d6113438f40b7817a20c402e80b7140902f641280051062081c04b80c502c602f441f40c58982014a061c8390e861f1c193802b00e60eac46140bd8eaa2ada05bc831040e02243ef84b303320592029c0c71062081c04b8aef08222bd423f809902da130c029803b0eaa1efc539879f0bed02be1ad84390882136204cc0051062020c1208249107e207437c4097906215942a8812880f72bbc2088af508fe00ec26183090036081c0b68a05031606ec0e08097144e0f040a8804080e702dc41a4053907e0c7c4be84c3055a00ec0958958800b20f4419873f000a05b42228831022e1c72006c0f905dd0016227807b02da1114418820703ea04840028325073e20cc0b9883b00ca1ff2002c07b088a20c4006883700a601cc0b6820703ea0cf42ee8005064a104403a839f107a02f441984d10e7e02bc4a480010346260c02e8099106201ec2088005106605b41928075107a05dc187871e813320e4419883d0e3e0c3c0148549013220fa057c83d018a216409f883880e713bc419888a80a720f400688371022014c27788330c96134411f873f0a85014e4198831001a20dc222833d00e620e441e83251022216c28984d10e7e20fc07586fd00a6097c21480ec80e701ec4188005017a20f40068037106d014e03d816d088a20c410381f5023e048426c800500e620ec029818e80f720c40068007107a02f403d800d106e176c418800708221584103816d0c8207c4039883b00d2030c0c7407b906e00dc41c405390761204034830d013e0ab4029879c80c3092437c400d906620c4192820701a620fc222810d0eca003441d80af107a111407d820702da07d407b8113093a04243df82d2801b20f4069883f0e7e003400880d8801b1114103816d018e063c086800d088a004c03d400d80c2003403d4061882a05b4156848100c20694201407b956601ea086c83d09de1cfc38e40d9861a01a420a8017010600cc13e88a9048e097c17a87110e09034e222816700e620ec37a82d9010620c44c183e91565031e003883080e701cc41940b9907a1cac38f4073911602e441e8831040e05b42228119022603bc07b84ef01f6045c10a832f018e05140698a55086220444018073106e1c7c4ad808304420c3c21a85f51306137407587d101b1034e0868913107a20c40b6844509de03ec08b84e7028a283205cc83d1062081c0b68445023213bc003883904f2178438f830f082202e40d1898302ee034c501414582da20c400384ef040e10440d1832f0fba209454b8176805f001c577802e827f068c0bb412b800e2bbc348410d8e7e20f2084c73f125d03de00380bc818720ec1868279064a0e7c12988d5018612d417440af906621aa04fc083015d0206360883280f7081c0fb4077929220ca02dc369015a016a039c4110862241c4a2883680ab247402a406b85c62102019c83b090200ca00fc8310ee620d406a800700e60814035844d003e01ac03987291079007e01f8129010201ec00f8077013d007e3b988350762007c522812b0ea6093c4c7889501ee20e43e3839081030ec401f80d5003e2914031805d02561d4c127808101ee263a03dc1930312108c1a5406b821a04244208073121a23f42508773106a035403d8007040a291c52285b30b7204fc514834b0de6189c03582550326052c11586650cc60ad41c680f309720ce40a2878f100620f417687990f4e12920a5c773106a08141d8803f00e604fc1a58007121a23f4250810d0de601ac0c9862704aa007c29b8839029601dc4a589f6829711fc14688251065051641f8369148e0cdc1a883b304ce14943e885850b1220e41b08546827f04244208073148e29142d985b90fde1fcc41e84a50f8104360848773106a001c109812f066e1b3a084c0070ee620d405bc079016d0326525876911ba) (q (ReplayFast.packedGroup 6 0xc3c3958b3b076e1d2c021813f0036022c23f803d0656287c2b6889b018a1174260885109862e8408585eb02ba092401d825f0e221c3436e865b058a0ac413a814701920dd455680fb02e205fa013c83d004e154429987bf002226a43cd875714620c2c40d808d092a1a540f48a370e1a2842013c831018e01ca010c011107a1ca438f4015971620c406a813a801305b418f80c70822013c418801b040e2a5c01c8015001220f4419830f107a1cfc3e0400980122e2c03489cd02b6063c47181a312fe12ac05385490902036c1d3812680132acc556883d018e29b44d9845b076e00444198831040e0c7c00a817d143e0ee422e87690a061cfc1768b3b0a7a007c6048739174200e42088bc914ce21740048c0917922e840638a6d08b60edc00889a3143e0ee422e87690a0614f439c8a6710ba20c40398039063e15d401084311036306c08f890308f623cc49b817f03d6032a010c4d118122f245d0883d018e29b422d83b70022268c50f83b908ba1da4281853d0e72299c42e831f0822013c418801b00721d2c2ba8aeb15761b0401f825f0e2205fc4e28667015a1ada004c8371506008c2168a73004204ac46e8937025a28cc4798097158e2b4423d8027001100fe0088739107a2e845e4893711e611ec43680ed0152009415483c51206247460d83b516a1005641e8833002a0c3c38f4015907a00444198831063e2a5c04084ef00761cfc01c8411009e00fc00d8207002a016c1a980cd09820bb42614081907a20cc39f808e809f05b42208429013d00fe00d841103920514356814a8073004441c842b10720e84418883d040e20e4060830f009e287c01f814d01aa0ec409a80fd10ca00e4098404f907a02ac41880c700e620e4008873b011e02cc60d831f152e05b4103841103461a840918739174230245568b3b169e29b45e48575009e25fc1dc8b8b08ba038c533876910ba044a027c0ab02da048c41e88390e76004439c8ba11062031c039831f152e30241038aad16762d3c2088a6d179215d404780c103460ee4350845d01c61da4456804f10ba02cc60d811f120611ec4798a3d01022e2c0348aae816720e439d89a90cee1dac08182090df902061dc80c7082229b451e89391716196c48e8481004627fc04040ab907228d441940a58dd21e32002c91d000901de43a883080df20ec059801080a320e441e89a913d210da027c26b05061ce45174023906e2a0c1d140118046054c41c88350f8e004441e88c3088e20cc02c80831291004641d8831027603343fe801109021a344bf4023906220ec08b8069083e0294186825312e6008c00888a7009e05b4103815b13ea033c260806e809f008c41880f71075008e08b88311076008c05f883702c21c82011c077004605bc3c8810902c220da011c1171062029441d8253061a008c4bb807712e6107c0348207001a029441d8831061a17241d98153106a15443cc402380ee054c41a88c302b2054c41e8117106202945e48277174220ec186825312e62cec0218a1f07aa29b41db841f00d230245c6802310661cfc4358a43155a081c1dc8029014e117444682ff0ed203ac055853d106e2a0c1d18050804720cc0a98835107a045c41880a5179201dc4618ba110760c3412989731676010c50f83d514da0edc20f8c09171a008c39f8a2d132621ac16e80e5155a130400a8837150611541038769077200ec31c804f11ba14f444687e305fe030c02841598f7e20fa03bc83d0106016403b888b106502960528ac3107620c44bf8158814b20cc0a988350f561a7402c8551014a008a0adc2070109030e3b880c282b320ec0348207010a12043fe415382a6089c41d4153906613bc4b140b590721f1c24b80b4825f1e6c4f387a28253059c4d240498bde0124428411188f6015a06bcbc9106e18e45418739174229b41ea83b708aa1da44568a3d11e603e401283c5123a1f8c1dc88dc812b20d40888128806b0254418403381ee035c42040178bde0c740ff40118022005c0194015806a20c2009c013002904660b6812e81ef081c0038a8c8153046407b828a800b02a40028182814f001c0534027822e009a064c3b90191028e00780a280e301c441840fd81fa20c2067c007019d04560028114807b001c01e4139827220c203ac075106105462f0883c826b001c09a40b3816620c205fc831017e2102042c0070109052e0038a04829305b40028a24828b001c4134143800e1f6209fc00715dd04ee003899c80fb01f41b94123800e29b41cd83b68243048429987bf0abe175a090c64306f214cc3df856108b2167447b82af04ca0ca2089c8ad10c628f407b88f3062e11ec170811281eb28cc23480f4823f218c07b82a90233044c18b4007800e20c208bc0071061044e21380050e99015e002805681ff03fc420410d82462102084c8111081039e073884081f700140ac40f9800a0c1a07bc005051d0026002800881db001419140eb830e2102074c1431081037606e884081b300140a440d392762102062c005035d030e3828840817b1db442040b78bbe2102057c751108102ae3178840814b195442040a18ab6210204fc00507fd0266401884081071d84420407f8fde2102036c5dd108101663b18840809320c4003816b11ad0016002883c804303a41e88a7314b200840c2401d87aa23a446e8bc91742) (ReplayFast.packedGroup 6 0x1c10381a3063a0e7c1c9807515ee242a000c8c30ee20054418883d106613ac41b84e7001a29f402b805b0056000401089a3155a26cc003871b016a1edc02488d102fd005649b801510ba013454a806d08f5009e00f883d106620dc019804a803f20c441e84ef040e004c4198007106e20ec034841f038e12ac01480670702012a009c83d106613ac273883700ae05bc02d400d80ca013c013883d106620dc0238051007620c40ab883d00a220cc39f804714fa2ab40038a6d1366116c1db8693124a1da40278b3b003e2a0446e8a33004e01944d180a3099600dc5c58c0900e22f24103883700c61dd45218039023215d421186e503462a5409b883916a2306c3a5891d001a0e7c009831d045d00ee02e82af0dce00ea032c8330e3d00de0278027107a20cc41b805709a2011c39f805100661c1c01b8833106e09a438f86e9007100de015894900ca1a22019c8330dbe1c7a013c831106e20cc325883d10760044037830d04a6107c02580370066009c0bb8838809f20c441b88330c9620f4103804f0fba20ca027c83b00d20c34129841f009600cc2278381005201aa006c011127200341e2885d036a11ec027407980c61b82039c831040e0252038c83114fa2ab40038a6d071e0eb400f85d31346028a028c14110661244028406d877606d2035c0270561019e0498174804f20ec0338af08007000c01340658006029202cc00300b1018e001808280c3000c069405f800603fa02ec0030219016e001806a80af000c08440558006039a026c0030099014600181a1108100de00180371081013e00180de8097000c0754047800603a2022c00301b900fe0018a28807b000c254403b800602da01cc00310bd00c600180ae8057000c050402580060262010c003149d0076001807e8037000c036401980061e3a00bc83916a20022009c44d0e5205da004cb3b0d2d000e00180c700e620c2001c013001220cc001894e8027002c004400382f620f40638009088a08e40b68279073e0c9401c883b00621044418873f02ba0fe401d85ad0446192c00180ef106e27542fb8128801320fc00c8a7d001220c4222811b0026005a00cc83f0012111441e80c7107e036441b80250c82153401e8b3b150229b451984510ee600242ba832f183600e441d873917422e2c208883118122f240b689d701e220e45a8874b041e034450f802114ce2b4422e88dd10ba04cc20e8863115a006400d847b00ae00745478046804b20f441f80d9106e0024197841102da275c01c883b106215440128a57067a03c2012caad007a2cec063883f01b22a045368a3308a21dcc2ba8009183600e441d873917422e2c4188c09179220e45a8820f01a2287c0108a6715a2117446e885d06ee04cc0158863089600940da8110807b00e441d841b106500ee2a8810e807329f401c8009001620fa01cc83100d2056c20883250292045416b868c8063081c418402f88b60edc22e86530136079a015ca6d06ee0152013c01117421ce402f4021943e0ee2002ca510009006e39c87c8802b24dc199400d92720c0a005c0c7107a20cc4a780271062002c2a88072801720c40058837004e104457a8833001a1efc00d807305a6221c00f8639146626cc3498045150629b446e8a4b052611c459d853d0e962f2400887390e7e00ac4d1807108d2231c2658015118e20cc418810112722d443638a35029d00561308021155a2364363801510fa1bac3244015955a1d2c59d8a6d00222d44369821d072a03e44148999002a287c1eb40218e7e13b438e401b804220ca006c00d003620c402888748037003441c800b106e009c3df8831074200bc41a88c30eb21d5c36b8832801b004409e80e10072009c0058837106204fc2088207155a1efc59d80970116006c50f800d00ba223c3cd83b300622e2c4f3802710620c341298065050e012c35a4031801620dc01384111062004439c8ba1008629b41ea83b708aa1da429e8207012e2bd409f86a1107a299c06b8b5110fa10dc3ac8757129220ca006c011106220dc39c8ba11676010c0708a6d07aa0edc22a87690a7a04fc2088af508fe022c10380970d42059c195889b018a1304018885107662b1c5a888ad04d6035c5c58069061a1204143807b048a003201cc8330ef21d5c3ac8087107a1cfc0474027804e081c418402d8bee00b437c804114e60aec14f4027812e02f2005c00b1062081c50787bf012e1e5a005c7bf1062001c039883d0016081c3d080970a661e5c3ac87571066192c0134031898201844284027855e0274138401b800e01e401e400b80221ce40ab8155004e2d4441c85330f7e20c4604800b146620cc4d9864b0d260b3441e80c7042e00240b684e70e7e02445368c19003e081c4ea8689024211745e48b3b01a21cac39389a3155a1da43a58073012e22b41f689090f06138c07a891d1272096c42e811f120611ec1ca83c5020a2e2c369821303b5002e00d816d107a085c0708411099e004440d815705b6055401388390a6620c4419864b09ce1cfc048896d154e17ec24285050a0e0c3c395872701e608c4131858f0b1a21d4045818d0286052c15a8031019a018c08e84c108fe1e9400584c28037002460c883d042e03842088a6d1812133c008881b0e72055c16d8155004e2d4441c88310c72059c52c8833136625b4553845b1346))) (q (ReplayFast.packedGroup 4 0x20c400288390e761c6453e806902c2081c227800d03f220cc29d8497005200464188001107e05841038007027e064c348831d032e066c05d835e801b0004418800700d2058410385cf130220d2002c83100020014003806902c2081c09f841f130220d42a88061107e04e4008805f106500160008831061a2e8400a8a7d02c2001c09f872102ee002c00688311792081c03480850982022400282850905001641880011676010c556800714da081c03481611302287c1ea83b708aa1da429e8721061a04fc0bb800b107e15d460d8253083e30243a58035066e014c5a880051362008a006c831000220fc003816100d2081c0c981bb0e4204fc23f825309fa0c34020800d12ee0cfc1a283af127e004c1b04015906200040b0800700d2081c0c9819d002a20cc008804b0dbe1c7a00ac001106229f4103816103f220cc277888a8027224c1e781fc801b0004418830d0b92267a000c833111620f441984eb09ce20dc000883f039600f2000c833003e1f7441e883309d620dc02b8001084600e402e826915d50006418883d1066003453e84ef040e004c20084e70e3e0c3c00f80b9155a001c5368a811366268c017876908b601f42388b3b0a7a009c5c584eb00ee30245e4883700ae016c010801b005600e400e86db0dca2edc01880011062) (q (ReplayFast.packedGroup 3 0x34002883b1716001c5368aad107e306c004873f106500260098991024613140688c09020e15d450f8003077227cc00440119062081c04b400d800220c4002883b14fa20cc39f801302c2081c0398551024a01140fc82210432088c0a880b90e3e01544c9830f0e4e00344188001073e04fc0b08207000e09e40bb802d14b20d042118019007e25a2006c839141a02c40128912800b20c4000800d001620fc00288390f8e1cec009871900d2081c1298097025e00a4095400d800220c400288390e76004c006871914fa001c0348161040e20cc52a849703f208840c983110022094c0de8816802713bc38e400d8002) (ReplayFast.packedGroup 2 0x107a20c4000800d040e004403c805300b21b5c41940018002001441d87dd10650006418800d0002002c41f857514fa2ab40038a6d14661144007845d0ed2306c5a88839179200145c580d1002e30240014001801a002c418800114fa087c5a888391792))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000840400000080001000000000000020044020000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000840400000080001000000000000020044020000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000840400000080001000000000000020044020000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 77, 86, 90, 101, 156, 175, 202, 210, 215, 228, 235, 250] 0x400081000840400000080001000000000000020044020000820000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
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
