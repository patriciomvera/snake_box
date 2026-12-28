import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023846e8d1)) (.fork (leaf 0x15e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6565234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd5da4346)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x146685508))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe2dbe24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x20238460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbf57723a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb2362)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe7dc8250)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba56d236)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc2a835) (leaf 0x133836))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd9dac248)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c23746d89d)) (.fork (leaf 0x11e23445883) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1288a0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2744681d) (leaf 0x144681286))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10b13f) (leaf 0xea1541a815)) (.fork (leaf 0x1da2c45682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb255d2b8)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xeb5cf252)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8569236)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc5388f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd7da8248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc8589310)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1822c457831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4781f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe3dc037e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x102139) (leaf 0x87)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394628a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdedb624c)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1d632c5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122894)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63cc758e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe95cb252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10a169) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d2394718a5)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023c4778b1)) (.fork (leaf 0x17a2744d81d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x1d62b45588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a89d)) (.fork (leaf 0x19623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1822c456831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6a054)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4d82302)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63746d85b)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x10615f) (leaf 0xe0dba372)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd45a1246)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4561234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1422744c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xed5d3254)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c629451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11b806)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x124818)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758730c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f81f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe35bf24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x85)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc05792f0)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c64859)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12681c)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x129822)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a26c4681d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1622b454831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe05b9370)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc39853) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b44682d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62744d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x123816)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c48821) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12a8a4)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd8daa248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x120890)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe45c1380)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x4f01e)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10413f) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd159b244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb155b2b4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f899) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xea5cd252)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d80a)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x107145) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5388f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744a88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c62895)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1622b448831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe75c7250)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x1aa2744a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f88e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x10915f) (leaf 0x12789e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd55a3246)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5563234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227448821) (leaf 0x14785e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63cc758db)) (.fork (leaf 0x16629451883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e27c4780f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb6d66234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc758723e)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f636c6985b)) (.fork (leaf 0x18628c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4d897) (leaf 0x144858))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe2dbe37a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbfd782ee)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c437851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xda1341680d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xced96242)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8d3)) (leaf 0x1171b1))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10a163) (leaf 0xe7dc838e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbbd702de)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x18620c21803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe5dc4250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa25449815) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe05b924c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1762744d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844f891) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12a824)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110a1f)) (.fork (leaf 0x1c62cc51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2c4578a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d81d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd85a9248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1181e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120810)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe45c124e)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105139) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc53827) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1d439853) (leaf 0x131832))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2c4568ab) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe9dcc252)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbdd742e6)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b124a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba354698c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e22c456891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe6dc638a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x72064)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11f80e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10815f) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd4da2246)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb4d62234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844e891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a433849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb7d68236)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc558a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x124898)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc7d8830e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x15224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822c457891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe35bf37c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0x104a07) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12689c)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0x1021c428831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1298a2)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x16224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbcd722e2)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1822c456891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x6704e)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc4581300)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x20220430841) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0x10115f) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45682d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x123896)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c6785f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a804)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xecdd2254)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc588af) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2744d895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd95ab248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c457831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x17a2744681d) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x10613f) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x102159) (leaf 0xd1d9c244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x138840))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb1d5c2b6)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xeadce252)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b899)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x109145) (leaf 0x20238440861)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744a81d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdcdb224a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x10c16f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e22c456831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c738c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe25bd24e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3646b897)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x620bc1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd5da4246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb5d64234)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1c22844e821) (leaf 0x1478de))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc643a8a38865f223c55c888c865b179436887ac8657185430643299d0e063c744432786fe2a6c1bd43259b2a36aa18cce0b030a3832187cea9061d0c563988a3285cf0b9c759430f85ce3ac2185c487151611fa177c2ef0bb10bc611c8a8904690bbe55685da85db15ac29442eb8922120a174c6b90d7a292a173cead03223aba170c2e114590b964fe8a1885c728cc42582ad13d204e4396811f02d10b862e98abb0ba90b7e085816885bb1c0437e815a85b728cc3988acf0e510b460ee8236858b1aa456186aa821304240b4413d827a28e215cc85702b50ade51b82b715220c4215bc315146d0ad637d8a3e8567154c51942b184c208fa157c2c1057604fa044c0890a7e28e209cc8850272222a156ca3313d21c9a155c16f0de6184c30642a78492077411d42a1947e270457189bc853f28ac042824901750a762dd8a2a853727b4519428b912a0a2a14cc39306fa0a461a18345027d04f609e8871051722640b442898b7e28aa143c0e501ce0582142c8371076056a09eca3910da04f4438428386760cdc09f428194560e7403d80b684ff0b1c0f7427d94560e7404480b684f70d0419f813e84f30c6c190816084ef3b3c76f41e983d2342213ac1e91a0d09c60f48d0484df07a4681426d83d234020cdc19b183909ae0cd8c1a84d3066c60c425b8336305a12cc19b182906c60d88c0e84a306c460642318362302a116c1b1181108ae0d88c06836b06d45f84209836a2fba103c1b517d9080e0da8bea840306d45f441fd80162f820e3c1c7171d07ee0e38b8c83f3071c5c541f7838e2e220d7c1af16dd06de0db8b5e83eb06dc5ae41bb83762d420d1c1bb169d06765a0819d03462cca0f9c19d165d07c63e18a3a83df0e341be41ed8b0a281c3b541eb8be217cc525405380a6013402885d30f3628c20f4ccfd000233fa0d6c1ad1461073603d80728397243c488815a8393280c4b541bf96ce2da4045c53d011628e20dacbe502de2f9a0d8cc03180a04ae095862b146504ae518812b147906ae5f98a7b17e9067e60f8c2102a9066e60881791825065e5e88bcf174a29d45d3400b9726002c0e281c71796065c5bf8b8f173e002c0e381af1796065c5e68bb3176a2e945d38b9b171a07245be4197977a2eec5ba8a7316ed002e0e581cd038e2e440e28b83037e2dcc0db8b65036a066c0cf81ab0362065c0058edd1db62bd2005c00b1605065e0cb8b10836306c458d41ab83562ca20cfc19f1671066e0cd8b48836b06d45ab41cd97262e8a0e5c1c7038a06bc5db8bb9174a2e9c5c98b9f171e2e040e4cb6f16ce29bc5b4419d833a2c740b58b1e833b067459041c7970a05c45c341c5835e06fc5b841af838a071c0d781a3033a2d0c5a28b3d16622ccc5968b2101ba2c7a0e3c1bb16a507160db8b60837f06fc0dd81b516a906fe0db8b6283772d2c0018b4c836f2d640b68b5a836b066c0d78b468337067c0cd8b36833f06ac0cf8b26835706c40d58b18836306c40da8edb1db22bca0dac00b160106c60cb8b0e835f066c0d18b348337067c0cd8b24833f06ac0cf8b16835706ac0d78ed91dae2bc20d7c00b15fd06ae0cb8b0c8347066c0ce8b228337067c0cd8b14833f067c0d18ed71daa2bba0d1c00b15f9067e0cb8b0a833b066c589819d033e3b4c7688aea833f002c57c419d832e2c1a0cdc19b033a3b547698aec833b002c57d419b9612065e5138b048017288c57b400980122aa4005419580122a9c005419180122a94005418f80122a8c005418580122a7c005400780122a340054005800a296c0034179800a29640034171800a295c0034003800a295400340018002294c001416f80022944001416d8002293c001416b800229340014169945228945234161944e288c522415b944a28a4521413f9446289c520413d8fae001a09dc7d5000d04e63e98006826f1ee400141358f62000a099c7af000504c63218006825f18fc003412d8c7a001a091c63b000d048631b8006823f18d400341118c66001a087c60b0005043630180028217159c00341098aca001a083c557000d041628d80068207146400341018a2e001a07fc515000d03d6289800681e7144400340e38a1e001a070c50d000d037e269800281bb134400140db800e133c00240d7800e133400240d5800e132c00240d3800e132400240d1800e131c00240cf800e131400240cb8006130c00040c78006130400040c5800612fc00040c3800612f400040b5800612ec00040b3800612e400040b1801212dc00540af89660022055c4ad001102a62518008814f119c00440a587920022051c2b5000902861588004813f0abc002409d855a001204dc28b000102661448000812f0a14000409385060002048c2790011020e09f8004810304f4002407582760012038c139000901be09b800480db04d4002406b82660012034c1310009019e097800480cb04b4002406382220002030c0a70009017e052800480bb028c002405781420012027c09f0009011604e800480870264002402f812e0012015c069000900a60338004804f0194002402580be0012011c05d000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3b120e3c1c71d9909de13b83e303f63b0a1f1c1c71d950ca61948e8507c639ea194c3291d1d101e2038e8307c639e2203c3291d190f7e1ef8e8107c639da1efc3291d1509d613a83af1c1109d618c8e1684e309c41d78e0684e30c6470a426f84de0ebc701426f86323842134c26904de0f84693426f87ea34d2134c3eb1a85096e12d826907c23492134c3f51a65096e1f58d40846308c412d83e11a45096e1fa8d3084630fac69f422d845a08c41f08d2084630fd4697422d87d634f20f4c1e9045a10e4676422d87f233ea101c275040610e4675420387f233e20fbc27103ee10e467441f787f233da0fac26f03ea10e467341f587f233d20f9c1f304d206ec5fd823083e7067c61341bf837e096c116820317f106fe0cf8c24834707dc1ef81bf03ea068c0f98406876737bc1ca8dec82eb23ec51683b3146d05ce0b98a3502ea01d41b244d582da14cc29443cb92e6115c51b432b82d60f2a172c16f0655044e0b781590252044a004c00905c90bb60b682ec851328ac2dc8ab30511134e11b8a83047512162428a3e89a31ab451844cf8d6628c2266c485147d11fe23f8a3e87f70fec51e44cb8e5e28ca264c72d1465131e3948a32898b001c3d644c38d6228c21aac3551471130600087ba895324bc51d4191832227d20cac195095102ee05d8a2a897f16dc51544bd82e215a225dc86f1471023e1598a27011d0a36000828c897321c451c44b78006147a1e7c16f02250d661ac8a38830b06141e744b582f21912039c16d00e502fe05f8a2a816f02dc51540b9817228aa05ec0bd14550bd617a8a3488d305ac01641b3836628c2179c2f314690ff61fe8a3c880b101451e4403880628f2200c401147905060bc8140831f063c23444b382de183217ec2fd14690bee17d8a3485ef0bdc51a44b1926228ea257c933147512b649a8a3a895706545094317862e28da186c30d146d129e4de8a3e8947270451f44a18012286224fc9b9147d12764958a3a892f270c51f4495937e28fa249c9bb147d12062408a3e89171764516448782da14a2241c5dd145911d62e98a2c88e7176c51644718baa28b2103c5d7145907e600484b4807f00fc51a41bb840e07e45ec8bdb17a22f3c0cb847103f22f640cb8bcf17a22f6c2f48bbd17822eac5c981ba88e328ac0768bbb17822eac5c981ba83f307e4238847303f22e4c0dd8bad172a07dc1ef81bf03ea068c20381f316562984596447383f22e9c5d58b93037511c65d28bab172606ea237cdc306923712235cc550d7e315a233c8ad1162292a203c407167d0e861d08ea288cb0e8475041f983f22f1a0dfc1bf16d50f7e1ef8b78805728d401d802b05ed118e15e8a3688c3076c03e445f9cfa39fc22b8a3c88bb11442218a4888b70e4c51a44599ae20c8c6b9407d82da0cec03e4453994e1cf4654444f9b86226c6e2444d994e1d0c654444791da28b204fca3505ea027c17b44418d9a07540b4800502c110e6671826719c110ce3938a3285f30be451a442f84ce1e4c3ca8a31145a115402a81ac885704a45198793146110a61c08a9506f5108651b82bd0752011a20ec8971126292a20cca2b017e297c05d42ad946615441564417889e0524216440f8ca619640ad426784ce28cc3d08a2c881b093411b440b849a08dc1ffc1e703ca04fa1d5c3a9075628b41b3c5510ba50c2e1858a3e8627054c11b41fd86ce226c51c41c5862628da0dac6670cd2056a0d8c3ff147906be0b584dc8357198c32e815a8137018c04d813e8337210c41f815a801706ac205819b036206dc60081b500162e4c0d78b9b03fa065c5d7400b83fa065c0e28bb31792002c5f1440b833e30aa0d5cc3f187a102c0d58c2e881706dc5fe825104d608260cf8c28836f082420581f9179206dc0e28bb488172f7c0fc8bc517762ef45ee8bd114ee2f3a0fcc1b717622e4c0ddc19d172d06de0ce81af173906760fc840b081a06dc0dd8407033910360df8b6c88170f7c5bd4407946e102c2038a2d167a140459d440b94622cf402d8b3a880f2cec02c8b3c87f333bc0038cf087eb34a40028d2a87d728d469b82cb1a710ebe1f58a2d1bfa0ebc6ff43eb9bfa23ec6ff43e3946a39cc21f8e74874328ec74f83a11d3907ee75f81951d81071e76380091d9107160d78ba1038e0f7c0e28b7e835f07ec1f181bf035d0f8e1ef8b7c837f2d9c0df8a2b010e2da21f0ca371a3a346c1548a3c844b329c1128ca887bf2dd41598b7687bb2f3c5e885fd0bf205a203ec07d00e50f5651f89c11386215c16e43d3947e274437589c0879b24144bf8970879715b427184dc879315ac2b6815a878f39442058e52878b075c524411194620d5c08886ac878728fc4dc8adf13810efe4b68ac712e90ef61d08a3a8777120c51f43b9945a16141d8c7990ba5011e51b827902c2011c15b43ad920e24240ad43a193a6124c51f4107945a175c083839b8bc605a21bac3a906fd0dce2de8a2a86e3273c1b14369947221c45698872820f28b42eb81070ba50d9613c82f686c721b451c4361925a28ea1afc7750ef228ac1ce835d810a02da1adc8af116605a2107c20f14d6084a1abc6a9146108e613081450471016602c8a368573216415c4353946e0ea415b43518e8a1cfc525434b8d622ab43574349915622940b44311862228da19acc5b18e10cce4478ab71111)) (q (ReplayFast.packedGroup 6 0x35fc6c084591aca35146a746239af635f422c8d4509b5188612484d28c33105451e405380a611a2309ca3b139e141e3df8360801707ec283800b1882070a005c1f30015117e70c83db1c3507ee5f9811d17e9068e22f8a36808328d40fd8041034516662cc8a3487670ecc51a460f873e28aa306cebd038d182e2bf854b090d00be021802f017518260a8804c8c0f054c216c449085918162358c2e8c0705440794601928e25140b445ff82b606ac2c1c58309f206ba2fdcbd101da2f3a2fcc38f070d17ce2bf858302b504164ff8104809b013407945f1940624144e240f3806211a206fc0f3020611c206ec0df01ba11d22f6c48b01c611d22f5ca3f13d2129a2eec5e50bce292a0f8ca3903e2176e29d83628bb32acc198444b889610b2176c54b05d9175e13082f08bab0a94146439f8baa0e7c51a45d591ba28e22e9c03508d11746516855105c10b161628a308b9f17b42f58a4a8b9b28c435b8627099d172e35b81688b8b27a42a888848b87329c3a38ca8837f11ac62183ae833b368c6db8dcc832f06740cb81be8b830b2416185a48b7f35ec2decd4f1ac9100e72889471ca5009605d8025016d070e62a81c318ad042e0858a32836328f40d88a91080516ee44c8547111516e67188e448b6f082413545b598aa1b3462b45b3993616c663e8c848b5f28c45198627098604bc18a45ad946228cc31384cb025e130a2d5cca70e9632a21adcdc306b6371208fc4c9023e10ca2d4c2d5059e04fa2d2c1d903b604fa2d1cd9b1b45168662a86c518ad042e2a4888b021613222cfc9e90aa20ab408f84c8894f125457484a68113022429d80b681fb2f445e780f781ee03f40b0459d8966056a2cdcdbb1ba1166668582971a19165e02884448b2b03fc07084708b270a2c4454591871e0df2207c40f12d9163e7248e5c8b17057c51841fd83fa05822c4c535080e0b9c27e8209061e09aa082c991094103d607a810508e108e612682388af31ce40b4457584c629222b4c381152e0df22b3cc85193515962988486821328b42a8888b0272042424544ad871e0e02096c361025a12b211ac235150208ea2b1ca330c4e1cdc265456182620484265420789062adc103455f945a17842a3848a8abb1244240455b8a9a121a2acc665081915563ba8554852f07c414b8a388aaf1dc42aac6490ed50f6e4898a3f07b628f22a9c11902520f3a2a2ca2b0a6e178414e45438cae1daa045c08b14550d76515825306b91116018814708d10fa651881c1088a063c1f481b28a8328fc24881e3077514fe3ca8a328a7b28ac1298079016d14e61ec83d7027d14160c48a7f031513de1298119031513d651f89cf120a124a0b1c03302c611a2278c57d090d13b616b82d9027d13ae485890d02b50c8e1918a34817f28ac05f8a6d017113a67168e4084df387c6f9826e89cf37246ee44e19b3e36e226fcd9f1b6513766bb8d8c89b7352c6b043f99a96359a1f5c3f907d513666568cc089af32b466344a5865a325a220cc81192d10e66408c9c84b30964638419f833e31321facc3318990f860cf8c46875f30cc623426d875e09b427b8e20875f0ebc717426d84da09bc27a8df484db08b42788dde845b07d42768dca83eb07d42758db483eb07d42748da083eb07d42738d8e83eb07d421c8d7883eb07d41fa8d6283eb0f840fa822d04da344a1f0c3e11a9907d61f181f509c233621f1c3b509be330a1dac3a109ba32ba1d0c32d09b63262196c32d09b2320a196c25909ae31ca12cc22b04b23172115c19f045631220e6c16d002609ec0e6419f8402067c61a402d801e00340b5804d055e00b2003c77f000e0cb21b7c175076909ce36281d108810256139809484ef12941b74229894a08a20cec19d0a0906fe0ce8bc1037e0f8c5eb4201833a080413b8bc286530ca41d044fb89f60e8227fc32909fd14d627d84fe8a67393c731452b9c9a398a294ce4f1cc1149e7268e608a4b389c71d45239c4e38e2290cde904e9147e6df8dd68a3b37046ea451b9b7e375228ccd951b59145e6b68d828a2b35bc6c145139ade3612288c2691aad07a666681e88a1f333c0f4450d994632e2285cca51975142663c8c8c8017002c63445078016319a282cbc104010676282819d173114165ca8bac838f3adc0e3426b9d6a071a128ceb71d75082675a8eba836f06dc62841f3836e313a005c1b70016314a0ddc1f3186d06de282820904d609440dd81b717fd14160f98c3a8a0707cc61c41c79d72071a173ceab05cd0e8674d83a089ff3a641d044659d2e119227ece9508c90ca6738832889f739bc19444079cd6101a1efce6707bd0ebe27b8e1c84eb37ec13a42719bf209c218ccdf706320ebc70243198632384a27bc4f509ee37c41d78e0089ef0c6470744f59bb613c66e384ed9b6213ae6ce84e99b16139e6ba84399abe0fd61f08d4884d33464134425b9a2e096a118cd1504610fae688822c87c309b41f583f51a1e0f8468f43f587ea34b21f5c3eb1a7507a666f81e88407337410141f799b607da1fcccd703e909b6270826d07f2335421c8ce487f30fe467944e1997e137e65584dd992a136e63f84d998de135e62c8259988a08ae0cf8c3084032f540df419f87c6067c12c822b17ee2f4c100419f833e308a1f1cbbf04ef2e545d441a3965a068a0fdcb2b0345071e13b81c703f6) (ReplayFast.packedGroup 6 0x5822d6ca330b5e2ae42d6474d9c5238c220cc61908311d2e3cd8a2c8e37123c0ca46818d0228e233cc4e302b5155e37885568833104c33c4045808a1062202c07f018101ae03584048d031a0409e46479472225438d4615816a031432386150c5213aa3a4c665046e091a320c4490c810c5e51b831714ce07123a2ca3708aa015418647439456039420c4741836a06ac518824709a51cfe22b841b12e51c2e51f8855093d1516515870b15561512384ca3f120a280c384465399a6095c66841b78ca606dc2ce8c4a836f06dc631459d98aa315c6218a871881115e22b8a3c89d713ac2ce473d867216422f7c5ef0bea05a229fc90514750bc6133853f05e11cee2a885ec84f728fc13d855c838315f42c0815a837b07040de8a488e6b14bc2434731910a2b6c443472f92ea2b144b5472d985e0fd462f8c61038631041d7472b89721ca61ca8a348e4f0ea42d483268e2b0af438a4725848e169411b47238f2a15bc2454543940a1e542b785428e4315bc3b5471f91da016e0ba837e80b3016c02c8a2c8e3b0214106471b8f8213ea38cc39114911c5e12482368e2b0e341c247138c92139a385ca2b0a6e17841b9470990821bd2383cca7043e32a237fc7ef0fe20b7237ac9cf0dbd103e4bf840e8a17142c6488c9e8de71fc44b646e384921b860ee82408dbf28fc2498acf092d14962be85810395148e5dd8b93032d09d613a8524846309d429141f783ee08c20f9c1f318c5194e0db8c648a4b194c29246dd8ca638da134c3191b92378a12dc25b0b3209a46ac46db84b6355232ac25b1aa50c6618c865484e3379c13846d988ae28f2364c9ed1465115e22b8a368c67273c31946c7875a1b22357c0150d8d139e06384e68c27184c51d464f90721aba004c9910011167e068864e8ab3167c51945538cc21562278c6ef0a6213c2166c1430aa5058e1668162839b00340e642bb87ae0aea344c4f90d11156e426855a8823394472983c708210fd628183f48daf1fc43f7815a8dab27a424a46d38de2124a368c9cf147d1b3e2bd87930df61552365cde504e1092e02884688487092c1218a488d93056c0d586290dce185a363c5390ba91ad635a8a3e8d7f24144e784968d6b20e44ea86eb0bd51ace41c89e91115185e30b84b28d630c7417e44a7894e28fa357c9d50d5b1bac33d46ab87520e1a354c3ad077d148629085228a0308ac12c833503863102077c0ef089e28e202dc05b0a0228c2352c8d514711066515807f083101866e6805d8caa378418c405780ae01841084045808a017410845cb8d76172a1b5c6f90dee056a077cdc306d6371200fc021003e2f445e780fd01de28ac31a8a2c8c1b38a47188e4b0a6614d4173860d061e13f4318c631080d1a8e4ec84aa89cf0eb43df84c084df139c137469f871a28e2165c14d02a204fa109c2cb1469028e0518160809f083402782128d3728cc6488453193632c2334ca2b174e19a22edc5db147100263d1800889130ce424884888d2f28c435b862709851a564c5899108391a4651985ed023e0422347c849109a056a217c84d0a9e121a215c42b085d11366538ca9089a1d3452542bb867e0a4c15d85d482cf059c00682cd0066192a346ccb71922326a177c2ef1459192e234813e835f192c27181ae8d17170c2d581688823104452446898c960caa343c24d03190aa61548a3c813f28d417c8a8f05ed00ae04f802b02c11a0e3298e348d0314dc0b44413882628f233fc11d093919f637d867b93d22712219c52f0f7e056a14bc2971469022e3ca8432810f021c04546798c02000c0b04671871e0cf42b4455b8afe156a0eac0b7008a02e20e8cc5518ae07440ea8160873717841cd418b831601b40c6406f841a01bc10840eb946a0a5417e40e981d203ac524466f822e04941e745578f32155a02dc05b146d19ae13d854085530aa451b4669832e08042fd8bba8bb30a0c2c8458989220d520f8ca3913aa07c227dca390bb212ea0d1c1a31c9614cc3188588837707ec6218a31185e070c0dd8c4b18bd117e0d185888767068c27d426d8766117c0fd80410b3209b4720452187661482137c45f076609ba1efc1a307bd0c661d983188a0707ec28143eb8b320faa118c59904610ed60fd8041076a331a12dc59904b514462cc851083e707ec0f9465f83f606ea0cfc04103f6067a0dbc1fb036d12960fd804109490e860fd8041074107d6020859903f607d21f0c04103f60f821f1c1fb00820f8a32cc04103f60ed4660425983f6010412c422b83f60104115420183f60104100419783f601040cb432d83f601041968c9c8a13002c2844535834614d2194c1a3065113fe0d184fe880f068c203452588be1492291c45f0a4509c61d9827084eb0ecc6f582748cab117c711465388be38920acc15902ba04fa0b2c16502ce04fa328c97912fa292a327ca2d01a613cc0834185863a06145244649908a211c0ad45db91aa176a322cca7044632a2321ca35064200e417d4641879628f231fca0509a518f616182c9027d18ee51f86fb13d2127a2a4c549111118e612484d28c6f0534206463597a217a45e7463389d6056c3df89368c2713ac309815a8c63397c71e8e44863f39443008e52863b0c7418f8a488c5f09e415183168c5b02140438362817b28ac05c8a6b01790d76515803d073a0d72315cd5d146e))) (q (q (ReplayFast.packedGroup 6 0xfae32c83ea828f0af41c9868e8097051c025421b994e32a4112821b0e351dae3c986e50ed5204e658805e90233734407cdaf1b6d1d6651a82bd0eb11ece32387b2841b0474106475d945a034c3ae480d867207ba1dac53b13ba1efc43b84bb067219720fbc3b503ed1d6619c838d0eb1202e6d28daf1b6d20266d78dba900f091c0ee823c8a8f0e3c1418568897b28d4231853f0f51120e2a384bc820f28b41cd8483020d201619a843886eb0af41ba440b868a0d0c165840a8e2b0ce438a480393ee273424b480189e611c22dbce59080e0f7c2db43f791aa15c41fb47ff8a9a0bba0ddc1bb0f151cb6396878a8ffb161c36b44278cc2109a3fdc27503450d6e2d085b506b51fe631e85d28fef09e417e47f587ae0b2c20647f397a203c45e747ed8fe21fbc36347eb84c209023f4c45319251f9e00285ee8fcb064c08e83608fc70b2c11b47e1974a28ac6178a2d177618d4280419d833a01723e7c6dd1c91091612282408e9b2e9461787cf066a00143a647df9a8e28d451b8d5d08b2136a25fce4904e21a0a07fc0ff097d148e15e8a368473148c100823917491f7612f85a5048101362918201009a2e920d4cc43035231023edc1dd046d1f6616a86088faf37446d186cb1b6e09d403081a28b5f332410143919ca216bc7294255872209523d4ca35007a1ea20dac1b5075a25ca3eacc5f0f150c0618082f48fa725bc572896a8fa30eb40d589728a7f1d5429f89728f9f2e945158c2f066a14042d083dc81d70c6c07547cd8b4a0dca37aca3f120a1bd2139c27318ad182e36385318a62182a3c7cd7b0f1d1a1e01e868686030c0417941e383c2078c09f42f9946a0b0417c460b8dd2182a3e5ccc503ee353a3e4c335190d1f1e18c82fc865b28b45dd863506591f0e19a844088cb0f7c187c465061d1eee6a88d648f7335ec3c78da28c47188c3c747b784461ed6002868a8f67315462b81d102e21d9a3d8cc870c311a6e00283dc8c33324434d8c9b0c311ebe4e789c480ef33140fb407380ee01ca3d6cba5145628b45dd863509491e0e3aa871885fb0bf451a471b946a0af43c146b1946a0af4358425584aa1c6a358c3190e361ac22dfc5bf0f1d0bf617e8a6305f50f8e1f183ea8b1f149c341858f08bd1e4612381dd0f2107ee12381fa821f39440878e52805b00cc01644f18a9a13c23d5c4591a89137624684cc89b7136c26e47a9946a0e4c17a46d3947e27543694557940a155a0fac1f5089e09ba144c4e50bc60a222a1c6fb0a851e9e37e87a58c5212ca2a4c8990a911cd637c8734884f28243c9876a853b31042138a3081ff03fc14e47a383be1bec12382368f430e941c4837e8b7f357451b8a351a8e11642df465d873e23541be46178cba18a430b479f87fe11fa39ac54f0e691e461308240884f0f843c84425851614dc1b44423873e23541bf441b884e108c212841b146e10b451e45b7865211942db479783c20dca3c8c3350c0a1402311cd5d146e35446b286228a5f23e425042ed8a5e0bb23bcc6470d011dde3df83628ecf1b1436681688447329c1118ca88ebb0e6c2cf84f309072adc24143f78dae0f3e47688cc86e704641e7410187ee0a32070c10306e6038408084d08207038c08184d08abb28fc19c855c8eb31d741c245db8dd20bb2234c7bf0bb50be651a803508d20c2417c45b785ce0c3c2db44fd89fa0c3a3a6c7670eb1068e3bc86dd0e9a068a280c76717261402020c7770ece2e4c020460d8ef21832329c7790345117e3bc845e84db1ddc5c987670ca609b226ec77709b90ed65c98767076914663bb8518864b1ddc192419f9726067a252cb930ece12921d0cb930ece0e820fac7770ece2e4c32981f487c32e4c1f043e397261d9c1f1465997261d9c32c425997261d9c12c422b972608aa0cbcb93032d0cd63b38334865b1d9c5c9832c8a131d9c284400b8ece002c63c8c8e85cf1de4173430f8ef20c3a3c7c7771b211e363b38c768f171d9c63a47898eee364a3c3c3a906f51e0e18c86b08af31cdc2bc477d806a00b2025c03500951806504857b0ed5043e2d781710c010436086810f06c119fe08e84a915ca19fa30cccb318fa110227ac4f50c311dee4bf865712d906363aa818c89eb273c0428a3889af28fc42084f48147086c524405f89ae07da014c05f0052028a092c075042902060408071032504560928115079d1de675286c91d4d1dde6c387771b0e20f46c4477794720cf46c4476d99421a32111c223043e05820a5c665029628c225cca39106a235425c476798d6077c636476187260df23aec30505f900ee01d8321013d1d6e3418e4889b313641f547599726074400f85008d1f0ea41bf44c182b61a3c260469f868e0dea1c1c855109620e434f83828cd32e4c5168bbb0c6a08aa100cb93040219a23abc6551ad11bbe37686ef02b5086613c82190639080610081970c6a2ef238cc97315b225c2219ca3909f610cc1b441138a72044a2ccc66709650c661c48718845b07dc6588cc483f7077411b40418ca60c640fd8599008208b46f141f78ca607da1f5c65307d5080e32982028a1f194c28741e98ca607a23aac43f14691d4e1ce8a388097012c234467b909619ea315cd6b0c551d4651f8a071096127a3a7c56f0ee61daa30bc9090c2d16c665a868d08a616c230cc3bd13a208322d7c4130c32) (ReplayFast.packedGroup 6 0x1bf438083f7147a38a463e8e3d0886114412a8e650a7e086c64887591b3237642278a3508b2351c65e865f036e2e9410083f5075e1c8c6458c8719421a342d786551aba35a46bf878d1012374436586830016142c17385150a3214742908e490a6628ac516863517761154518844109b21f7c4058dcd00ba09bc6d781f482db24140fd8a33029605343e983f3087d04160b68105065228dc51e8a3308aa28c43308a2d0f3228ac51a84591a8e30bc32f81b700162e9410083f50cd21c8c645850b0fc2321c650868d0a2218d45dd8d5d0a2e09ec63e87b1040619546b48d7f0a3232446ae8a3504aa114422183db08aa28c4330873f04360774620845907ca394471e8d47174a113c732844100be353c6b2878f0f1a147417c83f8865328dc2278a3d1b5e28ac22a8a3103ba15746cc8d47185e197c0db800b174a08041fa81050cd21c8c645850b0fc2321c650868d0a2228d422c8c4108a2110c10c81d3065a095405880a31962080c32a8515064a146c714845702da19843e98a2d0f3218d45dd8e931cca35746b48d7f0f1636ec6e882310652113c51e8daf1456115451881dd0aba36646a38c2f0cbe06dc0058ba504020fd408286690e46322c28587e1190e32843468511146a11646208451088608640e9832d04aa02c40518cb10406195428a83250a3638a46b48d7f0f1636ec6e8823102da28b43cc86610c6a2eec7498e650352376436586830c1a01746e68db71b461e3c6b28d4f00be0e8413d8c7c8653324c3d6805f1a9e35943c78da31b6e373413886830c1a17541348dd909be1fbc3f887df07c60ca463e43f9946a095410d8e2907b22a847498c2f0a720a442a083bb1b3212346d1871b1b7a074c6e883e304621f7c29384e108be373425f8e5c86b7242437b86110c4a1662194c6ef0e9d09ee372874e8353115c22a8a310f3214bc11286610fa607741fb87ef121209ec39f82f882db0774082816d022228da0b6ca3703ba15746cc8a3d1b5e28d471482551a8e30bc32f81b7174a08041fa8a2b0cd21c8c64587e1190e32843468cbd0b5e1954005850b0a223a4c2278e6508a2115422184590432310428a80b103a60c9405187b10a3601dc6a7862b0f1636ec6e8823102da136464887ac834731040d48145100d05b66a383f90f1e368c6db8dcd04e2068c13484df0fbd041651e835b065228ac1ed8a3508ae0f7c5188661079628dc33087d307b210fc51987ef117a1e4c0b689eb02090d6e1ad8a3687bf05143c8435b865228f422b84551462110c2288a2b061728d415e81e50efa0ffc33087d3048e08643ee814d087e0a443f788bd06160a6c5198793020a09ea194c32906b628da194c329146d0d6e51e83d7146a1df41ff8110865328d451e82bd08a2110c3be81e507fe08d412f8219946a0af412a8219063a1f1a0b6c97912fa0f6455083db0cc21fc446a877d0a7228cc0b6879306d61b5c30086290ede166420e8929124e19ac198427b8cc21fc4112879306d61b5c3e883ad0c0205bc314897d12f21dbc13d8599083a24a449384fa861f35943c5878f1b761f5a137ce331c8a397c203832904a2071c18783df1cb638a427441f589be07d41ad826e8a5f27ac29741d398aa074c62b459f98fa32441f542198932123424242178432085c18e40cf81aa033c34042258ae61cd2051cca71952089405144c3985e13641f585ab04e709cc62a44199ca2106472943b593d217c20e4cc550ece315a088ce3d185e197c51e84551882312c2278e65146a11646a38cbd036e002c1f283d91ca238a40888a3d14760f6c22a8a310db20ed44e782470fb619940e483f3146504466ec82bd101a366421f8bbb032e0ebc3918c8b0a160b9c6d781110ec20d143fa41118fc2321c650868d0b5e195428a83250a3614842938d5d1ad235fc3c58dbb1ba21b2c3418e491cba101c194820904d60c3c1ef8e591c8a38c402e8dcd1b6e368c3c78d651a9e186403b40e193ba1b64515853b072a0d8c3df8a2b1462185c2ed81ab0d8e0f2427c80e102221de221fc77d07520a442144395946a0e543c4842287e7280c37f867a876b28f451d83d707b20fcc1ed84551462110c22886d9146a0af411a8267076a28ac12387db0cca05441658719052210fc4bc897d077615041de848d0c8e1ac412f8a33145a1544476857109160e6c31384c3025e131c4f189eb0bb90ed63d485530f050b8630b843d07ee27fc4fc85510ae223b4170859f091613e42f2860b076a225420e828b0af21b0c313893b0c3a12d23c4c30505f917567498653102238c20f2c3430ba9044e0f2801302251c4e06180cb0e25150e3ba85428c2b077438b450f81961bf430a41678022003c0b3425b8a1e096a0f4c1e904b51446287851085cf07a4288425185ce0942104c2e7041114663c485188f1b1e246d4478b8f12369a0f9c1f30f1906de0db878c8407332c101472398c21e2a2ffc6d70bfd1b9e4018a3e85130a24515403b807628d2357c7231459139e06184e68a630044357443d908614c212ac43d04a9185e37386168bb714b42ed467f8cfe28ea39fc7550e7d0be60a882f88fcf0774123847f068a0d0c3f1477d82a21df207ecbd1179e1f9c07e481586720e3c2b4408b94661544045404b8592012a2b2c7950bd902362a7856480e7023403948119022017232cc8db0d45)) (q (ReplayFast.packedGroup 6 0x48c254405f8742017a1f5cc9307d50e661cc860e879723b41e545d58df6127a2dac3390e150cd646986a283ef08042818c4b0faa0ebc19a87b118fa32440fb45ad886e181a2ccc019003600742104593945a0a6c51985510a6515d60ba83a90abd105e08f859285a70b4c20b45558f3215521e7c835079d04161308104813b0c4404e830c8ac70aa418644bd852212f2261c8ed0a65105e51d84c3147e273c20b88390a3228ca2b0c7950df614ba2a7ca2b04a6068a2a0c3250a3514fe4c286588987130c1e88a3c898728d4261432187260a44355421786360c8410b418591360612299c5ed02110c0609883010ac1087612e8574842f087410b444780aa111a20dc403084a0c7a20bc417140a28fa20bc41707a228f220bc2d30836105a045ca3306d6022a239c473157a11c2297c7750e41146651f86fb0da9012602483108a2b1afc51f407180e2082a110c17507521a4210ec221043a0582166c3d102d907860f082cc89d7070c3ea44e994121b5c46644dd824204c426344c980b2015423a449d94762184145861b0939130e21b8416837f0fd43ea81bf0e4512fe3ca8366897b0ea41bd415f82be098437144a59962080a250c6250c2213aa068c0d10c3a0baa24cc03d072602e222fc551099111166bf851888872e945158a2d17761eb431a843f89b2114c2cf441d8b3e129422984d8883710dc51a440b8b560fe6322827285c316c417085b50fa90f96133823485c332d43da82e08797154444540e1850603821e0c7930cc20e52167c8eb13d61e7425041e5859e0792002ca2d177a0012170ccb50b62191417042518d16000c11141c784a2071a1cac7730c010cb61ff821884f728cc3c986e504f5017e02f87e903ed0ca6068875c84e33734138431583ba0862187c5c307b90c2e36d8d688613373c138427b9466189c39b827a86032ae418a4125824a0622002cc91146631f46208c2f174a08041d78a2b14621d3422080048083106c02042f987fe093412042eb8dca15e4386426b877a273c2404209841209aa170c1d10fa909ee18a8ab90ac509be5e885ef179d08de36086c31495028e2ae8aa10145086e550848083530af435540f18f8a05a2002c4d90b8619142618bd1179e0f740788005044502561b780950781040622282988083010408081a9141228d41c98a37057a0bf4182837e843309340a287ea8423065c1d741a9808206a451b41119afe1e2a070c38d06f901060ee804081630d0c1a287e28083010451b40a386720baa020cc2f174a08041fa8d47020228f4732865f036e002c22a8c41075e1c8c645850b04361f846438ca10d1a14440208111140a3a4c05183e51c7a38a47288236814728cc02082111b32351c617865f036e002c5d2820107ea28f422a8c41075e1c8c645850b04361f846438ca10d1a144451a8459146228ac6ae8517064a0af40808111140a3a4c51687991bb218d45dd844308a2113c7328255043236bc71480b103a6146c051832d0a4232c410186551ad235fc3c58dbb1ba21b2c34186531c6201746e68db71b461e3c6b28d4f00be0e840708c7c846f08446cc8a3508b2351c2278d5d0a2e0c943d88dd908b2080c32a8d691afe1e2c28e85210a4e117c72e8e490d061b2c4048dd08223010410d8a3d020204444d88a33139e28b422a8a310f3628d415e8a2b08ae0e544068247046e052c0a68151052210a40ba85d109e616b43bc41119d26351c617865f036e002c5d2820107ea28f422a8c41075e1c8c645850b04361f846438ca10d1a144451a8459197a16bc32a8515057a01047328d5d1bb228d422c8d47089e20346d78d990221084651a82bd0e2a0e343c4411184221ec43e54041947a115410d844308a204047328a03141204445198a2b145a18d43f08bbb188228c451a82bd174a113c3cd8d5d05c2351c617865f036e002c10083f5075e1c8c645850b190e32843468511146a116465e85af0caa14546b48d7f0a323a4c63e87b104aa157410c80771b5e366405881d31a9e32440518040843728f451a8101043609ec13783d9087d09be502826e84f728d410d8a3d057a04443be843f03ca0534392426f8886114451a843f029a28d43be82bd03ca091c3ee8218843728f422184510202280c5048111046a097c10c40419aca1e3c3c6851d1b4636ec6db8dd11b9a09c402087fa842335a46bf85190a360c3a0d1c03d072602da080c101146d04161ff8240820328cc0d18a3d08aa041451a803d07260c040808a310cc2115c3aa89731212241c15e82fd0fa60c14129837f11921fc436b836b0a9e135405b41f58922021410841a9946a0e4c10d4101820a115c080826f0c2904060ee81a3020a28d401e8a3d0726185429e814d02a21fd4165863d052204043f341a383ea068c51b810503ea28f422a8a310cc228d401e839306021d541e583db057a0bf4182844308a2115c185837f145a06a451941f5946e077451a810507261c5c15e82fd029a054418281f484df052c25e421b857a0bf41828309070e180c20541f585220e1a0b6c49909b90416082890502da273c33e8a328347273c482867d146505b651b8a33020a273c48289e9138a05b40a587a282db28d422c8d5d1a8e32f422b8105139e28ac482816d0fc230bc5d2820107ea068c1d787230d5a1ec403b8d4f1aca1e3c51689e9138a) (q (ReplayFast.packedGroup 6 0xcaa026c2c10daa140c0a8804c8dab003416086d503fa3104288871b1896054402681d1191628cc2d88c91193d1c863cc856f0e3b0eac1bf46d585821c7438d800b0a16322c008800d05aa1b0416586d48e3b004400685030596013238dc1f305aa31022fbcc911466002c286850b08a631f464442d1848e0b421f5c24d03450e861d083ea887f2f442fb8bce87d710fc1f5447988f20df2265c20b043e132a2b2ca2d0382159238ac55111da2212366c79f147d121651f81dd0909043e51684f90f32081a00ecc5518ae007408786cd0e1b070c51846ef83be17ac51946e190aa28fa0f7c013001a0a0c0f7445187261aaa0fcc45103f11a063a986808cb7196c3a741f1947220e40f846d994661e6c31482ac8c1f28b44768366806b04fc01a860e8a9f28ac03c854e85db1c0417646d5809a1cb2369c7ff14591b0e1d48339070d0aae31482aa8d7f1d1c5194481868e20e4240468f9aba28dc28985170f561952331c2bd146905ce0b981888397280c2c181cb12da1e9436b45d7828a175a22fc9e908bd10164828a3a85630e4c15e868e8343051415841998342066462184048b4728dc1d485a2880b315435f437186e228ea072c0e50809160e33187f10b051b065188c4108d61afa2bbc60b0b5d107e12387e2848b097c122429d853a1102109c2130eaa107c1df41e187b20782289c5131aba35a22aac5a90aa914c62988a3c811718a404543af84020eba068c7730a76277406845738aee15cc36346bf98961f52317c19704022ef42b88ba686630cc4394862e8d47054c3d18a328bff1fb435440dd818628b43cd85ff11da037221bc4e3086d13063e287bd0981196635d84b68307060c0dc4649993e32d2310c93b1282292a2f3c7f30f6d17861d685da86cf28b43cd83668bbf0e6c27985de83ef310c5188c2f03ed168e51b82a50e8914de3ba84ec8a5b281451f44c3945a1e542a884c289db195c30041ad946204a422a81ac899b113c2d144ad86d6109a024ca3704f2115402485f0885b14dc2164483946a046c3fb42cd86360b3217ac75508ea0bd2237ca2d0bce239424544378c3e1a12103c2071459023e0478a3e83ef070c0fb443588aa28f2218c52d0ab510b62f0889909050e2e36489e909990cf651681750aa21aba16bc3d101710b3614a82fa849f169438b424b907219c451c4239836e07cc2818c41047107f6019824a832b28b42a888ed0f2a1614245415f83ba18820a4c24f0329023e482808e817711bc00181fc817310dc15f842c812b0214312408f93a2124a017c08f147628cc3b48659147a0f4404a8345005e0784276402f947600bc05d8095147a0f441ef8a2d0ade28ac1268153147228cc3b1876902920eec218843503ba158c0f082cd04ba098c1488a4900620e2c05c80a506fd02ee2c2857b145a057c5154095812a0f7c51640958b0a15bc51582d71469023e05d8a2d0b0a023c1a38095145628d416bc2c70ec102ee04a8a2b02be023a04ac08f0ade0f7c516408f805e28e441c8a3e805f00bc04785850af6212c5168a2b02be28fa047c33d04fe28d2017c08f0176023c04a8339147a0f440a9824d0b22205416b82d9065a0ffc51682410ade098c0f0802f0d4502ee515856f07be28b204ac5850af628b40af8a2a811f28ec51987690cb100be1a281e714560e3c0e6807b095a00bc05d808f014a0252317c4bb09f6021c05b461d94660b744f486908be318bc0b045dd8596103223dc1df08f5165e12485a5047d03762a880dc88f711ec24f43d3947e24141e943bb93d2165a10dca3f04360eea2cbc839120a1eba2b1c2470dc1155619c85dc889728fc32486d282930524225453f8df6109a24ec72b052e0bd2137c0d701aa17ec1378a2c869f16ac51942ef945a15c447682ee83e707cc62a81b70cbe30bc5428c56841b0d3c106405f80be07da190c2bd0641106e42f849c87ef20d41fb425984b217c2125c01104950ed612c861c81b7106c51c40d181b60342180c84b076904860908300897f15bc2aa42cd859a28fa24cc4991455128e25f8a2c8347068c515408d90760232051c0a3147d05b60b68a3e87831b941e040cf81ae033a249ca3f09462b8424944f182ea158a239c47314590b5616a859687af1e1429f41e587ae0792112c83b04490fee41d84f08227003c08941fd83fa370a0e8c3fb09d506fe0df872c803b007400c81d089ef00f427b46b1852e0a4c51c836303ba09aa1b8c29705260dc451c46818d0228e22eac5d5147d0d864eb89d914950d363c284aa841b0a5c1a6820d06c11ab612b877504751a8e276873c8d1b28ec482865283fb371407781fc876328b427c85810761032606480c08d030a4c1aa46598cb228fa23ac03d146903b623a80ed0bbd19ee51f866b940e212c32cc51915ce18ea0acc13f02b201440dc4653877a124425143fb8faa11ac396406b80d60fea315c2490922077438e462583ba1244037441d9406120214dc29b13d211fa187c41d061e1362073ca2b0072039c05c461d8be201da16fc13905bd18660b0827905460c5a308c2530e39183e09f82af049518361ed872f158e176c51d424b82b2092a275c5031462310c62584ea8c1732145198ca10b61181e0ba88ed0701128605a84a08be308042818c4b0faa1ec22eec38f0d55176e4bf896c895328b42ee86ae8247) (ReplayFast.packedGroup 6 0x23a071c1dd01c5086636581019d26163a071c05901c628f451a8a2b03c228dc15e810081c728cc10c80e309da065210cca2b07d6086451643eb946628f41f58a350a0228ac1268145146e28ac01e839305aa0af4275854f0a7113ae14d829106ee045427545018aa21e5437288ed106a105a276c219145513ae0ea804887d728e451a8a2b010a0faa26bc6990d4e25ca26aca05120a193a260c7f90a710e5650483f6811f281404740e18ebe1d944b540178dda199c1ca4015802e005431e80e08603274418043359a9e0cd225fc7c910090cd61768334895b20e44e244a19466324437585b288f70ce41c681a880bb0174718447998fa10fa1ccc0850b110d5e02c835683c728fc0f180a286c70e641c68362859b0b3451a4083945a23b42c287950e7501c6041807087d70fac515446785821f0c00f827288a728d422c8a3688a308043608c2e869b31041a64335866a11366ae8d64889721e43894447945615bc2a24441946e005c00a85a90b45080610087d50e4616741d7443f900a0d7c03b405d80ba02ec6e64439945a2eec31a83e088631f0c0e144279472277425d435780aa0d5a202c44709910fd623385ca8323064445388a302d10dce1d787c286bf32443e14197832e1f54391859d04210d360268c4b0e461b046178210867b0aac3e48c2f08d61c3209bc509026d067e026819e866b36043c5432b9b021e3218acd7f0f190c4636d851285db1b6c6b542e18caa144a101ccb3040501de6598076836f06dc64442d7836e322a005c1b700150b4e28084388583140422042ab8a02321a100c20107e909661008502832f065c1fa40938126025c358424b8982056a11cc5f1146d07f6376865a80bf096402f41ed8dfa12820f4c1e7048107460ee86ee83970af422840eb81d628d20dfc3a9067906ee425824a836b0b040fe41a5908e0bb20cdc98113f2235c1a6419987b611ea090c12114650236374808c82ab22543e2832e826f142c2bb81e8809b065c281402f946e00bc32f81b7001601340aa802f146e013409b415598fa322428585110c1606fc0cb82b1177504de32f81b7028e2eec0cb81bf026e322c0cd8510809b00bc32f81b7034a28cc026802f0cbe06dc005815518fa32242858511036a06dc63e8c890332324464f4199836e31f4644860b03ba092451b8cb50c8a1c1c13c81bb0d82015413082bd075209040cc8310837706ec1708c4b07be31020daca3f0cd628ea0d2cbbb032e06fc09b8c8b0a22182c63e819b94663244229864882ab01340aa819b147e281c37283c106ba28e426b8a3a833700bc32f81b71462310c0e18c4b0faa04dc2888c910861055601e8249146e00bc32f81b707260af41ef80e5146231043618c4b147232442fb8511086206fc3ea8197040209cc5de8ba701fb1ce4216404d805e197c0db8cbd0bee0b9a017ca37057a30bc0aa8503036e002c0cd8a37028a01340d28a37047201341698a3902aa140c0db800b140a03f40da84eb007a30bc51b82d314720d7c017853f146506d6645850b0a2228cc648843081fb1cf413f8855080a03f20d2ca3f05ae28f20cdc6c11916142c2888a33192210c20c3c2b30bd20bba09bc00b1916142a07ec63b1465013611c81550a0606dc1268c2f0cae04dc502804d146632442fb86fb0a2210c40e884eb0f261b3c5d3835d065628e42c281ed108219dc33a86730396152c26a81a2809b055428181b700160134645850b0a2228cc6488430809b055427581d1047204dc5028c2f0cae28dc28181b7009a28cc64885f70a22061c5028c2f0cae28dc322870701fa0ea40248a3c830f32d464f8c8918fa061c3b8876b033628b42b085810a4a0d74155844b1471066e1588a3681fb1c1c2e18a2d1776158407e8ba7033d061e1c9814508f2077414c86e3034a0dca09bca370472055428181b7009a28fc5198c910bee144421884bf147e140c0db8c2f03a213ac2138c7d1912327c65a85c3026e1c1c6178775174e0cac07e819f062a2eea09bc13712fe28ea09bca37147e30bc21387070c8a09e40c38a390cae00f409b8a3f03ba1e4c50486570af613b437b86f90dae18344b786a7147a06bc024819b02ea23342ae86a4826f0e4c5d38a090a7a04dc51b87070c8a09e422b898b132228f40f0803514760a9419a8317089a28b45dd843f033d04de38c896f026e1fc451d84ad0b0e06d225fc29903c228f2218cc8b193e16c20c3cc2f007a18ac0c3809e884f1dc41e086e5084e2e9c2c2832b945a2ef42fd819e8473055428181b7197a17dc173415584721b540aa8a37032e2eec1958a09185e08045d3819717762ef425f83930d8628cc51c86f70df20fda195c3df146108e611c870283e70a1c0604155832e08045d38bbd185e28fc3828a3d185e193436a832b147e18bc51b815504022e9c0cb8bbb177a01342868557197a0b9c51985f70dd607cc62082610b2e000421886d902b5143663e85090a1a150c519450d946e013465e82e7192217dc28681f30c8a1c1c620827904c2115418b82a50b2d1c1662181f30e06150c5194703997a17dc17346d5946e065c0a38bba82ab01340a28c4103e61b540a28a31029a30bc0aa8197177608045d38bbd0f321dd41c983210d560ac41418a3f0c02282451c87050e060fda36accbd0bee0b9a195c201174e065c5de84f90fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x116409b8517064a28ec4828a391c7a091c0e181450826399471480bb109623b42b8834f147625fc51a8a39147e24145188413028a091c5168a330aa227a4515884b11da15c40e381df0dfa1c0437f823f081e176c133866d0a66221426e813309610d3e0e38d470b7e30bc0ef8da3088608fc22884e104ce17b42af831f1b5e143205dcdaf1bb210fc6cd8cbd1c7a01746d1862309b213b43228707069e106405d859b0a250f4e5198a3f13d20f4c51d4413947e0c4c51981df13d2071c385884b04fd0fd635c86bd07e9023e04782f2857f136c0a2872480930afc2d6401d9ca2394c2098e511ca600744a280488a1331f4205419d833a0e621b9ca3118860dca1ccc6cb04ea38a41cc40ef81de0182125c617075a092a24fc7cf0a56127c20342c1974a28ac5168bbb0c6a0b02203c4070a1110c66218a310861163e23c81c2893f14d472f437383860dca172c62905c9071e51f81c7093d125651f8a03120a127a20ac58f0b790c566d783150829071e573849480bb36dc21f84510a421b2c3ad852b00ba071a191c5e306461962228c80f09a910fe6d7848680372ef45168c7d174a28ac228843f003608b20fbcc2f01c631f420581f68abf28b4476855e8b5701640834431887210c222fc283071a0e1a128c45f1465012612883e280370f84276869a8033006400d80488b0f161c51945a38c3228da26dc145057a01442e94453857a012c25e4447945615bc26d844688873574221845287d701dc2df421998fa2ef40cb8c851922326c5198ba504b206dc3058a2d1456129410183eb058106863ab821881d7091c0d0409d946e027439f80ea8b3b06dc005458980b2133a013c02703110cae5198bbd145a32442c48d5d0eae1134195430f977a0c3c516432b8b7e0caa2cbc1dd014511362268a32899b0ea41934415890e144c20a84cd0b3516461d1837e861f0c3c22944db8aea108a229c4db08a5161e37e86d88447088c1164577974a161c5154439974a10e4515442598fa0bcc6428c41146230bc1d7840a861f31f45d283af0f860c3c515405f946231f45de8c9118822e9461783af0b2228b41798c85193628cc515881300be16ac280857684e710940b4405f946231f46178c41174a0ebc13982f3190a326c409864500bd16463e1860504e5163e63e801d0f86204c2d586450831113663e8ba505e632146488c9b188228c42268a2a8b1331f45d282f3190a326c12c81b70c1628ac252820307d60a722c3ca2d177618d414e4219888a044410c44ff86be080a226c40b07c208b41f5c5010bcd0e6671884ff0aaa0fac104863107310e8616e85ea861f0c3c06983a084e72e9451585870f85017e63e8ba505e6321464d8a2b00be035406b834f0899017e63e82f3190a326c62083af146209cc233805e889b0f74226405f80be179c40945878b420b0423380d707b915de63e8c411462204c1fc805e8a1701847148e3109fe155402e850a8ac30e340f7837d066e107a2abc97f0c9a25ca2aace3d0a55140e28185b68627091c1894451887e08b41f087f304450e8663e84d90bce0e8220acdaf090e36dc26a85128817324464d8a33045a102c21f42f384b2114200bc41514661ad45198415147e005c0f68a3a802f28e400b8415147e28cc3758a3b13a228fc2c888550bd5005e51a80170b8218e2109c21305e500264f28008838f0fac0e3451f8eb6399428f454b91da1cea0f5c1eb02d1150e73284068a0f28ec48385068a6b38a42dc4509860214d2207c6d7081d105600b815e80bb38f451e8e5d1cbe394472984031c8a105402e4017802e28ea0e3c509038d143624384df04620c24286453f85aa071a29ac2d5041110be3fe842f0dad14a66db84530f71023e0e1808e8433146c2cd85210431147e1968e5d0a3e0822285c3eb0a15147e20382d48a271484365850d8a4e1d6c1f58e5d0a170824284c407073109a66e6826884db09b472d45038dba14a227fc6dd1c9513f6341852889ab36f46e944879b76147a202cdbb1ba5002e005850a87d73a4429a43999d2213f2196ce930a690c0674984fe85ab3a4c27e42d3810e121a155c00f0f9907f600687f88027004c2ec41ed8dd60c020f1c399147106d63cc81fc81bb02cc05a80dc833f032c0f6410581c60b4a076c00d0369038e10082aa811f067c3ea4017811e28cc08280d109aa277451e8a35072628dc15e832d145a1e540f180170ad20dfc41e81bf0c8e0e6a047ca3514660fac0478585049a1e542a888ed0932038c076408f946e0af404782d5147a078414c43eb946e28b4196c08f057a0e4c16a86ab06860cb20d6c3250a39041651e8a390a0628dc0828a33071e1b9418081ad03c628d20d6c08f146a28b415e86c2820b28cc28185090b0a23b451b82d5147a023c1268145035a0fac1b38441020906b6284850311da143428487950a0628dc2c28551080a05141268a3d147206b4047450d81c60b220d6c26103d206b42aa4509945a023c51b82d5147a11041964503946e023c40a8a3888e728b42a88472859328b42c284a283c728fc15d8a33147e0ce41c686070ade078c0a2804b0592174c02c84a2802f0fec504801707ed113616088128657353c226832a8a032f442fe8bce822b0f6408a418d831a1f92276cca90d7e329a071c0e3011d13ae6a3833487d7038c047ca3f0de2) (ReplayFast.packedGroup 6 0x9d424f845704d21f4c26f86d70fbe05bc00e401f946a28f400c8a37057a03c47328599048e1df451d8c7d1472113c6d78d991c7a2e94515827104ea127c13484df0fbe007408c814d192204542d18021003e191402783e3077a1eca002c25b0d1e32f411a81fb064a102c002825f04ca053428d84eb0c460a442cd8da3035236dc714838904e208c4208810083af1e1c09d8375013a0d0c1a283d9029a107c330816d048a10ac12082ab08ba09940958319063a10ec15b831700b20fc426781d7031d007651e8a3b18fa28cc00c8e3d174a28ac148821b1c520ef43ad86470a56101c72e840307ba324400e40d9947228d451b82bd075228ac211801904aa1df411f81dd147628cc51e8157046a07ec12f826501b2053415b8291063a123410d41578aa215c43cd88ed147220d4112839502de0d6c148821b077a191c2ef8778829f28dc15e83d10172055c0a784bc847f006451883de847b195c11283950f2a1bdc297422384e628e2100ca310c9a1a5c1f241d385ca056a0e1c3d10091067651c89dd107e11a20c8c839120a273c502867c82771df4148878682631efc21340f187a216b200cca3f00322814078410798aa315c0e983c481e328ec00c8a3f01e228e44e788390a3228ca078ca37003228fc51d8905146a0e345198a3f13d21bec33d870b0ad102ee32382ea803328dc00c8a32813b0af41c48590803328ec65e8ba504b2027435a8c7d036e006461782010c1616bc09b8a35017628fc4e789e91072129c0ef83131cca0af46ec844f01e213342eb8d99084a0c446d783250a3636bc22784eb0b3616fc0ce40f1997a2e9412c809d0d6a31f40db8019185e080430585af026e28d405d8a3f139e27a441c84a703be0c4c7328dd9089e11645158a2d177619a431a8d5d0d1e07dc185844501e23664275851d1b5e166c1cc80611b6e16fc6d140f183be28d415e856081d70f9412382bd08aa0afc0a28001054a08f40ad81a709f20eac186401984462e9412c809d0d6a31f40db8a3f139e27a441c84a703be28d405d82bd1bb2113c65e8a2b08d600645168bbd099a03ac6cc8c4105e6321409b860b0b5e36bc078850107c21a3c23c84eb064a14742cd86cb04ea28fc22785bf1b4636dc3518e650a1503c665e8ba504b2027435a8c7d036e28fc41c89cf017627a425381df003228b407582f30c1616bc5158a35057a13341ba839f019e04dc6cc8bbd1bb2113c71e831f0d463994226868f09d60c9428e859b1c52144a00cc2230c9a28fc04e89cf13d220e425387010dfa077c51a80bb057a006451e8a2b0f3608fc078856d07921efc0038375075213342e4839f06c6191c2e680cf0b1a05a419182b701b208d2078c23f1456027451f89cf13d220e425386fd0e02088c3cd85510c9a25fc0ef8a3501760af451e80f10752133421181310ef2173430d84f909ba18ca078c23f0446193451f809d139e27a441c84a7003227f44fb8a3d145603c43cd83290aa211bc38086fd139e20e44f4845708921a5c1e6828b066604d40ad84f909a2041c16282e902761c440c840f1813a28d422c8a2b147e273c4f48839094e1bf43808d5d0d6a31f45d28259036e32f411f82f3026e145c30585af044611ac6428c41087211e4185844501761e6c19482bd1bb2006471e81c3063e28fc71480f112ca39942df8314800f1efc3cd864d13fa27dc4e788391456001c51a82bd0ac1001e32384fb11320fd4003816909e613442e889590895001e3cd864d12fe186c34b8633000e1a52098ca2b09ca0a2427983230d5a036415b40078262001a11fc09d147e273c4f48839094e077c00c863f048d03c64bf868902b6184c389861b01e1088e04e8a3f139e27a441c84a703be006451882470c7d070e51680d501ae152421685bb09e21c3c2d540bb947e280c00c409d947228fc00c8a35071a02745018374813b006451f8a03145a28e451a838d057a28ac04e879b06fa07bc1938561066e05d40ec82cb0b4a174402c81fc813b006451f8a351472280c15e85611462136c51f8a0314720e3415e81d905060df200cc019147e28ec41c86f51465017624e84ba803328ec5198019146a28dc51f89e914720af41d4877d0706071c22f814d0f45006651a8a37069e070c6cd84591aba2e945dd8a2b145a18d4047825905ae32f41e98c7d026e145c192860b0b5e321451d8c910826399405d8d9b146a28dc22c8d5d174a2eec5158a2d0c6a023c12c82d7197a0f4c63e81370a2e0c9430585af1476104c6a38757022239946428c9119360d3c6d78dd91c7a0fac1e98247146a28dc22c8d9b1aba32f45d28259177628ac5168635011e0b5c63e860b0b5e28cc51d81c30826351c3ab8111147e24142ab897f0c9a39946428c9119361e6c51c834f1b5e376409b8517064a0af41c68e3d147a051426b86a10ba20ab4714817503be017400c823f1b46069c2df809d04450fae2bb83eb1b4638a402e40bb985e19a4160850909d638a405d4413946628fc4f48a35146e28e41a78a3d00920c4c13f885503310d3e0e18a3b145a28fc4768009145615c44258905146627a43cd85510dbe071c245846f138e077c37f85e50ca20efc18941c387a631f46488431145a28cc2a88a3f13d2366c6ae8cbd174a09645dd8a2b0c6a023c16b860b0b5e32145188c430872163c2758a37146a)) (q (ReplayFast.packedGroup 6 0x3ac6d7834700be37640c7879b06522e9412c86351776023c16b8c2f01c6357451a8a37057a113c6cc8459001638f463e80d5063e06a412d868f0a8238a429085270276082416a81770eb61b2c2cd81111a8e1d5a06aca3901aa035c2ba8423044503ae02f8dd914560014516818f0f360ca45d282590c6a2eec04782d7185e038c6ae8a35146e28e415e844f1b32116400580191c7a28f40ab81f1020a185c4ee808d03ba191c6a38e2902d207242888daf01a2145c2a08cbd01d614842d78c410eae0ed408880ee820b28ac0028a2d031e1e6c1948a37147228d415e805f02ae07c418f8dd9174a096431a8bbb011e0b5c61780e3089e366400580191c7a28f463e81050352096c34781dd043638a46d783bd0a82191c290868b0a4e04ec10482d502ee1d6c365859b09d6204c64882c083e3035406b85750446075e3948384835f28e411283ad04360ef43bc835b02b610cc3df88970ca204b20abc05f000a28b40c7879b146a28dc51c883b106e055c36384f9075610a20abc005145a28ac51c8e29146e063c51a805f1b5e37643cd8329174a096431a8bbb011e0b5c61780e31aba113c6cc8459001638f463e84290aea0c7c0d4825b0d1e150429085270276082416a81770eb61b2c2cd81111a8e1d5a02fca2b000a28b40c7879b065228e446a88350abe037430780db00b2075c0028a2d145628e40c78daf11aa006451e8a3503ba06bc1a283430596017c0ab841e835f28e42278d99174a09645158005145a18d45dd808f05ae30bc071800b031e31f40d4825b0d1e150400c81dd106a08ac6ae8a35146e116471e8a3d043638a41de8647035e32f40fb84eb0b3608c4293813b04120b540bb875b04e236dc3dc8d470b79075e51c808d033a1b1a0d0cdb70a4e09c428f414f829e04442cd86cb04ea1eec3dc8db700c206820dec14505a200620d0c7cf0a5604ec0d0820881df16f43dc80ee831f075c5188145000a28b42a8801905a228dc0028a2d003228f451a8a2b0ade28c426d81e10522077410d848d04aa051422a8795085202742b18175074e097410e84c9037a0c7421d818f03660fa41f7847e83af28c451d8a35146e28ac00284db003228f451c8145106a07840ee829104360ef432382d1035f20d451688ed11aa15c40ca822509d20d6c1cd41a98456041427f83f90949060e29086cb0305068616a8535033d012e63e804a83071d6c27e818302ee14fa077cdb709aa1b2c3ad85550276082416a8177033e106407785b880270034009419f9cbe150a0c1ce5d060105de72e8542829f354417641439cca119209dce65065904a673283b282330c9424340e381c61db2089c267034e1622080c7ed0495012e025840a81ff0f6426040f188ce0dca06cc3a1147d006e4fc801a818b1e4c1f240738a9628b202fc00f03f900864ff8020801323e4004401580220052027c0c5033d012e047833c800b001400c8a3508f628da010c991059d0076248841f0682086a00dc8d712fa12aa002ca39146628dc002801b003a28d45158019147a0ea415e842303e2079451d8a35057a1df41ff81ed0f0e0d1420f401d832228ea00dca35147a006400e8a33000a28ac51c8a35146e006400d83a9057a008451884230d3e28ec5158773147214ec4ee80d1003e1de42b980fe8043006c51b8019147a28d422a80550882012c2298129028609841ff81130306090200fca3913ba1dda00dc005146628ac1e08a3107be0062002ca37146628e400c8a351476001400d8191140607741d4842906860d1420f401b803e376451a8a37057a28f42cc8005174a096463e859d036e28e42278daf08b235746cc80191c7a09540a78e6500360bcc642860b03ba04ec04e83d9029a32440b682450ac6045464d8d4708ba09942d185110822191428b84a51c52068200dc01b146d007e51a8a3d000a0064504801d83ba28dc15e825503f608d43be814d04be099414881a904360e24246831d0632117418b843b054a0a8c20f8073084210240e7818e803707842eb8a0908a5001663e8ba5145628f400c8a3907be0bcc6428c41146a28dc3be823f03ba09640db8a3b089e36bc22c8d5d1466366471e83a9057a095421180f11cca001441c8191120a273c1dd87a3197a1d2411a8647019e1c0437e814d026e3244250825f04ca072409d82910a2e351c1f983f703520c9419585db00360e2428d859b185e16fc208830f1b46137c270830904d209d43e78e5d0a0639147148e30800b28d400c8255146e0af41d48a3d07be091c11f81dd1466075c51a8a3d003228dc15e80f114720ea4515842304aa1df411f81dd147628cc002801d12fe193451c8835044a1e4c2bd85370eea1bdc36b877b0bc21f4c27181af09de1a4c342861b12361de200ec23503f6097c132818102ee0534148821b035212341c4831908ba0c740c7831707da0f9c15286cc800b036451a8a3d003228dc15e80f11cca09545d2825918fa06dc51c83df05e6182c6428c410efa08fc0ee859d089e36bc6cc8e3d185e0ebc10c8005185e036400c83df1b5e366400e8db71b46017c2df401d9472113c6d78d99146a28dc22c8a3d14760af400c80f1145628cc112823f0cc2351c6ae8ba507be0bcc06c8c4104321d5c088859b04b231f40db860b0b3a144428b83250a362ef441a8e650efa077471e8271003e) (ReplayFast.packedGroup 6 0x28b406e8835013a05d421e85510d8e0eb40ce801f09ce00640ea88bb10fa14cc06aca3502f209e417e82f7052e1d54096401d81c628e400e8a3c80a728cc51b80bf102a0ce400b8a31146a00f415e847b0bf228b406e81750aa228f40e182bb00f6079c1ff82cb01e6014c18380d50eaa027a071c0bf049a038c5198a3b146e07b42b48393146902fe51b8a3f037628cc37585eb13a228ea018c38f0ad20cec2a385a90e4e00c4079837f145a01640ba855108e2174409c80be81c711f405840bf8bde02fa067c393057a033a06bc45706ad03562bf88cb0bfd0186409806081a3042c171402b83aa00aa067c0e703aa168a05dc5cf03d5027621e87ec811f17bc14f407b945a00f4126839d0bba023c03d81cd030e0302047c24d007a0a042ee408d820217ba030cd99066a018408c818280c3366419a85bd1b321014294401d947e0774030833f003901de6208211053a09bc0784061947e12440ee821a809f28cc516860f0b0e17ca025c4bf06be01da024c9cf011900660988a3880170d2c518400994120fec0da8394800b00145194007889e351c19a8d5d0b3616f411887b90341001651d8a35000e006451b8339071a15a40058905000a28b4004879b003228ac2b8855113d2212c47680dd0e2a14cc348861d0c4e13744d3813302460b6a004ca35003228dc518800706720e342b48019147a001c19c800b146a28dc4f48005145a154415d838d145615c442582bd09b6091c0a281e1027e07a413383870f460882003ca3b0032001c51e83d1146a28dc0244007800a28b405d879b146e28e400589cf107228d451582bd000e1bac29d86170aa227a432380fd01a215e40b486270e65001e5158005145a002c51c89cf120a023400c88390c8e064405d800903ba035c6208a370f3606940278abb0ada012c287897f0c9a02741e480070f7e0eec1df855709f604d434a83f50b8a1dfc26285c70e22133a025ca2b000a28b455d8c7d174a096431a8bbb011e0b5c51c800b0032064465e81370c1616bc21c804b0622113c6cc8d5d09d606b44e78905146e28d415e8daf0b3602346ec86cb04ea20e432385510f36116471e8c2f05a205340a8829106f619740ba80cf08e20724279859f0d16036c3dd85270f7236dc03087cf02ee04a471482090b72351c648826d0285013e05d8a2b1472002c4e780191072191c51b8005145a1e6c51a82bd065203540b4855108de241404689e9032200240d282d1029a19940a88291009e10a40ba83ab1116122c27c88970bca056c32887bf0259035e00c81dd1472002c0c884d3048d034627983290ba20f240ba8423003d02ee51c800b1462064400c81dd09a6091a04ec9f707ad0236501857111aa0fcc1e7400b946e002c51e801907a228d4024405f875a038a005ca3d0032165c005403584c6126c1d381f8801728ec0028a2d003228ac005856f03ba00d41a28343083d00d6515800b000a28b42b6856b146a28dc51c82bd031e197406b8a3d000a28b45158a39001615bc71485711bb2113c51b8daf1b32357451a8459197a2e9412c86351776023c16b8c7d026e145c2a085210c1616bc15e837b0032077410d848d074e027471e8d470eae04442cd86cb0eb614ac09d820905aa05dc0cf83c70b72090c03084d31b6e310464887b90872159c20a400b8032023400581dd048e02c2005c019147202341a38a2b000a28b40c7879b0652017c3ba800b0a76277430f80ba801728ac0028a2d031e1e6c1948a35146e28e415e805f088e0c7c06880191bb202346d78343068a11ac6ae844f1a8e366451a8459174a09645158005145a18d45dd808f05ae31f4305800b0a22145c2a080191c7a28f471485210a4e04ec10482d502ee1d6c365859b02221d5c01a8c41087212fc27f403583c200d2071c36b03a5034600c8a39011a00145168a2b06860d1402f81dd083e282411e408d94560014516818f0f360ca402f897f147219346ae8a35146e113c6cc8459003228f40718dd901d60c7c0468a2b000a28b40c7879b065228dc51c805f01c603ac18f8dd91aba28d42278d9908b22e9412c86351776023c16b800b1c7a36bc0688837107619345168551197a10a40ba83b1050a0eb41b582e481a338a46a382e70a2e150429085270276082416a81770eb61b2c2cd81110eae16bc3058c7d0c2e0342046c1dd043638a46d783bd0c8e172c34581690c36141c0828cbd01de02343c084370d8d041630d897f044a1dd41ad86790d0903be5d282591456001451686351776023c16b8c7d0c1638f409b85af0a2e150429085270276082416a81770eb61b2c2cd84eb045a32442b340eb946a0af451585450aea075a071ca2b000a28b43cd83290aa211bc51c8019147a235441a855f05de037401081dd0bca086c0d783bd0336191c3bc86210b96189c30d84b506a206f44c5820080bf28e42278a3700be36bc6cc8ba504b228ac0028a2d0c6a2eec04782d7185e038c005856f197a16bc12d818f0d1e15042b88dd9146a02742b6856b1aba0af422c80191c7a28f412a82d103ba091c0a280b118820dec32e821b074e123408383b5029e167c06bc6170a761b1c142801e81a328e43cd828509f20eac214405f94560014516818f0f360ca451c801901d60d1c02f89dd01fa0774123864702d20344058405f800a28b45158a390032))) (q (q (ReplayFast.packedGroup 6 0xd6402b801901420584012861502be28c417782b308c20b2a028c0051472205451b4003800a00241248a39012a07742488339071e02141ac8057003202840b080f901f6000c0fa80a9001e122402a8a39000a00240ee855d0672003c516838f0c0e092404a8491010a0d640148057003202840b08025015a17a4315811d007e15c420e8a35147624140288a3108c628dc04f80670eaa269c516802d0aa61b4c1df820712e61b5c34e84b280ab20541c080ab06de0edc114827706da0d2435f822680a30014007815f032a28ca01fca3d07a2054c51a80b9146d00b61338799054d003e002800f1469008624783970291003e00781cb146d003e007834506860b2a007c02d068a003c51e85390f2e28d41c9803f068a00b40078a3d0a7228cc371826504be185419c8a39068e07741248063025600b451e86e304c228c430a8a350cc20e4c01f81dd146609242cc8021049200b451e81dd068a003c29c8a35072619bc51b827901ca00f2010c051068a003c29c866f1462099c19c8a39068e05d41bf8021116a237c51b8a3b056e01641ab81130b9a115c4c586bb0d7208e41b0805480a30144089835280c713dc01e8255147610ec0c8816d01d2292405e80c1074a1e8446a808706d2061451b4051825628f4371826114621854330803f1466099c19c8a39068e1aec35b828b065e0aa451b83170752014202ac7790e85014606b82b6807f28dc15e8a34805b0a4451a802d146d00de51f89e90ba9004e02a8249006e004c2698a30806f28ec48280131462002412480850c4a27a40ef803f00a20574034803700c610d40d94069877a0a8433884a6807f002451d89050492021431289e9007e00242d28013146228f422a8127054a021412480710802076c04d81d903be28ec31289e90bb2212c24a403f83b2077c1de82a10a8d004e51d8013007e28b45018009049227a44828a3500d2077c0ec81db0ca60224157860880d3004c4828a0300120924042862513d201bc1de884b092d00fe50180090492021431289e90f3628ec4828a35007e241450180090492021431289e903be194c24a808910ae21640b581ab00d20ae201fc06f077a194c1ea87010dfa1bfc0618583081e0efc01f875502360492009c0130752198c1934013945a1e6c00982bd1469004e51680550aa20e3c0bc89e9002615a43388327066e05d409c806b02d2042c0ef841e80cb28b42a8806508e101ae516855101ea037c2ca84f3096e01962e8808e80ab27a437d805514621e4c032800500120e3c0428249140a1a3403781d903b615a433887270a8e16a42da8a2d02d60c9c48785250aa205d430e406993d218a403587a680cb0194004800480cb01944828a3a80cb1bec02a8a310f2619840328069010a0012034c9e90df618943a8406584ae09243008a2a80c701a4032820a80ab015422a8a3c80ab018c516805500da27a437d8a0700ea1a340028085049201bc01b80808113021403780950b4a1c2c1e18680810328f4093822f046606e203ac009000901b60318a2d000a051c51a406b823a132a031c0050492281437d89e900c6194c4828a3a80c70014004808500de0224031838f0df628f422a806b010201d442a89e907b60f0c1aa8097024e00dc0364089800a0024042806f006e01c437d8795147a11540938401054a094410f8141022e01b2040c46d08ee01ba03ac9e9038e28ea036c22f03b6056201bc06d006d01ae4f4806b055201d4425871480eb27a451e8a05000a002404281270df6092403a81b107b6194c0378671033101d6346807080d700140048a3d024e115403583fd140a0f6c04286fb13d2194c124807080cf00240428249041a00763aa897f08ea0072029ca351a8e11640178516808f02040c9806707f900de03a820a804f094c3aa84750a09007e1298037004e02f200eca3505ee09e408d818b02e6085200cca39071e078a00bcdb7046209c4293875b027605dc16a8208801328f451b8a35017e070c1268393003e0ce451c803d0112007451986e506860d1416580171462198451d8617019e28dc51a80bf038609341c9801f067228e401e8089002e28c400e827b14660d0c1a282cb068e027400c80d309e6011c3ec82b105f200240668498808f28e451d89dd146a0af4029837f0e4205d40464019867228e41fd8a3b0c2e277451a81c3057a0d0c1a282cb068e0a2c00c84270d8e070414b87c102d613e417d816907fe0a4438e83ab063605c408a8053008d033e51687d906420ac41ff8115141210bc1e087d308ae033a046c4990bde11ca02eca35057a28f451c828b06620a5c3e082fb02d20c1c182830302e203fc035827880a728ec51a82bd147228b41fd866106ee28242c2805300ba05e4004849903aa035413c8909056e1b5c01187d308ae08e202eca2d0b0a282451c828b027a12e4198805d116e12643e087550d5217bc0874053945a13cc1948053040d007e519808d003e28e2062ca2d0b0a130a046c01d146e02fc40a8017146228cc1e086e5049a28d401e847b093209f451d8a2d032a03742ad827b0119027600b8a31003a1e4c51940538bea126200ec0bf03ba007200fca35146e005c518801f03961d2a00eca33003a02fc1268017146202c4062801f00a628ea00fca3b13ba28dc1268017146228d41c9803d057a072c2b48089070e) (ReplayFast.packedGroup 6 0x28ec5198191000a077400d8017146203b4148821b077a0e4c15e8387001e0a640418a09145a161400f85510f2a006414d80210e6204243af836b0df204d426e87bf120e178433f802712d90086148829b0441007e00d8a3d000e000c51d8a330322003c51685510f2a001400c8393002e28c400481dd049202d405980c302d616042b282910946086c02c8a37077a123c15e801f08aa00d42b484e90042001c002816b001e28b45198551003228f429c804480430a6c3988109004a0aa40bc84dd10be071433f821704f201fc10a401b947a005c51881e0802f28cc0028007001e28b451a8019002e28b42a88044802f28f451a8007001e28b400280190aa20ec401c8c9100360ef41c981dd0aa628ec0018249007a01041d68017001e00140038a2d005a28d41c98019007a008400d8491077a15441d881dd0aa628ec0018249004600ac0a281e10dc618f40d3860301fe0a4414c829b106a0312015c28b146a00f45168019072628dc15e801f066200ac14b81810f5100ae51b828b12fe28b42a8888b0d9200ac02c8a35146e0af4145832f05520174186837f14121902015ca35057a0b242e6805d06fd005e015835b0c4e011c001844f000a002400d84911b3236bc6a38a35005e31f40078bbb009a06dc61781970c16159c27684a505c215042d08a3b080638a401f8007032207846208211146e35743e184590eae204c0888e3d0b7a166c3dc8016808f011c15e8a36808f056c00087bf0596192c371818d0d8a044a022c07907260924516803d0a9e03042f486ae808315442be86f9044a0b4c05b4039800600141a38835050a1d840b7863c8057000c0078005000e28b40168a350726006401e80210516006c24883bd0aa228ec124888b065e0cc436482a9052e1f04020816902e200ac0a68151059618f429c8291051900ae51a8005007a0e4c1248a37057a0bf4241804704f1008e4bf861b095e141c1b58120804328b427985d108e617d405e401b800e003c5168005146a00642a883b1000628ec0c8839303ba154c0168a3d04360d0c1a383451c7a0084617803d05961b8c00d80ff00b2069c2e884a308e6173405e857d0bde055402f4021800a003c0038003147606440ee8a2d146a28f410d8345003215440108dd906f20ee402c801b0a72180a010ca3d000a002463e800f1776065c6488567009a06dc305803f000e000c51d8191145a28d400c83931a8e07746d782490146086c1a1834500360f6429c863d1c5200cc010856f0ed22e9c02280bd0596180c37180590046069c239839100ee17d451b8d5d04061edc029806080430d9c02c8602803700fc00380031476064400281dd04360d1c1a18021001e28b451a80190aa20ec41c98553005a0924242838b0036222c39888970092031c09a8a37057a012c3b2876301c217844b685931322262c3aa847512fa05e4254803900561a1a025ca2d0aa204e43488417023e15bc279808c809328b42a8856506d6105a010c007001e28b40028a35003215441d88003147600b40ee83db120e2424240838b06d60704348401f868e20d42b4401b9466032c045401987260142003ca3b000a09240ee80b1001e057c00f8a31054e099c5168a37000e0ca42b88569072628d2003c00f000a0774001815f054e099c00f82490162015400c8a310aa628b402b8835000e0f6c482826b08fe1de43648a330796154431382ef098e169c2f2812f00361a540054007800a00240ee815f00ae38f451e80031b5e003c153801f049202c451b844f0032366465e8c7d177601340db834d0c1616bc09b8a2d0d1e150451a8393057a095422c8387015e0e8c00380491465001e00780050012077401f800302be007c01082490162015400c883501b62eec6208c2f0422366465e8c7d009a06dc1a6860b0b5e086c714848d020e012c0034057800a09240ee80b1146e15a41c98a3480ab1ca446a8569146d00860028009054e077402b8615049218dc0a8817d02fe06040588021146e28d41c98387015e0bdc10b821500f2015202bca37057a28d200fc00503ba007c1a183450bb90146291871e804b15441e5805b1115007e51a800500120774153861504920e4c0128051070e02bc31b81a3007a14f40a8849904aa00e451d807f00aa0244052801f041e046c0bd8365146d007e03f803d091a0814524843b0312007c0e780a702c20a3c17f4055810e00140af8a3107260df451e897f070e05d41538267000607740078a2d0a7204fc135800100aa2414484847f0be61b245198835146e15441e5853100e6024c2c984dd0835015601f8a3d000a07742a98003146e079414b88350c5a22dc45c85da80a300141c98615058600e2012c0050726185401282c3007300f429e82ca804b00141538393070e02bc1be8a3b007e07740af8a310aa618540018249034600f429e82cb04aa07fc0128087072620e45018905146e085c17d82f706e21d5445b896c804b086c51e4019800a07740af8a31001e006451a8a3d146e0aec03d4019800a205451b4003800a00240ee824914720ce4248838f010a025400c835900ae02840b08003018200e451a4003800a00241248a39012a07742488339071e02141ac8057003202840b08025001e28b42f48003012e014402a819514650156007800514720e3c0048249010a02540ee84910672)) (q (ReplayFast.packedGroup 5 0xc384402980061b8200fc003094d005e0018016803b000c15a401b800600fa009c0030da100260018036800f18e40024001946e001451c8a35007a02141ce8253018228e40028a35007a001c0018001073a004c1668a3b01ee0d745198027037e011a000c005001200042064013857a28d2004c1db000e00141298a39146a00f40098a2d03be28e40028a3b000600041298a3503b20abc519804d0012000c51a80170dc21d840024013810a28d41ce82bd059a07ca004c49505e201140184007800628e40098a36800328d400082bd146d000600280091472000451a849104a602141ce803d06720d6406081dd00de1844014817b013d000600e8005147228d41ce803d028a28c400f80350072006c0168a3b007e052c000829305ea1bcc003401d8596001451c8a35073a00f40a28a31003e00d401c801b04a602140ed80c1008601f200dc005147628dc009803f146a00f41ce801b02a2094c04281610c860a4c16585a5005e00740604039946a118a00ec009000a28ec01f8a35007a0e7451b801b050e28b40a58253010a00740b086f312da00ec32180390fde05ec14b854d02b601240868492807303dc14382ee806b05340a88005147228d414184630ec1004e0098a32803f001451c8003003e05440a68547146d00c63388030805f00d4515402d84920392013c52d004d004e0028013147d006651d8005066e28e41a18019009a015c28a801f146a0ac451b4019866e28e402b8005068602645168a3b005a225c44986d100ba00bc1248551009a000401c8037094e03640e880410c7208ec3a08a3104ce13e4030801914690186238805f0c4e08dc267405f9462225444b828b0176262c081405d866e28e41a180570dea28ea02dc79b0b160bc2017c33714720d0c15a804d005e28ea02bc3470dc101560ba88bf06fd014e0b2871680a3054c206400980120012017c02f147d00b60168a3e8047008c51f404f907228fa003c007147d00860108a3e809b27a451f404b84a228fa024c4f5147d011e1c18a3e808b156451f40418e0228fa01fc905147d00e64fb8a3e806f27f451f4035849201e405b402f939e281448284ac805b27a422d8024800f28b44768a33009e27a416e879b09e6001a015c003147e212c0a98003147e28cc4f487a3092a28ea013ca3f120a00da011c55105161aca010ca050e2d007e5018a3e803728d416682950636084a00bc84b147d003e519862706a2131a003ca33109615440684003946a001c002800f145a00645198551003e000c01c8044800728dc51e80071466003c5168551000a006400b8a3101da000c29c8044800728f401f80070006) (q (ReplayFast.packedGroup 4 0xe4c00a8a2d1466154400e81df001a000400b8249006e006c018802f000e0084004823b00aa00945188267112e224c3328003146200545168a33006e189c11b800f1316002a006c005002a28b4519805b006e154400c800d0022008c08f803505b200ac00c800d002228cc0118015145a016c01b8551023e0b64014800501a60064519800d0022008c00a8a2d00b600dc2a8811f05b2009c51c838f0e3e019402c8163146900a65188029147228ec00b8a33006e004c00f402b80560e3c0028a33002a28b402d800d0022008c01b855105b2005c51c841708b61c7a015c015145a28cc2a88017006e009438f82de805300140698015145a28cc02d838f0e3e01aa013ca33001a00440118a3b002e28cc01b8013003d00660158005004e00a400c8a3480531694028400380be200400140279466005c0138a3a802b28d40028a37002a28cc158802d147500660028a3300320b0c3b04023800a077c00e8052802b001451c80850002092451a839d058e008c1938029000a000451c8015058e07bc0b2824f147628cc00b80268053059c01980c8804700040154017802e00e451c4017802e00e400040178052005c13f8a348007000c01140398006013a013c003004d00860018020806f000c02640358006012a018c0030a2900be00186e6805b) (ReplayFast.packedGroup 0 0x68001146600dc00b8003003e004c51d40039476001451b8a35057a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000805000000000000000000004000010084000000860200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000805000000000000000000004000010084000000860200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000805000000000000000000004000010084000000860200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 54, 59, 86, 91, 100, 122, 204, 206, 215, 230, 235] 0x84000805000000000000000000004000010084000000860200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
