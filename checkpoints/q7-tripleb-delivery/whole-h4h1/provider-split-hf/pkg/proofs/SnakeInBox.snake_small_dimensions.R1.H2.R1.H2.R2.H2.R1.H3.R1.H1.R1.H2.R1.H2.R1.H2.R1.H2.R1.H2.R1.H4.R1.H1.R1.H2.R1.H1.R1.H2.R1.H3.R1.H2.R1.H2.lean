import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x6604c)) (.fork (leaf 0x1722c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc157b2f4)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a83d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xdd5b3364)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x105163) (leaf 0x122894)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1f63cc758e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1298a2)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021c434851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc8589310)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe37a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1822c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124898)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4780f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc70881)) (.fork (leaf 0x16e2bc53827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf05d9256)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc4d82302)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba3544e895)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x145e84506))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b924c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1422744a81d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x123896)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb4561234)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x420740c815)) (.fork (leaf 0x15e29c4782f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x121812)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c678c7)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe65c5250)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdb5af24a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x1161a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf45e1258)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x73066)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f23c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc53837) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdf5b724c)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c336)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10f18d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xeadce252)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 9 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431823) (leaf 0xca58d240)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a2444688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe45c124e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c456831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2844f89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba56d236)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c470881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c63897)) (.fork (leaf 0x10a16f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee35c5b897)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12781e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4246)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xce595242)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1de3ac678cb)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe75c738c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x109151) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbf57723a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6d05a)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11e88c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3785f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12689c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd159b244)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb155b2b4)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e4748b9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c698c7)) (.fork (leaf 0xea1cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1101e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x120890)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe3dc024e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c53867)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb956b236)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf15db256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f88e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2dc4f897)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4c821) (leaf 0x146685508))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba24c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xd4da2246)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb5563234)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722844c889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcd593242)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744888d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1a233c668cb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xdbdb035e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11d80a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10616d) (leaf 0xf55e3258)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc3d802fe)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x102175) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd2d9e33a)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0x11718d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb355f2bc)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcb58f240)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1288a0)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2e45a895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x142854))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x5)) (.fork (leaf 0x10d1a7) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12c8a8)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc758730c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17e2ec4f89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x148689288))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1121ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b806)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12b826)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcf597242)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1101f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846f8a1)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdcdb2362)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc05792f0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11e80c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12681c)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd0d9a244)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c69897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120810)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1e63ac71863)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c456831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd7da8248)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149862))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf0dda256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11f80e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3545a895)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x146685286))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b9370)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd45a1246)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb4d62234)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22644a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x121892)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5388)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d452895) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf4de2258)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1d62bc568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd259d338)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c718a7)) (.fork (leaf 0x11218d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1111a5) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcad8e240)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d239471865)) (.fork (leaf 0x15a2444688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394668c5)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128820)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce31c53867)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x20238460881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12c828)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc758723e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12789e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x10f1ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd5da4346)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6d66234)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xeedd63aa)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xced96242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe7dc8250)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x5a034)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12d8aa)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x72064)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc2d7e23c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc53897) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdedb624c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x140850))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd1d9c244)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10e18d) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10e1a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xea5cd252)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x19222424809)) (.fork (leaf 0x17a2b45288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x10f1e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe3dc037e)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4d88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf1ddc256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10616f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc658523e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be35c4f897)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f891) (leaf 0x144858))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba372)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd55a3246)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb5d64234)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xee5d5254)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213425845) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcdd94242)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1da3ac668cb)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe6dc638a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xdc5b124a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11d88a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc4581300)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2d44e895)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb836e)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x123816)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12a8a4)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c629c51883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe5dc4250)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722d452895) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12589a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x85)) (.fork (leaf 0x1101a7) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf3de0258)) (leaf 0x10d1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2d4568a5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x148689510))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746689d)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea19422825) (leaf 0x124818)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb7d68236)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12b8a6)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xda19416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x122814)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x129822)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xdd5b324a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf7de825a)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c41ec87390f7501ce039851314050fd6085838a87e727e42ed863687db08142db860f0b610f9e15b82b303cd05960b289f887c71ad41ec43df8f6e2ac43dd43d98f8e1f040f843d78ee625ac3d943d3863e10e21e4c55d13e90eee19783a988b610ba1cbc83b072d0e9650282f705b90e8e0de8811072f20fc0f843818ac227d2037c06f0ced0dd622e842e86bf1c9447f88be86b71f8c3f381e2837b280c40681bd10210d564fa830106a701b4066426b940a0894160426984d209ac0f3434b9cfa3a3215ac2b519c10d2615a8cde868f0ad466e4345856a336a1a1c2b519b1087610e8bf6868308745fa433f843a2fca199c21d17e10cc610e8bee845708ac5f4432984562f9a193c22b17c90c8e1158be2863b08ac5f0426184c22f2a18dc26117910c661308bc6862f09845e2431584c22f0a188c00b17750c3e14d8b68860f0a6c5b342ff85362d9217cc29b16c50bc612b8b4684cb099459b42ed84ca2cd2133c26716510a7e1338b2684472c6414f822316150ba614f8b0685b327cc3a442d393de1712168c9ef097d0b3617c8a0483df07bc3968a06858b1d1447642c185de0b7215ec5970b32285a15dccf30e8e33d215accd50002335a0b0c16113f10a76036806880630924018825084ff2cfc5a082638a2227ea130cbbf040a2f02115cbdd17be043e2f089f9021e1794504421f979a29045e7421d97d608245f642158a9227fa109cbad17562e0c51e8b848017002c5cc8ba880170ad410e829b16d60a245ae827f169a099459e8263042a087c11582610426002c7458e891599002e0058ada8427084c574426184c22bca115c22b1601087e10f8b10842b0854590426384c62cba10ec29b0512095c132826716fe2e045b78b6916b22d6c5a88b49166e2ca414e8223043a2c245858b0515f203b457b429d96320a7458a42b585360a2412b8b95172e2e0c5c282b116f62da45ad8b47167e28d45a042b1970a2e0c5b68a3b16dd0a7e14f8af503ee2bda14fc21d15f10a762b989f685372d7c1038b608513095c13f8b4a84af0a2414d82570446087458d8b1d162a2c245858b0515f203ac57b429b84ce2caa144c265167109fe13f826704c62cb213fc2651675099e59180031649099659881fb1665098e10a8257163d085610f8215161d087e115821f15fd08ae130822b15e1098613082631d123a1c565426380162b62130c21315cd095e10a82231619085610f821515f9087e115821f15dd08ae11582571d0e3a14564425780162b5a115c21315c9088e10a821d15f5085610f821515d9087e10f82231d0a3a0c563422380162b5210fc21315c5087610a8aeb043a087c7408e7f1585087e0058ad0843b084c56f4215842a08747418e81158908760058ad2842b2b84109c9f115b9002e4f68ace80130024540800a8423002453f800a841f002453e800a841b002453d800a84170024538800a800f002452a800a800b00145138006841300145128006840f001451180068007001451080068003000450f8002840b000450e800283f7000450d800283ef000450c800283e327cc4f78a1283cf27c44f68a1083c727bc4f98a0e83c327b44f88a0c83b7002c4f5800883b3002c4f4800883a7002c4f3800883a3002c4f28008839f002c4f08008839b271c00541cb938a002a0e3c9810015071643f800a838721f400541c18ebe001a0dfc75b000d06f63ac800683631d5c00341af8eaa001a0d5c753000d06a63a88006834f1c5400141a58e26000a0d1c711000506863878002833f1c34001418d8e06002a0c5c605000d0626300800682f317fc003416d8bfa001a0afc5fb000d056e2fc800682b317dc00341578bea001a0aac5f3000d054e2d78002829f16ac001414d8a72001a09dc537000d04e629a8006826b14cc00341318a62001a097c52f000d04ae2968006824f14ac003411d8a52001a08dc527000d046627d8002822f13e4001411589ee000a089c4f5000d04462798006821b13c4003410989de001a07dc4eb000d03ce274800681e3139c00340ef89ca001a076c4a5000503ae251800281d3001c250800481cf001c24f80048193001c24e8004818f001c24d8004818b001c24c8004817f001c24b80048177000c24a80008173000c2498000816f000c2488000816b000c24780008167000c24680008163000c2458000815f121c00440ad890a0022055c47f001102a62358008814f119c00440a3883e0022050c31b0011027e18b8008812f0c540044095842a0012049c213000902461088004811f083c002408d841a0012045c20b000902261038004810f0814002408583a60002041c1d1000102060e7800080ff0734000407d838a0022033c11d0009019608c800480c7045c002406181e6000202fc0ef00010176075800080b303a4000405781ce000202ac0930009014e047800480a3022c002404f81120012026c0850009012e0338000808f0194000404580c2000201cc057000900d602a80048063014c002402f80a20012016c04f000900ae0268004805300c4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3444fa42e585ca2812171c2e3140918de1708a048ab315644fa4633840e14ea318c813140518be4078a0283ab00040ea462b9022280a105c20b11050da61b48a068c4f081407a428b8516280a147c28f14050a361468a028c4b07ec03440cb819627d206ac0d513e9187e06689f48c2b033c4fa40d381a627d2019c1f70065059e0b389f8842f001410b436f86de281a1b3c367140d0db61b68a0686d70dac503438d871a28221c9c39314110e461c88a0888470834211416382c627e202dc00300b5072610285b0800f001c0e4460f9182281a303c8c3140d18164628a068c0719dc4fd46019176281a218c431141516062c089f689fb07ec27e45858b0a27da2bdc57b13ed160e2c189f68afb15f44fb457f8dae27fa18cc57f13ed0b4e50380ff02aa053c16942ff940e255427884c484cf0c6417f8bb5176e084c30082ff176a084c5d58bad176e163c5cd8b9f1712099c5b6821516dd18064fa8b99173e2e2413385ff96da2dbc04ec09d14090bfe5cc82fe8513282422f8a0902160a222fec9f50dbe143c1e4410193f204040b7816a8bf730b43258c2e8bf3213442a8a168bab175458b42ff85fe2e8a219c4331ca917de2198e5284ff09fc5a145a98b522d4a2faca030e4e219440645f393f614342f745f18c7227e22f7c9fb0d4e19ea2f6ce3512de38da136cd4704da35222f5c2070a1a216429d45e998fe1aac64045e79b2e21046cc408b8492022c12545e58cae060c0f8800503cd0c4665d83111971178e6468c7f1902294a2f0cd470f9235222a7c84f142d0b6e50282db14720b92202c977080a2822270c25114560932263c4e113ed05a60b489f8894f0b8453282da87530ea4505438f93a6131a188c9ff0dfa27da183c5230af50bc64fc85df097d0ac6310862303c50a6e1c78a088513103c27b426183ee129a12bc61f0c32078a115c9fb0cfe2a8c33d421f8b7219da10ec061010a0782005c21f0bc20874115826517b6098418382f10016095c144829b17762ef4158831116de2db45d68bab167e2d04052854f13e90c465a38b5b06222dbc5d68b510aca27da188cb6916ae2d9c5be8b9117322e92178c2f116ee0c441098b8c860f0c44109830717222e9c0058bbc8bc316bc602421f982e30542f0821f180d17861328bd706520d0418dc5af1805099618d85e105fe2e9c1328307172517865dc82ff17322e8a17fc265171e2e34158826784462dca132c22305e22de2111c2ff0bc2178c13282670baa088a2f1c27f168917862d48b548bab27dc58984e11629173666380071991172668080051a05171e6878d11045228122e2c9f71b9621e46e645bd9c5a0fc47174433886639442788e4e8867281c2198e51088a393a219c43314150c3e73682111cdd002673a80091ced0c1e1788b7d061e16a41448b5885e30c1c2de827f05e116f62d48b5684ff2cfc4fd8b4104fe01cc4fa45af97f227fc3128bfa857733d415d8a09040633ca2d6c5c10ced16ae2ef86f30d3916a65a7848116a116966a08d551aae351c6a48d3b14d634ca2ccc1f1040e079a2cbc445130a10da2bcc6a70d4a0f622b0c001044215822bbc7d5142d15c63d987bd09aa15ac0f887cd142d15b626a81f08ad71f2c2ae456992c2250c49e456183be07522afc67d13f50ec670983b11c2915763e881f08aaf252449e454989e614d20d8ca07038206c445f453f940e1c9446281af03821ed229ec765128e24f229cc9f912e60fcc29c87410a6d14e627287b28a6f0fcc0f145358ee61132299ce13074e3852089c9f90c76055c08981f08a63281c4608aad118514be4fb812b027615f2296c5270d6e107a295c80b140514a633a89fa82af27e425f81570c75149e35d86bf07b1149613a826f03cd144e4fc86ff0bb212fa288cd971b320ae442b8a02888b11142788a068a0310d450544fb8df215ea27cc2a501120aa227bc201071513d6447889103c513ce50282f682bf27e40aa815f0c7113c64d089fa89df27dc2bf811d09db16240f844eb8dbe1b8c4fa803f019d13a617b82cd09cf157c4fa44e58ede1dc40f1439d873a0e7c0f344e3867a0cec0f044cd90f227da08ec9f70afe04742bd44c9901a280a262c8bd140d130e70989031c291306429885903e112fe31b89f8896b281c1cf80fd06d912be50481f9073a0e561ca8a45071d12963328661142d128e23c8a048867393c7288433132a280a250ca4302cd127e44d889903c512766198c468937145c34d44999516161224bc9ff0c121b5a24ac8151405124e3a289750835124618f8466891f10f450a448d8e86078a1dac3b51429122e4788ab111e9122671e820d1c7d118e0f8873b08c6106a15ccd9705723662243ce131c2a243c48881f0890b182c49e44818a4a27da23fcd691afd11f66eb820b1bb111ae72d846a88eb0b6c5024473865e10ba237c325086111b65048741033e1192216c42d1cc911ae2168e628897112c501446991fa23ec50b4467888610da232c8f31411118e1858a0488af1a9434f44538b7a07c2226c2dd1409112e1458a5b0519111e70983a11c2910ce72784491ca110b672f820f1cc1109e4fb857b153615f20b5c16b13f1108609c816d03e1107e3e187c5142d10763a38a0885bf0b7c502441b8f6a2ad43d9441793a227fa1d1c3a31405104e1c88a610725102e2198a0a87f7) (ReplayFast.packedGroup 6 0xa222faca03133e17d235cc6dd092d07be04c809b03c107b60f781ed140515762ae86bd0d821dd22aec6b90d821b0c35e855d142d1dd63ea81f0869b0d341b084368ee70f8401f82488ed3026404d872c8ec3061c0c287128d5f175c34e46ad82de1662159c143147e05220f4ca0303d20acc14740e587b21abc35640e381ca038c50a475f8c36185c0f1475d890215ea245c48b14111d6e3d987b70352044a259c4b304c10ce64518a0b06722274504475988b22822144ca090216117c14487bb0f6e080c208838a8eaf049c09c85808eab1014204875288af175c22b475383e20f6439d87bc8e47281c30286070e4616fc0f841bf8c0e06fc26247518b7e196a3a7ca030a1a19740a6862a8e9b145c353874b8d3e2a9434d44a191fe24040f8426384c627d20b2c9f9094205920dcc1b9037628523a4c4810a3e0a9a3a3c1dd03a900ce01b809b024600ca39ac1ff03a912462488a0a80b3016402b865e8e671b8c36f89f501320d52398ca0b08ba197c397c187030a0782313c16f02e60f9a082c1050c4d1cb619b833503c11cae09f8a4902811ca60b7817303cd13c60f583eb04910e561ca8a08889313c42248a068e2f00f40b981448e2b152c27e4713846608d40f046ad883e1ab41ec46ab8e7e192a34ccda51b4e0ae46c58d6d1aed03564fa80d5146618521a2cde71b860d12342cd731b1919fe6b98d868cfb35346b0467b9a4634da2e3cd231a790d0e1a185c68cf3321464c4677990a327a33acc5918dd19be62c8c7486630cc46234315862a3092336cc0b1849173618a8c1e8b93302c60f432386461a146d94323864619fc6cf4323864619f46c44323864619ec6ba4323862219e46b1431185da17346a742ed8576172469c42bb85760bb4191831119d50aee15d8d2485db17941768677196117962ea8675193517562e5866f190d172e2e1866d18e1170e2e185d518b5170e19885c3189116be00087410f7a1dfc38b4331863a16bc61a431d862a0cc4610429d83f60a7218ac31d062a30322ccc2750f9e1f6413785988b7b19440bd85e48b63185c44582050bb616e42d8434b937e1d2a194c9bf0b950c4e4ea892484f30c4c13c422384460ca214fc223173e0a7c2de8bb2863b088c18e834b174110ce34c84328913122435547118d321aaa387ce111c411c367078e208e17384470f47099c1e387a383cded1bfd1c166f68dfc8e0736ec1a447019b2a36aa37ecd931b551bbe6ca8da88dd7364c6d446e79ad23602372cd6b1afd1b6e6a18d588daf35146ac46d59a86356a369cd451ab51b4619f8d2e856b329415a46cd994e0ad2365cc7d19211b2663d8c908d8f31f464946c5989e319235dcc5118cd002e0058c408683002c61f4329973e0c72111c32904462dd2194cb711715002673380088637399c735426584ca30a2174c265184d002e132800b1855099e1748c0e84cb1aec18d83410652099c1328bd88d770ba460946b585d23042004ce69001110b672e842c8867393421946ab9c9610ca2fbce490bed122671584888d3338a424445a99c4e16a22e2ce250b510d266e48348868f371c1a3447d9b8a11f42e28dd088fb11f46ee46859b3619fe6c2867d9ae219ee6af86799a96173669a85c98576348219fccf1067d0cce6778332864f33b419345c799d20c8a15dc3110b8e172467382bb19ed17262e48d048b8f171c68942b5996e0ad218bccb5062d0be665982f8868732bc17643118cee0d0c2e68cad062232f22e6c5cd199519de64b8675990619be636866d98ae175662285c3986216be60e8331862a302218ecbb1053d0c562de85af06620c745e88baf062916be2d78bfc8b7b2e741a5cb71170d09fe582827e861f2c0c13f4009869600241878e728013002473d434b869616f41878e708b7b002473c4489891238ec2de8e328913122472145a98b5238e42de8e308b5312247204349869217146ea434988fa37821a3c3470b8a374a1a3c47d1bbd0d161a285c51b9d0d1623e8dda867f0cfc1a282bb19fd0d162e48d0c867f171c68d433386660cfc15d8cfc867f172468543338b8e3462193c32706660aec67d43338b923422193c5c71a2d0c8e1918327057633e2193c5c91a0d0c8e2e38d14856b0ad4191831119890c8e2e68cd2862f0d2418b831119850c5e2e68cd085f30d1c17c831119810be62e68cce85db0d141768311197d0bb62e68ccc85d30ba419f826717aa0c9a174c5af18010a7e14f833306460c5c5e9429f8b5e2ffa13fc2f90b5209fc176829f05d217522bbc5c313f515c66e082cd1b7d10be43c89f6819f1a8c35386a90d4a15c439d81f109aa1edc2b58576819b27d401f80cf019a091c5188524825b282c22c842e81eb0814096810501e9153e6cb8d990a22153a266c4cd05c101a60fd807b00d119a60fd806d00d1199e43a89f688eb21e423a43bb8776282a332c65102f62eb45d585950b1e179406d89f48ab727d42ad8a910701198e4fd867f152619f208fc209073e040c0b780fd023d14ee28682070d7e215429d463b8c7627e232fc42f141510de21b8a0a87170e2c504465d8cf627ea32dc67913f5196633f89fa8c7b18f44fc4287850e280a325c0010e2d083610689828c9322fc503464791de2822322c8f71411190e10789c88c7f00143b0463991da2822241c8f514110846108848281a3))) (q (ReplayFast.packedGroup 6 0x79c48788d69213369470d8db71c160d1c482c8ab1bf1240e28581f091f30eb44818a088aef281c2bb860091ef1bd434b48f191e2281a131c6df0a1e1562039c07304c523d643c88f38006079a478c64915421812477c0030586079a476c03f028123a6083838a91af000c0f848d58e86192a468c6e30261232e09888789193244c31f48c581fe0512371c6dd0dc6050a1cfc0fd073e0dc207fc0ff0aee281a461cd331aa2354c2f08d1f0cf5161e01f83e50491014630f80510c29060e6168c2f02f6060c0f344ed8b0e13b2031c14100c6050a460c9f706322a542c148bf821e177c14d48a189be0c62435c1ff0e8d218604a81e68cd301ec334446f9416110c23746119732084a259c54d0c22136c259485f93f2040c0b781668f6308240f847a190be21ac50b471994062184317430f8f420c3c38c47a1940e0c3c706870f11421e823d1c5410afd15c618785710f46355c6b38d510f61099e2f68c1b13f2301c4098267184630da1cdc30f073522f618787a088670c3c21947038ae21c0a1a2c7a30ae20d1223ec57108f91ad62f686b486871f441a142bb8bda1f4413f82bb1a790c9e3e883268bab17b413f85d5193d0cce3e883328da31f4436842e98bda0ba245dc5ed04cd0c5613f85ed062909962f6826485db17b43e8827f05d9172e2f6827f0b950c4613f85ed0fa20c446b045cd84fe17b42e645e58bda09fc2f248af84fe17b42ea8c98866317b413f8330863b17b413f831c842717b413f82128b8717b413f85c318e91b1600586c48d77002c35d4711861e1c42244c30f091116a618785a88b8b0c3c2e247078f461c1a382c7a30e090d1e2b88346869315c46de8348915b1e8c6f448ab8f4637aa454c5450a8e078a453c1ff054900be0a0802f028d1b0649f8945142d1af636086bd03e1107650481f109421cec232420384061072068c0d31452034238dc7410e3518ae3178aa90c5505ae0b18a4b02d522966a385991a91228e26f89750f6501ce03989fa8bff088411381e085c3281417982e0894f129c502458f975a163c5d5454396da2dbc2ff854313e9126e5018d6f0572126a450ce1b1c3a130c7018e06913f384c43c8e14912b1d8c3b381e2912711e450589d113fd223648183af1411221e502822505ee0b72441c6dd13f50d0638f84c4801717b41a0800b10263062005c2e900151e8e6f183391bc917b65e685ed179a03fc5e745ed940e15dc5e7430f8bda282471b87a3108509fe187804304fd220618189f490ff17ec603487d9406143442c852a90f7282c22c849090f3248448f81f083d3112c0f481e690e31ee40ab83d8907320e4241486d84020c2c15643ed83c6127c2ee83ec90d326b44dc84368f7f1efc50240ed81da03ac2bd48658b0203bc2bd47838a2e1e0a2c6c58b0b1a285a273c4e713e92186548849489df27dc0f884d509dd216e4fc897309be095c3ad484d93ee161c28b858090970c2c21783d90fea1d4a418ca09112e26ac4b585d71062120a423c30b12e61fca421c97313f11d464fd86a50ea121064fd86a50b7e157a0d8ca0709aa136c0f881e30b7206c241ec97309be1eca0b6c60302da19720fec1fd03a90c0e18188691405109e4fb84d513ee148c21340778e82078a035c07700d520e60d78638906b164c2c88a16845f2814117839386160b6a0fcc38b072607e403381e68f6335946be8d8f0f6101d603a806a9063062c34e4127824e04e42be482f840a078a14ac29505260e5238cce0d0e1e1e8470d8e1d088e3804703412f8e32192a08dc12f023615f2209ca0902060e7c20946b198fe1ac4640482d93f61a9c286829e893735dc6c58da0853f27ec32d8a9f0cb9088e1ec85790935084e1118213053d209e0388728903b0374003481b8b22107a40ccd271a75205670989211c2900b6068802d0c3d112e5018071056e112a409cc2d02ee30ba408cd9705923662407c1e70e5200ec15942af88be08041528a6f055d2036504829b14be0e4a405cdf51c0d18f662a8c5c831327e42e9863d03121a7a403c9f90ba61a740c4863c8d6731fc3598c808983365c2608d98900b03740f348038d36056434b4135892a04d4264471b8e36192a208c41113f108b6118822d03c11ffe3db8aaf0f711ff626a87b68ff330b43288c2e8737282470184470e12382c70d87a087330e6c1cc47f798fe1af464047f5885e0f7c26a89f68f631c0434c87031b6e1c141a387b08fb71a8c3ed47e58fca28223f9c42f0f6e137c4fb46af8d4a1aba3f8c0730a1e187a3f5cbad1756036c07081e68fd307240f147e583fe0e523f0c1790abd1f7627a853c8fb71aa450b47d79b1e3692035c06b0c491f566d28db68fa3338c0f68ce48093012401947cb87b207c439c87bc8f7f0bcc22647b18e1237ac3d087af9bf21eb67058e1a8f4f1d144b587bc8f4738d42088e368f431c442e2842d0bee0c6c235800887330e6450a479f8d4e07c23ceca050c6e299c226479b98ba31ca3ccc50709f9124e26f84928f071a9c34d451b8d4e146c34d477b93ee21d44fb852309be15ea281c50309f912b625682608ef3174c352869c8eef062c0ad869c89cf12dc2c484e68d87281c4a388850d851dd65018727133e132217fca070e4e170417f44499346112450141318c0604c42af47238fae1f4c50b46c3940e1284391428987be) (q (ReplayFast.packedGroup 6 0xfc44a488ec946f137c08e875a899f27e426f89730c7512b626784ac8cef19dc17c4a35807e28ce07c8a3187d60502033c0550072235a032c06700ca0522517c3eb048d28ae4908d32944f289c5048e57136e3962513ce5708c2396235dcc43189a1aea512cc790bc514264fd87c10f8e0f64284842107030f2454283808fc3062c3f04a23813a27dc2a4854113e9108630184210cb9041607c81049443282c2218430943f282c22e89ee943b27d421782da93df282c4f7865e806b00d40f3494d920a382a242c94d090923fe50388ff0c09286e33d8a198cf20d0a509ca0703d6110c1b74a1180861562507c73b0f710aae1558a3705590f9e1f38290941b0b6c4fa42e3940a0b8c5348636940318444fecb6d013a2dba21ac45d086927ce32a8d3e88df110c192846f14a210da3b6c47714091dae3b5876d03c527c650389470c0927be53a850093db25b4442893c91d32824396820111d127ae31081c885eb1194559848285d70bac17a47b18586214c3d849e99a8e14946a449e79aaa16946a38d49137e349c3e786bd13cb0be46448c9c93c7351c4f0c5331a91277602789dc93bf03e42ff49dd873a22fa4bdc25f04ba0932363c5c70d8d23662f788d8862f03e41b44053850e014c14742f9868a0be213fc34504fd0ad61a285ed18f20ad464686d119421b6c18b847f0caa1bac69f89511aaa1c246b3897b11790d0e1a2834293b70d1418b46cd868a1b324ecc34505690bb61a282ec86230d14188407988be01e415347b18f62079a4ebc61d0df218ea4eac1f303a91a3e15482a7085e080c3de468d8d1a1a3c2c049d39c0228241918e0b061e1c3c6fa88bd1be2130c70d4827940a0bbc29a41e5851e0a2c0f288268dcb10f4220817481ab1104108403b93ea00ec06a404f855a013c15242199a4e35042d286d31ace1b946bd86eb1b1e25446d28709068e086445e40bb817602dc4fc84df1155273644887429393369434c89c78bce360a31ecc8d0bc617a431e49c5922a274421b49c390221304001839c91f323e444681e6900f062454c880693831bcc0f185d90d3d055e4fc84df0df2055a4dfcd470fb235224decdef1be923d644688f48ef71dec37f89f6922338041be8e02876f384c70a8911076d26ee07f836884ef024c13b483b9076280a47ac8f911e926e6032836e9207147c2bd483b92060e8a382ca0310761c124c3c9ad12d6261a1a2ccab036e32a2132c34504ca26cc611426584ca30ea4d9cc2d185e306c5278c18876f384c1db8e14935b10444b58a08934711dc3df49a1940e1704393899b8c022af4262450b9202280c250850b074526562ca859b03e1263e4fa854113ed263626d81e29313148c4324089810e02241464095812a023c146435393ea07840f7835283eb07d40ea43db87b6077c12449879412116c1fa4985940e192455586069307152c2a681e282eb05d40b88a149303141427e497f942e1aa44cc865c92fb08a4226403185de07ac018497b9af6386c6c78e0b12ef36941a3890492cb2814185870291b7301c3368c371872204c60c85c88e07281410d870291b305b40f848ab93f2095c25f47d193f2137c36547198dea15042c047079b42368c2f38d830cfd1c16392871885eb0bd450a470385de0b92365c9f90dfe0bc2363cd5104da230a2f6c6cb0d8e31fc6408c7714a631a22a1c9f71732150c10940e58e9a0f7c1ec80e50bae1a7446d88d908350cfe381833e86930d2419f432786921c1217cc2f9064d0ba61748c3a868b099461e433f91561c1a191c8ab1bf509fe1a287d104fe17b4191433386661f4419f8d308ddb0ccc6964655866634aa329c2b91406130432a86530a9d10464be8410836f27ec37681b713e907e60fc8a08924b0314492474f89ea2592236c74f13f5067e0cf874108da2a9432240b990c625da05ac0b901690b161628a088f4727fc37c87a28e371d8c38d489d940a0c2c10d82e28fe70c2c3f947f586161fd2378c5410de2162c18c46b98d7227fa315c5070e29119e44b8a0b110a22742338a0686bf0d7c5034215817608520fec33503f914ce3e785250fb21ec21dace131c2a14cc1da43b787720eda306c62b140505ae0b589f886430c840ff85608a2b16dc30681c889ff145427f8714888b245422289870a0119b635a866c92ef143c4b4496f89c607524b4c727133e205a1a3cdb7068d259e26f84be924b2494503496583c6095c2ec874292c727e4379875a924b12842df86488e8716e40e440b5816a1f8c3a1892492af27e441e873f10b5254e195832d03c1242e4858a06895312a41304215816e02cc1f6409d813a08544fa49518e061c124a7c4c3141109c613882731429250e18e8331093a204c60c48ad9b4211f64568db508f9245e48b8e149267008400f87eb13ea163c4fb49278dea27da3eacd8f0faa0d1a139cd4704e63522492c4f50e3e192a138cd491a8e09c2490cd4714d6352248ac4791409244e0a48a2d028d112622489fa8a07148428142c592d60b12068c0d113e9242e2e08949098903661cc80d901be0e7246bc09103cd1ebe63485e918e6322210cc8ab0f5d07f60ee821903f9178e64785e318d231ca359c1dd04a51ac635886b303e10ed61d58a148763384c70a83b107691af663f86bd190106061268a57049505f60be818114290ede1d083b71412) (ReplayFast.packedGroup 6 0x1ade38489050d171eb433e45b784060a9229cc885154e25ac29e44e9867211b629e8a0688c70e5c3e581f107b22abc390863e85bb0b74502443b927627d41e58773140910267098a3b1c290fb610188be878f135c31d41f39af2362c383868b1b41075621d89d302ea063e0d98142829b17743a1400788c6101c1fc89ff1542282449d89f5078a0ef41e583cd078e26b450285390eca0b6c217830913ee17d400386f513f61d343aa80c51062175c35784570d8626dc28e8a57086e0ac421f8a1502ea06cc0a68143028e010407f816b113627aa0b5c98303c6136c130414d8eca12cc1f640079412118c2048539140a0f1c1e5893b13ea2a8416d89f7061210bc3b2840707f227fc1e283bd135a11744fd846d083620f426384d5000e118c2048a05078e0f2c49d89f515420b6c4fb8539135a10bc236841b09b6131c3b287bd13fe0f1450489fb08ba0ef41e682070a1a13fc24f871b029a27ec3b286dd096616da0a6c03313a2293c398844903aa07cc3948515029a18340b5809d134505ae09c86b70d7e14344fb87570df6272c27440078eaa1b0c104803313a2293c32f873114ae10fc0ea81b902ea28540f9816b0366063c00380d7100917d644c871a8a2b197432d81b714f511b64ff83c5078e2a845028a0908c614e41e5893b13ea0b6c4fd89f7061210bc3b2840707f20ef41e689ad0406075428a83c5154227fc2318a050a720f1c1e5893b13ea0b6c4fd820303aa0c2420383bd079a143423683c5078e026c4e8873088db268c22682fd05f617d44e889fb149e1cc40538449006e05d4371846c8a2b1d5406286c3020a07bc22682fb126e1d044fd89d1149e1cc452b844903ee00dc50a81750dc606cc0b682b30a0e1452558c727128e2ac22dbc1e30b6e271422481308d871b0c50345b38b6617444f54105830a0412293c52707c51b0e4cf86c28a2b078c2e885148a73281449d89f507961dca231c9ff13f21874504893b13ea0ef41e583c7135a0b6c117842f13ee137c0ab86f913ae118c2a5854d0a71118e2178319023a043455d842f08c52aee0f88a9f09c12ade0f1851f8a3e18aa4abc9f713f2255c26f887512052ad64c1811c95671d044c14ab18b7e231a556c67b06891d56204875509aa0f7c3ec83d909c11d560f887550e761384555c7cf144d20fe41f860c95530bdc1244aa1941627444ff473d89ca2962237c46f141516b64fd899f0b59191e504873d0c8d29164fb88750a46160239bc42f108e06a441e412f8e6e04ba487c36f06da11245224647921e191a54fc73b0f9e1ed254dc7270a552a5e4fd899f0b82180a426caa5109921fe60c887f13f12a56287821f933e087a540ca811411186630c85d913992606290898090ff173443f46ab8e3e223c3554a678e3e1aaa38ac50f14cd1416282851f0e2913a6391841f04a209342744a9390ee21cc2344a9193a227fa547c81103ce0b0e6cb82c31b3121fe24e887f1285213606380e7091513be42684ee951b081c39448ef9b2e366440888ef09812a2606280c9091523fe503872511fd20ee38f87410c951c16382883a950f043c45541af835e289a328c6510cae07c2542c7d90fe912a6272811101de12a43a087b895071344254c2b10952078a245ca0909421914245873b0bae07c24abc4e512ad2a064da82c4948303bc086863a8793156c02183c892af27e426f8875023a255a1e4c38114820f2216fc25905bd13a602184e894c329840f84a7f8a3a139253ecd97057e3662486c907121a285a52dca0914b6078a53dc0ff028d24ee49d89fe94eb147422b4a738d5e088a513c7b915161ef24fec7cf03e1113e505843b089e10da3e6c9fb1a8e352445287230d4a266432d468b857235b231cc6a70d4a1f6c3e681f08bef1a2c343863888d717dc23549d3887610fc50a49bd82fe133a308c9fd0c2108666ae8a2704310e6e51389d2861f289c191830f073626f24a1cc4313fa250a13fcd5d13fa310c13f42b59aba289c15a4a71944e0c3a2b8cd5d144e15c245eca27073519f651388bc868b357433e42bb988627f41a282ba8bab27f462185d48dcf3574373447f9aba11fa18ac9fd06290bb64fe8c4305d9172e4fe8c430b950c464fe8d5d18860c422e6c9fd0b9917964fe8c430bc922be4fe8c43115d0cc64fe8c4306610c764fe831c842727f4109449d988612722e1cc4313fa170a362cc430d89002e621800b189e319a216ca27085911ae513846a94df35746b24a6b98863132534cc43189512f66ae8d6685d728141758a1506120b92181c4bd0606094225ec863097a1562533c8630ee924ee53389fb13ee1b7c37a893a94cf15044fb4a618e761d4c54587b8948f1b7c2fe8a470ab5297e24c8580927724ec2bf4a5d90ea13543e54a5b893e177431c4a5990ea136c3d949bb845626ea52bca0b0876114421b4a558886294e1b78379086d0f8e29683e3083d293e505843714a210c2508c54109da158a1d1c16d074506f60de8420915727e437c84d911550c0e1818a108f3f1a943cf4a47808629061818248937719743318449137514a65048a410a5205e40aa82f493bb277425f4a4581fe180a521c875107929060ac818b08c91dce17b8772814f281c505843b086e029c1b74a3d988635744fe82ed0cfa28ac1884a3b91f2081c43c4a3981fe192455f857691db)))) (q (q (ReplayFast.packedGroup 6 0x16dc43843e9845a0afa17dc203144d03964fb89ff139e272c4fd8093140a1d9450486f50a620fa424f82fb085e0c2c07242fb93fe1bd450480930b1e1144502876507d2226444d898305f626b44f082db094e281c04c8483036e19e42ff40e589b6039233cc121146916be60388bb04ca1aec5358c610bda31dc64686cd0da2150c64a88db14d22aba1f4c9fb13fe1bd4504874d0a622a9c0498a050eca26b456283e9085e0c2c42585af0b6605ac0f1878b01d61eda1f4c9fb13fe28240498a0508a2163c55384a705b614c43b280990bea1e5c2ff820502d50bee55389f7141226b43e8421187d210fc17d81b50421192e01f861187d60bdc2ff82528b1f224c50245318a3a18aa228c9ff08a227d42a089f688a327fc4fd89f508a214920dec449088606f2292c6df09072a9c2bf44518dea27da20ec9d1141510663a686af03e110564db89ab13dd0ece4bf89fa86cf301c56d434f8cf20d0a176c94713d909e653682ac800b00144ca42778e762aaa10ecb8313ea301c4fb8b990b1e250a082c121020906b65058a1f0e62061c10e419f835a23ca063c0e9018e039c20e40cd8b7e14c2049c9ff13a227ec4ff85e91a3e282460388bb04ca1aec5358c5318c217b46c189ad1c46282c7238aeb13ea2e14308803f11b629a462e8a250d9a1b4464a8ca113b6195450282f715de34cc69f86d30c96120c1f58a2f15a2138405189cb139e24546d789f717321bd43e8809313ea0bdc4fb86f51b5e0fac5688221044e00fc2708a2f18a6184446d8a6918ba391c4fd85e91a3e38045048c07117609945358c610d76388c0db86d9019a08841f589f505ee00fc4428ac5033e048452485ff03de04fc30f834f06c60114218419f844227d417b803f11da28cc1a783630bfe07bc5798430819b37c40668121149217fc1a981ef027e35b431b84eb0c3e01443f880ff01fa00e402285250f9a2a3c57a40cd93f61b640db89f505ee27dc37a8daf07d62b44110822718a6184446d8a6918ba00fc72385e91a3e38045048c07117609945358c610d761b8c5188063146605cc07f8a8f0bfe0d4c0f78d6d0c6e187c3f880cd008a1f3457a40938afe02742a5854d0c6e127c21780ad06122b1406784150cc6106407f88b904f237c40cf815d0242292416385ff027e19bc0d981b51912279c4e98a15193a12f41b3845105f21b9c04983b30a02349c3f5818718d20bb20cfc0ff1412152c2a6849f07d600fc4fd8a31033e231438b81b30b6605bc4e9859904ee0d9a241c64b15de34cc57589f5140a282c72389ff1412314c4fd89ad140e37bc442814d122a13f4562883b07e22b44113822113ee260c4d68daf1412130c4fa82f71a3e301c45d826514d6318430888db14d231745128c951942276c32a86bb0bda1b34368803f0bd238046c18e230dea1f442bf81b70906057409082c706a619bc6b687d289071b640db83f11412130c4428d1f180e22ec13286bb14d631842f688db14d2317451286cd0da232844ed86551a7e1b4c2f48e01135a388c371806302a20b1c3378c8913ce327425e82f90dce349c69d84830ae12bd63fa8a1f056a1d342434af3808a187a3e9cc890d5b1bec47744838fa622942418a8889fb1394511850709fa14744fb464b954e27fa0cfc9fb1412152c4c1849f0e8204bc513864b0fb2067c3cf8663118a05e43564af1836e28d2577caeb13ea281417b821b04ba09420c7c171031d2bb61918e0a95d727ec4ff86df15d22a9c2bf86f513ed2ba62a089f693fb1f6c43980ce8fa7351c3e98d489243254c51046518f9e09bc1a186510cf32af433c48a39a8e35244df89fc8dd31d0445146c79a3e1b1a2c5c9f91836204c2e543c993ea143c2c586e907910b1e60389f91836204c16348c394de24844614ae78e5205d4184804e95cb13d45624ae38bb202ea570c9d90da21eb23aacd330bc21d52518c03f146106be0e081ae95bf037406c4add868e2a846d24adb893a250c332c66518592b6650282f70ed20b7256bcda51aee0d1c6c58349115a0c3a56acca113b52b4e70988f91c2913be2ff8ad0893313bc276849895a300fc55448a788b2229c0f04acf986e29a2566c5ff0e6916f62de8c2e89c308a42704acb9aa229ba564c20913292b1e15e84a089c32aa4502439384ba097c27042c78b92127210cc65505f2086215fc393140908a61148a0482fb365c6cc8a8f058e0afc0be4ac5954e24f24f0c947110a2a9c49e42ed9026360c603815d192a306c15d8a3d05da354c5378d7d03e6363c23e87010d3225441a3839a91df34fc369847f1a3e360c69382191a76365c6cc857110b2351c69f86d308fe347c6c18d27043234ec40889e10ae11c866c188a511de355437584bd12a235ec3848d8f0e412b0e64a82b49583127462f4abf8df2259a55ec49d0ce92aee3e889f6955f31743d64aa19b2e366440885369437286c1a24a7b8cf20d0c51dc67b13c60d123d8cd291a7514de42c87b084af27e412b8536926f19d450c48bf9aa229bc6bb48058e4e27c2328cc2d185e060c10386508f5b360c63b863d1942276c32a8c7319121b5c69f8c9d1aaa0be425e8d270dce1d5669d85708e43242433e471b9b1622b237dcc9d05f11afe24e8c5f18e5120e5048885154a26c4241425184a228b41274483928a28243608469134e120a2f2c5e50685) (q (ReplayFast.packedGroup 6 0x19450389f708b227ec2c889f510c61b7c287854109ce0e040de89c480cb27d443189fb0dbe143c4d689d1133e02e44a38a0b08b221b43b28ac51122223c4548559096213d40b6850906ce1e62023ca0513fe00a460388bb04ca1aec5358c5318c217b44fd89ad1c46347c4e889cb154e273c4498a0b1c8e36bc22c8047140e37c422383210b220fac22789ef092227146b68449087e019417b803f0a762b4451789f70a8634cc1148227035a325405188db18d2276453485e90dea31dc3688c5d191a1ccc3d78ca1094e32744ed842f015a0c2417c8655142a23bc0d98e0312221fc4067862b06d901964ff89fb154e27d436f8ae90afe1bd44fb4047940a27fc4e88a0b0052116444986ff05ee0dfc32f8047030a061c2ff873503de0b72023ca0513fe224c4e88a0b0dfe00a422c837f0cbe271417b89f7007e2a9c37a80471bde0c841f5844f087e0d8c51780a30e66129c0568309142a06cc518813f149226f2023ca0513fe274450588930dfe0bdc4fb86f513f614c429d802908b20dfc32f89c51a3e301c45d82650d7629ac6298c610bda150c46d8a6918ba289436686d1007e267c55389ad008e347c60388bb04ca1aec5358c5318c217b450289ff13a2282c44986ff0a86236c5348c5d144a1b34368802908b20dfc32f8c951942276c32a89fb0f5e327417c8d271a821b4c2d284bd0dce27dc37a85e918d214ec6998b99007e36bc72389cf154e272c6c189ad1c46027404c857f0a4a06dc5c280a9045217fc16b805900be23b40a08913127a08e44428d471c0616bc7098e1506f601941d6804f0fd6060c3948c19068502a64fd89ff140a224c4e88a0b06fe2a9c37f82f713ee1bd401484590cbe02742bf86d9036e14c429d89cf139626b4568873505b609441f883ef03de10bc056820500b2017c27e8913127a223c27a84db0f6e1ecc08e826f0e46080c42d820f15cd011e253897d085e011c448888f09ea260c26d857f0f6e1ecc46081b709d606a4317404793a2282c44984a7061202b417b897d13ee1bd44fd85e918d214ec6998c9518a6317401f899f08b236bc7238d1f135a388c56283f1048e011c102805900be23b40db81b3036a21042f98483076a228c4c187ad1076380a023c0a31126274450582f7089a088411384a7061202b44fb803f08b21c540f08045008e187c0d981b5076a285435680a91c060e1c1534733813a07bc2bf805f15e118be3f88751132914ee10d82be86ff28144ff89d11416224c37f82f7007e00a422c8aa7135a0ce41bf837307060c7c19b876915b2384c7018def12fa17fc49e83f1048e26b455389d114160bdc449897d127a24fc44e8d331a3e301c45d82650d7629ac6298c610bda150c46d8a6918ba289436686d113ee36bc72389cf1396360c71186ad030e01ec3348625054e01cc6b689fb133e1d4431785e90db213ac64a854f056a3524451853b0e4518be037822b116e18bc3ed453b8b2a145c29d46ad93a20bdc449889d1a66314c62e8a25007e27ec4cf8daf1c8e347c7118c690f5e17a465189db0caa1ab442085f3114632543d6462f909e18ba356c733192a35b435647158d8e27ea37fc9ff13ee27ec4fa86c795d21bd42924679836e19e2350c9df0e2d18c60d98a148c5703fc32d45eb917222c456245b7920a22f21b5c39906d5164618f841c8b1f314c4fd8345147a351c6a489bf0f9e1af22aec5e9191114de17b825285b3080c16c43439a3e22bc1a1867b0d8e29bc6be8d8f0e021a644a88347120a29c46fa847d03e60d1451e8d471a9231fc64087cf0ab913fe4fc8c1b102628f20d5c1ab144d13e650383eb05ee00fc10d84b504d2094a233c0450bfd11464fc86ff15c50dbe051824686d7274c07240b98e2a29b405c436789021a3a188c49d06ce30ba164cc2d185e1fe40bd88a483ef2eb45d58ac90fd504d61c782d081cb281c1b78a3f06d502f668f83450622351c6a48bad175624cc2ca85328127239c34e402993fe10744fb80e508ba2814228858f135a282404989ff0eca278450389d113962a9c4e78a1f030a061c1f485f500520ce444d8a4f089202f4217813513f614c209ac49f02d6136c3db878e817b119c3b282db017a27ec283862b09fe183424082a50552080c42b8a27083e16dc1ec40bd893e07dc0f08081054a066a014c9ad13f628243b289d1154e27845038a1f030a061c1f485f508ba273c4e58ac5128200a42178531099227ec37a819b0f1a145c07380bf0f3e0f7c34784db0bd6078c2c985910bba285c4d386a080531d945628a0913a22a9c4f08a07143e06140c383e9026a17d422e878b05b6141c31584ff090213e415282a90406020451381ef03c21f1c3bf87c90f0a0f6431b82e1005200dc013863104120b2429b880f0e5202f402d478b8f1614340cd82db054a0aa4101808110b2289c0f7877f0f0a0b84318478b958a095c5138203054a066a39dc50d10b218322dbc6d902d91326217884b04ae16cc4c683de84af1e2c1ec85b302d504d62fa89e1140e287c0c3845d13f21be426f83f3097e04d40ab84ff109627e426f86f90c5613fc24085b6826b095c0b581350bea27e437c84df07e6260c0ab825702d607dc25687930f161e444a98a61149e1434264413583ee2b144a9846711be293c513887108921e1c3c081348993112422184c88b6f) (ReplayFast.packedGroup 6 0x175c2ee82570c8a085c2fe855b038e03ac42e804312b21ffc1d9824712b61f3c2cc81d306260ee449141cd93ea1b7c2878a09140e0fac3a28a47039a27dc4fa850f144e0f2413b85890e46266421042578dbe143c50383eb14121d144da8a810a06175c2ee86450952071c1cb895912ba0ca416986590bee1f6c4378836842f27d436f850f140e0fac504874504ae2a0410b818d0bfa071c46a886710022564301895d06520b4a12bc6df0a1e28243a289b51502140c10b818d0bae12a40e3812f03e210842d085a30a36267437b83b2841f00a44ff80cd024627ec4d68a090e8a27d41148a0707d6143c36f8a47039a072427285b313ee21d427687cf0f6a15bc24141c98a3e27da091c12313f5063650489b5041d048e4ff802913ea26b40918ac514121d1436f899f0a1e14a405a865d0c0622cc45b85b90c8a26bc4d281c903c62a0c1cb881710ba1b040c684828393147c4fb4123805227fc4fa899f0dbe143c30185b909ca147c4fb40fb824604840f040cd93fe00a450489fb13ea281412f825d04a20bbc16681890a1e1b7c2fe81c901f60fc41f58a07133e1c1428580cc839b07344fa424d920e385210bca09136a140c2468644841f260452d41bd84be097412884f28177325437d403793fe06f44fc8a090052083c05d8229006e27da0dec9d1141502ee05d809d037a281417b891505b902ee4ff8a09005226b405d820f837a281448a821b057d0736181824c839327d412e830312f507166448676837b27fc4fc861d13ea27ec36f87a313ed02ee4fc89f7032a1be405d419593f227dc37c89568177176c05d41918baa0be20c4c26313e905b650389470e4e13120a3c7450e7902a63758d8f12a23694051c34700f338045048a071bde130c35b40658e121a2a027c49d0cdd011e4428a06806f1d14521402993fe10744fb89ff13a228140278065031200a44ff8047014602a45038105081e103448a82110eca11644d6865f030e00dc014845913fe011c50280a3122a02a45038491086e1124027840f02da1d944fd89ad06fa0e1c03c850d0a0e1bd44e789cb0bea051c44d88e1093e260c0b58a2709b615fc3c387810f861f1420d86d9092a10bc1338a16828f273c4e585f5158a0fc44a084c904ae0db415682a5144e03fc24088eb0392260c0b581e30afe1e4c3c880ed0db2083c24a4079922a00a40548a07140a1164248804f081e011c0328189070e17d41be89ff014610dc224865f14ae10341fe816d04221d944d6860d0dea27ec0a3889b11c2260c513857f0f861f143e489cb139e06dc36c8a170bf2215c1ec82ab054e01e410b8209061206540c8872903ce207450a414793f62b141f8894b1282273c487836d0db21b3c07f865b039a285c1f18873109e07140de868e806f051c10181ff144e1cc43e480370c21051e50384af086e295c1ca8ae7028e048c3988320828f0d441ab8145828e28a40a2426790ae0ab2107c87310ae285a0dec4810b0106264ff89d113f600a44ff8a05008e019448a876502da013c20781890dea1784699840d07fa02a40518c531c46281c22c84911ada197c21b8a571c8e08446c184af192a06f46cb881114fa1ca450a832107d60bdc01f8733036618dc09f8357052908061338a6883131bd429889ad070e17d410086f50e9a2b1412b818911d6289a100c8e111ba29cc51341898dea116456284c904ae0a94513848111ce1a5a027c16d140a01940548915008e00a44ff80a313f626b40c4850d009e27444fc876508b2197c0c3818502ae0f643f982db0bfd013e4ff89d118a627ec01489ff140a011c03280a9122a05b40c4850d13f21be43b28a07014611646c189ad1c46391c2488d6d041e116405182010616013c27c420f9a6617840ab84df0fa212fc438810f04060a6c4e18c950379062605189ad13a206243b28459086e112450384910c1a197c4fd819b04f2055c10789cb139e17cc39d88550db2107c347427986160aba0c4c45913a227e437c8a0718a627ec6c18e231c8e10dc24884491ada18340c48d330bc2055c26787d11396273c3298c95037b36bc60388bb04ca1aec5358c610bda17a46348c77191a1b346f88a071942276c19986db08fe1bac4a888bd120a0d1c6d28d8f1af612f46aa8d3f0dda0be464e87af0a8631740d5c8db14d106264fc8201061621b4152873b10a612040c481f10006134c4ee416d954e27fa056cd5314dd02a601489ff008e019405689f7128e27440518459135a1d9456288b1122a10dc248836306b20d744d68947158a223c448898313c227ec4cf84590a621bd405484f5095a05b40b58041035614340de8483036e1caa0dec4db0dea27e413c88aa815b27dc014804713fe01945028727128e27ec4cf80a308b226b429886f501521d944f08ac51122223c27a89cb139e260c25680ad0a1a06f42bf427987da21c20d5c9fb0cb618342bc81ab0f3d083e1ec8a270d1e080c13e82a50c1a10bc429856d0f6d06f64a389ad0db219cc300887902da06bc0f8815712360e5420f82fa82db26b42078a87101902b64fd89f7128e11644d68531015224543b28ac51122223c27a80ac8173097c15f40ad8a7605ac26d87950f1e1ee43db89690eea080c21782788153251c31086230ed62b92051c9ad06720c7c50389470eca2b12032c9ff083a281401489ff008e))) (q (ReplayFast.packedGroup 6 0xd0c2548229044e27ec629836d192a17a428f8c5d170a2b5412b87af0caa306c16386fb1a7e19d469385a50da6286469d83130cf602b405e83031af21bbc6c88da5068e0d2414888750a4626d424c4291861e11f46d08685095a35b4212872d05c20a6414844ad8d0a35b422c82e1061227142208285087a18c421a44a9922a281424a83b2852301141484499819e1a6a246c50d024e196a1b9c9fb0dbe2a52050c9ff13a20ecc5028037122a02841b9876907510dce68f8a05076602842468c95180e22ec132800b1732084c3368813159e318c2f68329006e103c699840d08b627dc01f82f706de27fc4e88e471b5e272c4e78029135a388c48a89fb18a617a428f8c5d06da095c63c85e3058e2b543378655191234fc37d86d313ce349c24a83131a7608a4110822708420ce41c1831f06e60cdc3968ac51c0637bc70983f10c6e1404123809f093235b41a98441087a18c224cc9fb133e148c2f382f90dde2544034870900e61262246c9ff00520ecc50289ad122a065410d82be832b27e44fb84510ef6152c0ca40a193fe27441d98a05006e2454050876908410286246802913fe00dc4e789cb06da10341d9803f140a0bdc1b789d1135a245424a82290442089c2548d6d08420ce453c83370e5a2b14280835300da0fc4220843d0366034405082468953281448a8e230052179c1d989ff13a2391c4fb8037091a103c6998d1f180e22ec132800b1732084c3368813159e318c2f68c6918ee18f41a189fb18a631743d782f50caa17a428f8257058e19d433b8495044e08a469f86d31a4e16941898d3b133e148c6d782f7007e26b417c86ef08b227bc21086371bde0ce41c183730e5a0a8c4a88ac51c06384c31283f10e1201cc24c82468143028450a44998cfa1d4470d8e0b120a0d1c6d28d911aee2b2c6a489bf11461f3c3cf83970bde18cc2ca84ea892b0bdc16e425793ee1dec30c854d1306139427a8256891b0ecc50282f713fe27440148037122a12343b48420891b27e44fb89ad08a21dec16e89830452120a0cac9f7032a139435589828907223c12b42df84360b7a1f2c6df0f450dbe1f2836e88e3084c2e444619a7e0e4e6aa82f886db0e4c4fd899f0a1e1b7c1b643b393ee27d44fd86c713fd0db642080eb0cba139435186ab03c60db446c83970e721c9440b885d076618e446442c99a3e301c1a282c90b1d0fb669f8d5506261bac1f64435807e0bdc30f40e3975a038c5d5442d912216d42e789ea8843116432f441d959602b44df867b0d7a28621f6cd3b05f22b2c6c78ad687d311f418743e393f6314c2f4893686d70dac50343c984060e521dcce1b04ea10221c9c54513010e062de8c2c86ff384c47a8e1485bf0b7c128436d8a8e02c454141e594060c040f243678026003c4744357913616ca199c6cd06650d464ec833286871b34368432993b21b4218dc42d06350c4e25e86e6860712f46be42f9897a35ea174c2e914d509961328a6a85eb328c4ed42d3987229a2166c461141226da0eac43f03a90b0624c89f6855f248450542ab87d22812152c29f0a2906360c68a0484f30b0450242678a762812131c76509c1097629289fe84b3222441d42578fc6299a12ac4351415087e4d18a048433275c4fc42178e3227da108c0c9124904161968104841f11c4108414d91160532105c48313fd07ce51c8a0683a71d9c25941cd8de227da021c1f3093500de4fd8029141200dc4ff89ad0086272c4e789f70bea1d143b28875144e296428f81cd0f661f1c24f85b314ba0e5c28c850d0a5a20dc31989a51035073652c8ab680872814021825f11260afa0e4cca1193a276c10c41c78bba05e20dec25504b20b6a002cbad175600143f5418d85e61e720c4c9270905010e4ff89f5008615044fb4043805227fc01b8a0913ea218c02189fb031212c424f850513ed010e01b89ad0eca27fc5628941129600a450489f50bea218c4fd81890962010c4fa850513ed010e0f18043139e06320d6c90d1c2906364fa88630a1e06242fe84b70f220e5c40b89990b1a27da0bcc52311ed048e3ef820a808728242e882f502f227aa01bc02913fe00dc0218123140a28244428a0707d600fc5548393112e282c4fd889b067226b40c681050bfe07ec24f814713ed0636503803f140a0bdc51783eb09c228243a289b5019a27da091c0431412221450383eb1132226c19c89ff005226b44fa812313f6143c45486df14121d144da8503031a26ec4878a830f3e191c34184828247282444d89fb03921392021c043083a27fa021c9ff005226b4021809d035a00fc0de89cb122a1b3c50282f70246281417b822905b9048e56283f1048e2b141f889fb14121d144da8a810c8a071c0e688b512b2048c4ae86890652074a0e6c9fb140e267c45981cd0245074e1698662839b1a242af41ad93fe27d4021854113ed03ae10f89fa816b06140c385fe808700a44ff8a0913f627440218a0505ee06f401f8745135a26d40758ac507e22aa41238227044202d45038915035a048e50489f7019b289c37a82770fb2106205ac0eb150228242ee8745016a0334058814713ed03ae50487450ee21dbc066ca09136a296c2908798808727ec4d689ff041e2b140918a07019a281401489d11396273c48a81cd044e088453281ad13ea1b7c2878a0707d628243a289b51502) (q (ReplayFast.packedGroup 6 0x22144cf8a050a7627dc37a874d109624045584405992a0f8a1f6ca05055a28144d689ff13f602f42018a090eca14ec4fb86f50e9a20c4425434593fe274450541139c0602b41818d8f0e021a644a88347061e241423e8e0b00861c3c089834486970d2c26543e993ee136c130855311810f9e50487e30fce26d43a28a5a877335541894037943217a44fd4007800e00da1c2ca0b063e1164205437b8bc2347a164c07107cd044e6a38d49137e0ee433e40e58a1a196a05ec0bd13fe28244fc861d12f22aea05ec52d122a27fc05e89fb13f218744fb826707ca27d205ec113017a104429789fe817b0394089852d13f227fc3798411180e30644fd8a051b5e18744fb8b990fa2133c10985c9055a388c4c58e4706f62e141888c951a3e27ec2f48c69180e22ec1328c5318c231dc6468c191846084c2e482d318ba1ebc17a865500161b241a18d331a7e1b4c33a86771a4e16941898d3b1b0627e41f183e90cf60c0c6c787010d320d1c1a4830f08fa010c05e866505910dee4fc861d07c90ab649d849913e903964fc80e513fe1bcc4fd826713ea2ba412e41bd940a086c01f81bd0a6d03964fc89ff0de6104408989fb01ca1f8c3f3875f0eca0e12072c9fb0bd231a460388bb04ca314c6308c77191a002c36489f913fe14b420285e11a66044c2088c19184627dc5cc82130b920b4c62e87af05ea0ccc36d8daf0c3a1f440ab8e0301ca10444fb89ff13f214b420289fb0de618743e88e0308a21d946d78a051a6617842f48c69180e22ec1328c5318c231dc646800b0d9230646118b99042617241698c5d0f5e0bd419986db08b2360c4e88e47086e32541f286fb13ea2e1437683111a7e0f8c6aa8d29062634ec25e8e230a7a223c4e789cb1306127410583ed0db235b443d827d1bde15c47098e1506f62474156841f0fe503965038df1088e0fac25a80e5127612f44fa40e59c46262c72380e51ada11fc3908d3f0dda325437d44bd8eca28141e5853b097a1f243f944d391520972202c41114ee18742364385900e0e144128a991042134c20d86a708090e164fc83850a36207c41188710d2e13742ec835a8a7724ec1e58a0c8a5f1f8c0bf446d867211b2296c9ff13a2282a294c0bf098113a64f784e90cbd11b618f846c8a4b06843d9450b8982368212ccc5d0f5d044e089850b1416096450383ea8a1727444ff43798e7e290a10ccdf1140e1bbc6c88218822728144fc83791416044c4fd89f513fe1bcc574825c86f327444ff40e5940e0c7c221849106f2039226bca07063e295210cc95104310e161c2850a87c731a41f1449d93f2137c0ab86530c75100628b869e862327dc5cc83108227044c4ff421992ee22f2089c9f902261d9420041138142281c0898037063e27ec568821b0052086425a8229135a0bdc01f82470b321ffc26f89f68803245424e82bf022600a44d6840113ed12760898029135a097c4fb840193f21bcc4fd861d14861004419851a8227044c201800688771c246bb867d1b222422202c4dd1381044e089843a87ff0f6426b43f7893a24dc69443cd8a1e1b7c4dd41138226001a152c4491326293a10cc6f3070905fe4fc89f709be21d427e877b0a26260a089c113127627d2089c9150142281c19283dd13f6281429083ff07ee27e4202820f07960f343b282db0fe610bc18487c106d627dc26f89ff13ee27e44fd861d0df20864089817f0a1a049c15245218892264c52940a18142096420180068a2b1c4c0f780688a0714742bd449390ea124a25ec3e1097913f637c86170ebe260c48144f98dc2107a25ec03f0a6d10064fc86f910ea137c3ad4259897a028448a850304b2140c25e80a1122a27ec4cf89ff0796100212cca09080a27ec4fc89ff09f216c412c84a90a6227da200c405080213e44fc86f305b610bc4fb84df09fa141408e809d0f7d142e28d84d28a13143441f45058a5e046c30644f993f21bcc11482db085e27dc26f84f90a3a152c2bd44f993f2137c3b184f88a07028449d89f489fb27e430e896289f322543af851289db0f643a984d507bd139e3768d3e89af135c3dc44e1836a03521c2c5d30d4a0e12254c4a913f1134e1ec87cb09ae1ffa0e1c1c30af50bc64fc86f30c36136417844c98ebe1fa225fca990d3d028e4a880a2897b10ec05044b38f3e198a258c66f0ab912a63af84a903c510c60db8430877706141dd44ad830e0eea254c4dd0de60bc224cc2250ee512563cf86808637177c41c400986360022063ca09109a031a212c49d084910c64ff86f30afd109633a8a1a87d3347c56580ad1a8e3524328867a87670d1c1f4436d948207c2050c0a113fe251c01489ad06da2b14447889113ee148c37a898310ea15ec26d84f50a3e27ea1c2c69f15321de21c1c7af0df50dbe5d6899517550db63b280a085bf19343278a16852334a41f640ed93ee148c43a80ed02d5095e1c283830cbd065653c8430814327fc1d98a05135a00dc01480a113f627dc28f8099013a1bd429188750af6136c27a8195045217fc355882e832b1da456883f1158a1394102873503dd02860508a05076624540ca80b50929065660388bb04ca002c5cc82130cda00a44d689ff122a28141d982f705be06544098acf18c617b401b840d1a6627dc37a80a1007e0dbc4e88e471b5e272c4e78d1f0bce388c6348c770c7a) (ReplayFast.packedGroup 6 0x27fc56280ab07d6281c4488029034e27dc4c186f5173236bc4428d1f068a262c19c813508b210dc2248e471c4602f43a8811393f617a46348c07117609946298c6118ee323440982130cda2b3c62e87af05ea195400586c9068634cc69f86d318e637bc5038d83135a325412e820b0df6279c5c281b71a4e0c4c69d81130cf60f8c163894302ba05445d68bab1226265407f8725035e1802055c007135a27fc1a280a70052262c1f88ac5067204d46998d831c4602f42f08219110a36bc502845913f617a46348c07117609946298c6118ee323400586c9086e02ac2068e471026091411f82430e6a113417289f71732027418486f50426325412e820b0cda2b544fa81b7159e0ccc0f78c5d0db6048402c87af02921bec0a8816f02fa1b9437682c7037908660038a0707d506f66b683e3052104d605389ad000e0fc44ff8ac51412221450383ea82331dc41f340ef818a16fc24a40ed928e1d9456240cd94122214063400793f6001c4ff89f515d227d44fb86f504b9001e00381bc8173150412e40398562224427a89f70dea03b2003ca05026a27ec1be80bd135a27fc1a280a7000e02e406689f70432380c4098c071732084c3368acf0dea10341fe8119055a26b44ff80a7017a0d1400380b9019a11644fb86f513160df4502836b07fa10344098c071732084c3368acf0432380c08c80390672069c44880ef0cbd00e65628daf1c46097401c413584521d945684119933e17a450280cd13160dac2538309085e31a460388bb04ca318c63b863d001617b468f83431c8e1bd422c8daf1a66388c08c85410a9a13d45628039036e06cc0da88410be6325462983b5142a228c62e81351bde1eb43f18829144e06c43d94135863e295a01cc03f05ee091c5688227044231a460388bb04ca318c63b863d001617b468f83431c8e34cc09a843500a218542ff83530072314c0228d6d15a631744f787af1bde0bd432a83a1105220ac51387830a650e864778c950df50dae22c809d0ed20dac0db818886fb26b44ff8345014e001c4c580bd017203344fb86f508b228144a38ac50672069c448865f13f6260c0778189036e11641b542ad836e082a077ca05007e0bdc16e84d3041606dc15680ee86d7026401f82ad0bfe1cd40f742ad824201640a042198dea11644d68a050a722214568803f05ee08a4110824713162b1412b89fb0432097410581b7026a17fc0f78045086904d6090805911d903367118a090a72221401f826313162b1401f8a0505ee091c568822104c627ec50289f70dea00fc5048885018e347c6d78d3318d217a406682190e9a04d4723803f141222142618e01031207bc0db8121055a23b40318c531bde01642d789b71512229209ac4a7085e2a14250848b0f3e07c4552874b06ae119408b81a105621fb40f1816b07d204d43f741d5807e0bdc30a40b993fe27dc05e80b9140a0d14503831f000e262c529840d07fa0bdc503831f0dea27ec210832106fa0bdc01f8a07087e0c7c04e8541094e0b74184836b03aa06cc09080ee86fb0ab4105825d03de06dc16e80ef88ce10d205cc9ad13fe27dc37a80bd13f6281c0038a0906fa02e405e89f71412001c05389ad13fe281450380ee86fb00fc5028ad105ee08a410d8221048e09dc10c82ad0bfe07bc2538a8508321054022820b04ba06dc21a42ad807e048451981b70415086613b86f50e9a0274253842f150a07c41ab8457130615cc29240ef8eca1bd43a682190eca07ec08b811908ae212c16d80ef0bfd086610c86f50e9a02742a684a7093e10bc56283a10f1a15cc3db4219843210bc16d84a7044203bc0f742198eca1bd43a684ed06ae1abc4d389b104161b64370841f144e1edc0d0898c81df19e40c44007814e388c1a289ff017a204c6348c071176099400580070052028420785e7140e34cc18f89fb18a612d42f48c610d9231dc6468daf01de347c1a1837d135a27fc0538029017a001c2078345014227ec50280ef15a208a401f82f7048e27dc0668d1f0bd231a460388bb04ca314c6308c77191a204c5cc82130cda2b3c62e87af05ea195400586c9068634cc69f86d313a2135c6b6847f1c8e281c1078daf063e179c20683fd1c46113c29080e3055a2e144a186750cee349c69d85a505f208646bb83a301590df64fa83c50dbe143c50086a5121e19b4452837d159e1b6c62e87af05ea195469f8d550626274472384d71ada0be410c8d77159634ec6938c950df50e8e202867a819b26d43a280cc855b27dc43a85230dea27ec36f850f084e085c2aa83a281df03bc4fa80bd014e001c207802913ee21d429189ad13fe1bd45cc85e11a660d1405089fb0bd231a460388bb04ca314c6308c77191a002c364881301de2e14500866d159e31743d782f506661b6c50282ad09ae35b423f8e47140e083c3b28daf063e179c20683fd1c46113c29080e30a12250c33a86770dda34fc6aa82f9074208646bb8acb1a7634a464a83e28743115c27642ad93a227fa077c0a7017a001c2078765068a02844fd89ad13fe281c18f802910c60f1436f850f0d4a1a9c2bc890f0ffe0e8423184b701de2ba42b140a7877a029c1568a04878b0f344fd40a793f627fc05e8411140e24ec4fa80bd078a0fb41a2840707f2292c0538a05041e14ec1848175142a06cc159803e88231d942018a09135a))))) (q (q (q (ReplayFast.packedGroup 6 0x5560aa81588517280c038828a82b305642af431b863628220f2c7bb07be0f22088c11d063204440f8414383ca050a269c9f5036e00fc30f44d18bd22862266cd3b083b2b2c20e8d488997135415e808e88e70e7447c89f085c710bc17143f593ee21d40ae43d388b20f4a0ffc96b12e628244fc81ff07e906f622c8472833f317436285ed056a0e3c0de8c7f19021af40cf87ae8993281c442890a84471d34357822314c112fe30989fe807300e450444bd92d6139449e425993f6314c12c44bb933e1aa442889190c8512de28d87ca896b027450282dd05e6263a259c7c70ff912ae50385c1129206fa17aca0b08860c7c17a42618956134413040a39bde36443808405014512c66bb840b9b221c044a88709081619f220ecacb083a1f3c6a34483857236821f9c76f0905065650581950a010df64fc84df12ea0fca1b5c4c709be217a07ec0fd02de051209dc0e701920dbc4fb412b827604ac04742e985d230b413288bb180e293461742d193ea01041684331940e2314262899f13f506be10d81ae83230cc40c842b185620df2198c33106d50f8e19883e2895b134c4ff43ff818a0ffa077c0e901dd127627e89f6831312cc4fd4147813a0622058c0b1028d062e0ad818a83ab07544fa415d82ba27da236c32f08d90f961f289fe808f0f840234305860a138221ac43513e912562568a0a87770eec50544218a12280a118c4211415023e04789f6809308c4024448b8fce147a031c0630999060e00e801903051226011801f0305049e08e81270d9e1972233cd1f0f191196305855688c700fc3954081810202141c5445f940e37c42db43f5935a25ac504845f07e900b60db86df005911861668596847f252411f41d783ae275206cc9f709b2153427d40d793a227fa04ac0d915be035c1ce4089812a02241c8445394060bcc0368286828f25ac0a3418187c2060205cc0b913fd10fe101838c856f29240b1428b856e0a2a0f0c96f03c1109e05e89fe88231f6c3a5440b9c36382c4828347080b0ae46d24291852227ea1fec9f7130623021f6c4491322293a1f4c8451092285a1f3c2030e8a0a9a149c2931b2d07d60eb81f487c70dac37d43cd9b4611f21e2c0731106180a015c02b03cd079631381e4862f0c5c50343bd8b5628221d5c395053627e408784c8874f301c51e43a382621f840f842f585ea282a140c281050a032a026c055009a0aa21d0c6b513f2306c61181a4871f317463c863c86fb13940b54373900a281a1b5ca010d6a308c5678c5f0b8615744fd43698b8a0bf21b3c4bb12aa18b210bc9f70b1a085a0b8c9f7094205c426a8318835b06b470943459b061d5217ec48908d602f400442b386720c7c0b6406385fa220201ac2b300c600d21a1ca0503de0bcc22642ad855a2812183c74510ea1eca10cc219140d0bd622d840a85cf26e41b442c188fe1baa0d7c30b035d062e0c584bf0eed0ab60f7844c8523141c2d6425d8fb61a72126cbad0b3a2eaa10cc99f0431091606285bb0965090e28785ac847f281c250860711fe114a10cca0712aa26820e4c319023a05c2047c583153a15f2043c08f010d071e1d583a71429021e043838c837b0d0c0e441af83de0bdc17341a786b62ada0d2c813159d05f648b8e12823321943ab887881bf281423b807f067a046202dc0df00b505c647d88fd158d057637a830682a3282422c8366826b0934709411983de0e9208bc7c70fe904566298c5d096227ea05ec91513a2282a055cd330db61b546a38d49137e34fc3e786550d62028664482f4808f0fc41f58047158900a656681e0800f001c48a8028807319145528464805327fc4e88a0a800f00a41a28007007202843f389ad13fe0464272820507d6281c0558a05045215240f787690e6902ae1b989f4814f26d40e340a18142281c1f54039814e001c4ff8029015602f450389ad07e22b143f387e30071044e11f8243089902f600383ea816f195423040ab800e0d140508a0707d500a6053800713fe00a405580b713ee1bd44fd81a504520fac50382bf13ea0dcc26940b7817a02ac2078a09014e001c1f889ad13fe2b144428a0707d502ae05380ab0eca347c6348c071176099400589fb0bd21b246298c6118ee32341a189ff068a001c1f88029034a1dc41f58a07131637bc1f78a051a66388c05e88131732044c109840d0cda2b3c62e8c730f5e0bd432a8d3f0da605443b28d1f13f617a46348c07117609946298c6118ee32344098b99042619b45678c5d0f5e0bd432a800b0d920d0c69f86d318e627dc37a8a07133e37bc0d28a23045202dc0fd8117022a1d4409a8a07133e22143a588ff0f3e0b0450e8864826b380c09a84d313e9054615884f503c61d0c1b9814d0b9e27d47018549013204d2089c9f70dea27ec0d287711c462824700898b0986391c0a88117022505464fb89fb0e9a17a462987651a3e36bc6348457114616ba09ac4591c8e1d9468f8a231b5e2814114854905b62b6404d8189192a0c2439a843703c206dc4f3812100b2244c189817102de1b941da8d6d0e41044e158814d03c502ae4d689ff014e00a400380ab07d6281c6d783f1158a22444428a2d1a3e0d144c58339026a116421b844913f6069c7238e23017a27dc5cc86f513060544283850f05621fb40b587ef071e044c06282d082a3029c4d6800707e2) (q (ReplayFast.packedGroup 6 0x86c17b8229044a08842ff81ef05aa281c4ff85ee8bef11244c885008beb27ec1f981e30b72198a2f7c96b110a2b144a280470c6e273c21789fb08ba01a4222807313ee033c32d846304550b564ff82f7016a08840f785ef05aa274450f45ef817a18da2f1ca0303d6110c22945db90262b3a2ecc813157917561768abc8ba737bc3428da70e0e0d1c482847d0595174650982e710c1173e63980a08b93012c5794127824e2b3c16989b308e116fe2d68c2305a60c44603847082b305642df82130b4d16fe0ac8c9518a60b1e36282c68b6716842d385ed0a5e16ca18ac5ad06290be66ab82f88607355c18143139aae0c4a2decd550605045637681148b771bb46a045b78caa0452174c2e918c116ae1748c6280170ba4005426584ca31822d3c26518c51686132800a8b3b250c3374589928619d227bc94318bd1376500866c8427280435a4127842619b208dc11b024d005600a859c843b0874505411f823e2812121c24313f5134e2c48a02892f13dc50440dd846603721bac37514150ffe4a384dc87431b7c2694329817e0ffa0d5c9d11415048e52f89f68167169c09140b1816602c20acca0513ee05642db83291a3e16842d583a1035618240e986dd0df20bdc05e8a0b092e152c4b985bb017a221a2ddc7dd140e0b7405a8a1e8b43280464a86b504ca16841a88ad50a5e314c63045ab9732084a0accb99042627dc04e8159074206ac36e854282b32e6410986b504ca32542d58c6306a22b54629838e823b04740ac45b793a227fa163c5ed058d16d639f85028b672b541a842c7858e0d422d7c9730a790ca6194826514021ad2296c52d13f116b610986b4865332542d683288a5f31a42f4852e8b5b002c2f68c5318c116ae0058c630bd916964ff85a38dea02e22d0cc6900161b242f685e918aa31821a9c22706a50df64fc861706f91676396873486fb27e437c837c806f172c01b45979a6634ec2934591975a167c5d5435385e6088401f835288bf37c437789510faa117a2bac5750ae61eca2c7ca05043e1d8416744a993f225d42544463836e03fc3148462885710ac4fc458d930e210a2c4c99f1535160e0f687270931126e6c1849a86370c6c50544f788b213da241cd6f14061a14241456f93f6231446840f381e61eca2b6c9fb0a1a2a5a29dc6f50e99060e6168c2f0306102432b881313f1149e4618aca8a4327ec32d86030dc2149a287c34708bd005e36f850f1421004e00b800f0026282c271853a85230a4427a40ad959602b4515867a8a270af418c4429910a155a167c2330e2607bc0368068841b23ec10642cd93220652165cdef1bea02f453841db859e0b2c0ba41d9844a11dc1ea41d18efa1e243db41cf859a26a432f412383b207440e781db0f42048a1b0cd97109e36621aec53914110ade15b816086370cbc270431193f230642fd855c858f0e3c56a425986ba0d84554424f8a422822116cabf13f1087639783a8832721fc33a412d94160cd4096411f85e60ab208ac6d30dae28ac69f4085914227da033c76d085100364fd8b99042606ac08a82c713fe08746038513170a0c442e48c19001a019c0248a0480cf00345cc82130356021405d801500ce08b450240679732084c0d58115043a00345028479057d003648a8b99042606ac08a821d001a027450282f705ba089c033400d9732084c0d58115058e25cc4fb84df180e00344ff8085043a144c5c283110b9230644a186f904b2061c0c98a05016a0b6c2ad842f0002075c2bd87eb03ee147434a824f12e61dc449a874f0636047c503424f849e1fca12ccb99042606ac64a82590df5144e4fb86f901711366629838e885725d43e84429885e158a176ca010b9103be36f850f133e03ba127c1a90f6505e630b8512810b003c00b80ba80cf088405d4061859a05e2006c00d022a28040d5400d80ce00340308011085608742ad40838e3a1362033c56f00ce28040d58115017627fc163833b010a0cd41958a09140e18744f682ed140a0fc4568821c80cf020c4fd824f00ce27da127c201022a0b1c5cc8212810728040d5821d0229019e4ff842b0eca00fc2b68335141225b41958a070106000400a82290ade10a40308c070c3a16c437c8983140206ac08a8a0505b60aac17b842f07ca093c5cc8b8509ca137c54f89430af62eac1b787490412019a2b7c07f0ada15bc006807f085601842ad456f940206ac10e81148adb02ec50081aa8ac7281438982da817702ec39782588abb308c567450393ee260c28181e28ab728142ff855985ee0ab22a3cc9515a9136626c8a068a8b0ce422683d112e62b1208ac115192a1bea1bac47706e905ee0368624827f1cac09f817b099d096e12d824a87b7266c50340dd85ee0f6a01dc1b301ba00ea01ac61500a200d22a1c9ff0df2125a29dca0b08ee1cbc1ba453793fe1bd410541519412103c0a8452f98ee3232296c97309ad14964f18aca8a43128401c41c9839227da0dec1bd1415147e50584590cbd146e3b284ec8a1303fc39541f386ea282a0cec1f311e218141f8872a82f3043c0ce817889fb274450540f381e61ef227dc6f50a46200a270ca0b08b6197a26ec3f1007e092226cc6051546183a0a6c6210299135e4b389f881b7110c1e9407181b601c406543c9860200fc278436d86160b92148c9fb0dba0a420acc15706d9) (ReplayFast.packedGroup 6 0x282406d808d09be01a41678def141228140bd8e230426306c61185db1b0634cc68f85e913a2084c2d38a03057228146d78e03141227d41808d6f0b42391c0ca823118a6110421e83370ed22b6462e863706a60c2418681b304e20ed456140db81b6280a1a1ca05066a0cdc30b42cf941228144fa8a0306022744167865f066a0cdc3b4855b0c6e0a8c14e42cf88b228220bdc40301830cbc0c8408d92ca280a034c08d141214e41a182cf011a131c50289f502f601a44e88a1e80d327d4502899f141208641b9833906760cf427181ef00d205b41e883c101fe0b7406180c10e550dce299837486870d0c26a89f6868727dc4fa808d059e08bc504853b0dea0d0c20a896b0eca088a1a1c6c314110b3e1678a04838f1b744aa85c1038d0b3e1b989f514060b3c4e88374859f0cec19e82cf06850dce0468a0913ee136c26a853b0dea1284129408d940a023418f89d104610ace2b38bac811b02344e88459046217dc19c82b302da16e44fb82ff87e6180a159c9f5011a27441188769066e280c17987bf0c6e0a8c14e85fe811b116404689d113dd02364e8808c838f26140df83a28323049426e417b846a00ca046c23113ea1da419b812d02f60234118833913ea1da40ca84590bee0acc17f80ff13ee00fc089872b036e14da0bdca0305e605ea01dc03b13e9023611889f50ed20cdc096861b128e08c419c8765037a2b147118195025a391c22c85f70c2a380c19c833713ea1da41b982b3011a26b44fa82f3088210f414280d106860b84184830d02ea10d4089823b00fa071c50a408d9ada18d460d82ff01fe17a46f789f71732159c5d68b850426308c4098acf0b4e301c1768ac1144a16842f685c301420ccc6d789f50ed20cdc08984a704ce2b64046803f06120c346998c690bc21cac62986db032217940da81b308fe139c69483b50689186e50182f302f70d0c170855b047a01b40bd8297051900ee204803b0769071e0e3842280eb131c4d6863500e9142e1a38905061e019423e88150a15185e03782ac8c2b08c44f781bd032a0ce4503844913c223341b945fb866e01bc56c45418bf615044fb45fb8bf61b7c105461189c61c4c0194253941225ac442814d0072094c03b45d1809e06ea173c0ad1aed0b1661185da84d326d4357415b94121d144b5864502b60b1211fca07110a08fa129ca09018e1e7c3a5851d13ed05560aa813103e1076e50182ef03b500f65038a0308860fac0f582ef070e014c10d82e704d2174401e82528c1f2b2c18140b78f4a02da306c2210e8d00c617781eb00a60e1c01888d704a1182e30989d10aad165645285948aaf08a405a855680a707ac22180528c13280c180806d050d181669382d28c07136c0d341db940607ac221838700a6076a2fec3f3034d17ee4fb86f48bdf35bc0dd8d2705a613341b34249807e0bdc50f834d07d602d4124454f88b20c7c21b42d38b760b4a258c7090a9d105e6298abc86cf280c6b784b0865b17041b340b78f56352469980b6862f0cb418b4389941611641978436870f280c0f58443051d0a1e50181eb08860a1a14fc387071201d2115c9fb133e08ac14f84170cb516fe1f082ef0d65021637c80848b2b17a450d446f88ee11ba2a7c90906d112be504831f095d15164e88a0b08b22712299c9d113fd142669485c6872328241c68a790721140637a89888703162455e893307010b3622482cc823b27dc26f811d010913ae709891d1c2913761f081d88997360c02144bf844a0f2215bc3b9056e0c4a188c19f0622301a222cc190b7d0d3e176834e85a70e4c17c82b7945634ea15ac58914350a4e01b8aac839b1174154419f89ba2b3c16989b305d90596449806e80b71ca402d81e6811b224c0374075856e27e2037c06f180e22ec01f89ff05aa282422d8e030bfe02d411081ef00ea0894711821b1a6608a417b89fb18a6056413289d1139e272c55384451c8e27bc32f8daf0c6e281c6f78339085e059415a8d6d097e360c03d89f71732049c1c78c5d011a08844ff89f702ca0bdc0f78637085e0b54504845b016a11144fd86f50be6145c36784cb09d502364f1837f0db611fc14985af0a8a211c26f883d1a3e0fc449f8533040606a412382a7192a023456a81f70bd2067c4f9854f0ae2073469d8b851a4e16744f24293940e0dfc629812718ba22ec132838f1bde282422d8e031c4627e460d810b102611c464a804f15aa06ec27383930ae2363c69d87011a4e254468f80650a7a0dcc48289ad11ea0d1c1c682931b4906ee0dd89fa899716542c044bf82ca0b54504845b016a27fc4e889ef140e0fcc17b822103de18dc217865f067211142ff81fb13ee01a437a807301d6148c4fb89fb0af6136c0f185b913d6196c34440eb8d9e03ac4c142b5844207bc05a86690bfd06ee4f285e882cb08840f780b50bfe19a4501401d9b06007401182c315a627a415a87f70e4105864fc816102ca06ec0edc1db0e51105e0db850880df105c4fd82f7044207bc11289ff05aa282422d80b50cbe0ce44f78a070c6e10bc4e58229097e155c4a4896112e2140422485ff0956112450385c10c0e1b741d1855f00de072c31289f70902132a2abc9ef0cbe281c19c855685ab27fc17b822905aa27e410d8893044207bc31b842f0c3a25ac05a845d088a27dc26f86f902361d6a16ac893016a))) (q (ReplayFast.packedGroup 6 0xe0c6348e47007e11646c183eb095e153c1ac832101ae017c52480fb03de15640fd85c90c6e08ec3ee81b3061a0c244d6842313a5035e01c8813170a084c60d8c23159e169c2f484d90a8e139c1c989f502b204541dc8d8f0e02314c64a8a05141205ec71182f7007e36bc26380f51b4a0d1c1a4830f08fa36846c58d77159634ec69480d71432301c55e86dd0b9a0acc29b41959bde25440808acb01ee34ea0c4ca031ade0ae42488def018e31a41c184e7022a11fc37589510312347c2f083931b1e36941a3830f120a11f4032849b113e2b2c09d8d3b0b9a0fda0c8c2911215031e50282f7018d062650182b91ade084c6118acf18ba360c63483831a4e181469d8d8f0292369424d83b282a3267c37a8e131c2a05f444f891d0be61e0c03888350d9e1a3207bcd2914322af42388c070522071a016c813170a084c6118acf0b4e17a426c854713ea05646298c5d070604542738c69133e391c504817b1c4611646c18e031a3e349c15b8d3b029200b41818d6d1b1e124438089c91bde0d1c4a88905061e019423e8e131c2a205444f84cb075e001441683a6805b204c1098c23159e314c62e83831a3e349c69d85a709b2151c4fa8159022a139c15b8c691c8e28240bd8e2305ee18146c787011aee27246c5834706920c3c080847d1bde368419080f7005a012c07d40f79a3e314c7238a0902f6388c4fa803f08b2204c5c283eb095e153c12c80f51b4a0d1c1a4830f08fa36846c58d771596107407b815a82932e144fa8acb083a351c6a48abd04de1f3c096c1f70b9904067018d771392362c28540f7957a24cc2e640f5933e204426087290dc62102071c4fb096d035e4fa8c95170a306c1768a0514322af46348187030a065c05a83430ab604040fa8b990fd600da063c187030a02d41a1886b0ab501fe0a882aa80e31a9c200406d80e227d2034c073074100e6034896b13ee136c26a888513ea01b450282f713a2053401c8a0504ce1bd40a689d112d6136c26a803f110a267c0bd845901ee01ac4f784e503c614ec562871f0e8212844a2893f0422289c0ce856b036e082c2b989cf082100e603b845d03e601fc090801300b200e430586dd028e0b7201cc14d12d6136c26a89f5007e22144cf80c7151625ac37a89cf09aa22142a5851d0a6e16040db86e10e56052402381770f4a1ea4071824f007223f441a40c789ca078c562874111da031c127407f951625ac37a89cf110a135426d814d00ee281417b82d50c2e0b74000833b00fe02740a381e307fe1b64370851d158a16043d4824f0072164c23440c7836e17ca03bc0c70f3e1bd429d874b049e147403b406b940a17ec118406980da27dc26d806909160bfc4e884f5040a16e421689eb021e13541cb84db09ea0fcc54589f51412281417b899f08b227bc09681af03de156c2a4863705460a8431280730cb61a9c3cf81b10e4a1ce43de863f135a247c1c64069940a28244fa82f700d20d0c06b823080d327dc26d89f500d201b450480f709ea28141338d3308b2360c2f482131732137c60d8c230bb6169c26a803f05ee36bc4cf81591a3e31a429789d113de04b4118833715b21da42ad802d18a601ac62e8c73014202ac4f9815b077203d436e85c10956062207aca0908b227bc6f786eb12a22e141098c1b1846176c62e8c731026301c1768abd038a349c69d8e4702f6388c7018acb0ae216f444f8d8f027627242f28347192a03d20c0c8a5003e056e6a389e304721434353822a805b267c2608aa10ea22104039802c81ef07ec298898b025a08c419b855a81eb301c7238b85155a35e46c58da108fa0c8c1cd82cb14e20c7c5108df71ada314c13f40e392be24fc10640df9bde38042b889511a8e352403c827515b901b603684d513ed023628089f680df1224002406d93ea01a4409808d140635bc0ac8d1f042628146d78195192a03d46c182b913ee11742fb896b09be306c6118acf0b4e01b406f8e2301c601bc3058105180e37bc1768c5315820e3c0278ad5037616dc302847f1b1e1bbc6d28951068e01e44e88e4681c727d40348a03011a03d40ca845d140a17dc06f89f712ca137c0368813183625ac1808b991a66360c64a8daf110a00fc0ac8d1f09e20b9418689d11bde388c5c2821318462b3c2d38a03057235bc4fa8e4704aa314c220843d071e2b542db89f308fe1bac4a88079068e36946c780b70726181456282731292038c60383e281bf281401f8301024a0f8424c8225097e060418281ed01be0b9404f84c9032210e4186818f07f2123a036c96b13a201b207ac9f713a2391c4fa8069140602340ca823715160c0401f896b04a603d47118d33170a084c40984df1836308c56785a71c0232546d78885098635bc0ac8d1f150203342eb836f143e2e646298def0b9a0e3c62e804f15aa06ec0558d270c0a11fc69d83670bde2b2c2e58d49180e1e94309842881eb2814442803f0602126411284bf030207b40ee80df0c2e073c1f680f502b603fc07b84c50b3224bc3d34253940a1eac381821b008e096a11bc30106862744270419593ee023429d86f5094225ac26d825313a201b65018a0513ea0c040ca8257025a147c220843d066e0ddc56c87690ab608a41a98637053a01b402381b306120c3414b8a150dca0a3411b842281b700fc18081eb0792298c517408d93ee) (q (ReplayFast.packedGroup 6 0x14e468f85b71a6627cc71189f5140a061406b81ef05aa0bdc26a8daf12d622142618d83012e35b406381dd079238041ff8def158a1e943d48d490772274472385711a76349c006882d049d025e6c1899f042600e40218c5304ca325440989f709be306c6118acf058e0e3c56a802d0a72347c2db8e2313ea06145cc8a0501ae07bc16a84d514a225ac6998885098611fc4e88e470492025c3d2892b016e352447f8d8f0e02028c36e85c1026208fa051cdef1b5e25445c2821318a6099464a8c23159e0b1c1c78ad50b6e11fc6c189f313ea281417b8c07001a349c69d8acb01be35dc1a181f50ba607dc14940978a72267c4fa82f7007e011c568824b03da09dc10881f10a1a08ac353404f9a3e280c6b78d2703ba0f2423f86051a760ffc1288587158a027c3d28d49159627446bb8e47014601d450282f706861834527804f053d022613187c905f501de286852080e3083c52b836313a605d40d9814a80c3003436e8536809f10f40dc404393ea010c5018a051b5e35bc016814d0bd231a44b58d33110a204c5c2821302b232544fb84d509b6137c37a853b00ee306c0bd8b991846032c711853918a62b3c560804f157a347c13284d900ba0e0c0558a191a4e181423f85c70a4e35dc6c884050e020d1c1a4806113a209a472388a3155a120c23e832310f60b2a030c17b1c46280c24d847d06462744723805f90f60b2a021cdaf140a00b44e88e47029a17a4634896b1a6622144098b85042627d40ac803f05ee27dc26a84db09be0bfc03b8c1b1b0632545cc817b08b2308c0658e230a72314c5678ac1009e2af468f826509b201741c180ab1432349c4f984cd0b8e0adc1818d8f0e0227241a3834900be1da40a38437036e1b746038037008611f419182cb07d60d8c395405f951625ac37a89cf007e22142a48047158a2514067822b0e9601cc2b983a1041501762d384d90a8d016e50c804b83ee1622016c9f500be280c5048039018e00e44098b85042627dc26f8c1b18462b3c2d38a0500be2824629838f0a8e31744fa8a03192a05ec711803f02b22a2c26a82f31ade00b46d78e03098e31a41c185e90dea045423f8b9901962af450c8d2900b60b4c04e804b0ed2051c52289cb139e27440db86dd00da391c60380610bc201744e88a0910f6280a02ecdef01ea0d9c56585970576103c0fe8bab03de03ec05280e100ba0dac04481e680c3306c6b78a031c062e144fa8d1f0b8e149c6bb8d91080a1c041a38349061e11f42418037147a34cc09d80db113e37bc205405b9026084c60d8c23159e28145048c5318ba0e0c2f48a191a5235bc4fa8159022a11fc37a817b1c46280c03a803f05e636bc701818d0f7e209c31b8d330442139c4e88e4701ee178411d839300b61bd4501807505e60c7c1c385e308861244227809701f621a422a806102ea059c4d680e280b737bc2cb83671c263854204889f111a0eb400c817300e2016c087803b081a02bc0b140f79ade27d40ac8b850426308c5678c5d0706045423f85e918d2388c5018e031a3e349c3028d3b029235dc6c884050e020d1c1a480f705320e1a07bcdef08160c3c7098e15102a227c23e888d0276120c45285cd084903d67098e1502fa227c48e8834819711c42e68c07175a1b742b3853680eb0fbc182405f954e00e401689f71412017c0858a0513ea00fc17b817b016a035c1a1809d05fe273444885b909aa267c4fa819713a21bd421686930d12051c03a8a4f148a196c4e781b70db214f4039850d04b2032c0f8859f037e12ec36040d7940a02d41d2405f805a2a9c4fb84d509b62a2c26f82ff040a16e44e688130426306c6118acf0bd2169c26c8547091613d45028a0902f6388c4fa815913a2391c63483f30bce267c6d78e0304ce34cc6298b99192a31744e589cf07060544273811500be28145048459063e153c1ac8321075607bc15084a680bf37bc0b68d1f1a4e34ec0a48033056e0c0c6b6840b1af200dc60386dd0956055201bcc1b170a0bb427f8abd126604ec53d403388fe18143778951087500b64fa8a051732099c6998039192a28240bd8e2302b22e14109881313ee137c60d8c23159e169c26a84591b0636bc70185e909b2151c4e88e4718a631740c489f50072282455389f709b628140bd89d118a6391c409821309be306c6118acf0b4e13642a386f505ee2e641338d33192a388c01f81591516135422c8d831b5e131c4cf802d0332061c0c28197016a0d0c2ad807500660e94435832103ea00543f2809d028e35b46f781ed036e1b74603800d022a11fc01b8d1f128e1f7412085070a3a08ac39581190aed00de5c289f51a4e181469d8d8f0e0225440808acb015a351c6a480370f9e07da016c99f1026084c4fb84df1836308c56789f50072282426d8a0502f627446298c5d1c8e273c4e585a70bd213642a38b9904ce34cc64a8e2302b22a2c26a84591b5e380c634838309ce045401685e10772017c6b684911bde054407b834480bf00e4409821313ee137c60d8c23159e169c2f484d90a8e28144fa82671a66325450484db02f627446298c5d0706139c0ac81151b5e13545cc802d0bc20ee4634899f1c8e388c6c183931b1e1c040ca8039140a36bc4fb84d509be306c4fa8c9504ce34cc17b8b99154e136c504817b13a200b42f088130426308c5678c5318ba) (ReplayFast.packedGroup 6 0x13ba00dc4a7085e033c33180690455001e4e88a0b1412116400d8a07000e128c2484007800e168c4fb40079ada280c504801b140e281419089d114160c7c22c84af0426325400386dd1c8e388c6c189f5170a051c17b81591b5e27dc5cc84a30a9227bc16e84a718a6089c132852f15aa007c02680bb0bb6308c18a8c1b0e6e07da026c11500e202da00fc6dd1412365c6cc829510a609144e1401b8036168c4fb401b93a2282c25189f502b2001c36e8147170a274400d8a03057235bc6d78949042632547018a090bd231a46998e471c46360c2a4887b1bde27dc5cc853718a6152c2a6826509ea14bc5628ad512e6306c61181a518ba0e0c08a807108fe363c3758da512a20d1c01c8905018a019450c8e131c2a060c1d6891f025a2af200dc6dd0486282c50484a30dba184c4fa803f140a0bdc0a38a0b08b201842a484a7085e0c3418489f70a6e152c2a689cf139613d42b489f70dba27d40a3899f0b82184c54b856d0cc6210403987f10fb6034c2b5859f00fa023c34389cd07fa1c7c485831f041e0e640f24007800e168c4fb401995d214dc4fb4007980e22ec5c2819f0b4e14bc2f48c6913a2282c48a8a0908b200646298c5d18e602842d086c9066632541c1811513ea2e642488def140e0ae46d78e031a66391c7118d83003e27d401f89d11416245400c8a0505e627dc37a8a0908b2124450380610036027404d8099028e1da40db89c505020a0c003802900b20484083891302e607e403680cb0099006e4e88a0b122a2814504845900321244503899f13ea01d401f8c071176067c2d3852f0bd231a46298c5d18e602842d086c9066632541c181151a66139c4fb8def1b5e2a9c4098e031c8e388c6c18279094e0c3418480a9036e06cc29b8841076a152c2a6818109ea0ee457085711a3e34ec2d7801b1a5102a648a8279044e27d401f845906aa10d439682851389007e6b7807108fe363c3758da512a20d1c01c8905018a019450c8e131c2a16241d6888d0fd5006e60d834e803336bc4e88a0b122a301c45d819f0b4e14bc63485e90b421b2450484591a66391c7118d83140635b407b8c071176067c2d3852f192a2b542d98a03133e2744505891500c235b46d78aa71396273c4fa8a051412380c2f48c691a66391c7118d8313ee2e6437a80a91bde006c04e81470ed21b64118800d18a60454038847f1b1e1bf44a8805b068e24140328e131c2a05f4074891d0032285c20488730a25006e4e88a05141624545538a0300c2267c0548def13ea0bdc4fb8c071176067c2d3852f192a2b542d98d6d1b5e282422c8e030bd231a46998e471c4625f416e84a7085e0c3418480fd036e06d40d985370be621041da8c530a9615344518c5d09ea1b6c3d6838308fe347c27387210e4e0f6411e801b003e040c23987bb000e10fa07eca0513a2282c48a89f505ee0b744be8aa7140601844cf80a9007e301c0cf8e0300a21fc44e88a0b122a129c2178def13ee1bd460388bb0b4e14bc56a85b31406267c6b68daf154e17a46348d331c8e388c629811b02b61d4462e837f0db61eb41c1847f1a3e139c39083d9022604fc3db80ff126205b207bca071be227bc006805d18a6139c03883330daa363c23f86fd192a25444fb8b990a1e016e5c289f51b06369434c8d971b320b0c429805b018903a67098e1502fa0dfc48e86a70a1a145c2fc88350c6502a64fa8a0b13ee1bd401f8a0908b20c7c10783eb064202a42a789ef089e0d340db81b306b21ccc131800710820e542538413040610bc18683090f76274c0ba85990845039e11080fa815327d401f82f71416282422c84af07d60c84054872b01f60d8c2e4838481c72a8425840719a66139c03840e1807e0fac0ef8aa881bf08a43b283c881bb1bd428140db8822070c2c240d798e613dc0378ac0819710bc18c40c59a5234ec29340b788fe117a057ca03007e050a055c3eb01fa280c0f583c905e607a422986a081530c8401ac9f505ee00fc1f58a3503de00d2011c71707390086011802113d1029605f80c51145028e07380e91145025e00c801b13d101de50282e10132158a038c39306f61812030c02d0355017e4e88a0a809f37bc6c182b90151010e0db819c8073391c501849b08fa0c8c02f839a805b27d4502802d04360afa016c9f709be2a2c26d84d51b5e281401c8043030a061c016896b13ea131c01f80d705aa02740f78b9905b6018402783e10c22025c1f689f5007e32544b5858300e2273c2fe85b906ae028c3b284ed00ee1e9a051c0dd125a0f6a038c9f50b0604941f083d5080e0fe40bd8e0107da00fc4428d830612075c051894713a2293c03881c70d862a3419840a393ea160c5c2821318a609944098c1b18462b3c1c78ad5058e045469984e7007e22142618d1f0932037469381dd1bde08440c88d3b056e35b42608c0705f21bac6c789511b4a1c241a389051c16386c4e88e4705fa16a470b8e071bea11f46d08d8b1aee2b2c20e88a30276162a04bca0303ba16fc30680891551013e01c8043192a084c6298265102627dc26f8c1b18462b3c1c78ad5058e131c4fa80d7013a06140168061022a281416a82db03de0bdc6d7896b1a6622147118539009e27dc01684db012e17f40a64097933e084c01c804318a6099464a881313ee137c60d8c23159e0b1c1c78ad5005a)))) (q (q (ReplayFast.packedGroup 6 0x9e436e8146803b282400e89f513ee168a00ec9d1002a280c0238006802b274450584a30a82006c30986dd13ea0074503801512d610a411484f305ba051a00ac01d140e267c00d89490b8227d430986dd13a2282c003845d1412281417b806b068602d40c282ad05ba004400a87e5013a07b448581910c0224d413088ca803b27d400d861313a2282c003845d003a25ac50289ef0aae0614014401d93ea2744505800708ba282450282f713de0c840c28616803727dc2d189f70036281c02585391a3e27445058daf122a301c45d8813192a34cc7238e2313ea2e140ac819f1732169c02180210036281c0258a0513ea0bdc4e88a0b122a01844fb814d003a02744c184a705ba1d0421783d6803b010c025896b0036281c066814d13ee1bd42f4899f1c02274450589150a7227d45cc803f00c22e1468f84c3110a36bc55389cb139e301c64a8537036e1b6400e88bb033e169c629838e803b2b5402c819d003a35b440487fb0a6212f427283f1127e27f4115401d9a6627cc0ac85b71bde281c60389d11c8e388c01c847f13ca314c45d819f0b4e16846998c5d0b3a24cc00e81f68043280c6b78c53071e317456a85b713e611fc027839300e2028c01085d103ee0c7202cca93039100e66998d271a76360c2db89f300e211fc6c78038808727445058915140a006c503804b000e27d401f82f700c227dc4e589cf00d617ec05a818507da0b9416e8559085e026c00a81ed013a281c44286f5028e072402140399bde360c37e8951007215c2025c04b13ee168a025c9d114162454553801b13a2001c50489f513ee281c0308a0b140a01ac2fd82f7016a061417282dd0ab210bc04e800103fe1bd42bd851d0d22273427282b105121ecc084878f03520b641a582d0808f282c063806a807337bc5038097014a1024071401b8a8227445058a05003625ac003810513ea0b54014c03f05ee282c1f5845d122a27bc30b89f7030e0cac0ef80e10c9602242b0401b93ee168c4e88a0b000e04145028a09064227d417b89150c2d001e00385a313ed001e003801b0dba08544e88a0b140a27d417b8147094625ac29a84a713ee10bc37a8537139e272c4c180cf0e8215d43a5401f87b2283c0f8401b8036168c4fb401b8052281464a82b9180e22ec0038c691a6627445058e231b0627d45c28159033e169c2978ad518a6006c62e8d6f070601c408a8d8f08fe1bf46d2801f140e37bc29c83271a3e349c69d89f71b5e24541a38039159610745cc80a30042012a00fc9f505de282c7238e2308861824225801f0a7237c419389f70a760edc6d78347120a1c2c1b48e1b1c16380418f8544803f0f2407380aa803727d40148a0513a2282c003804713a2282c48a89f70dea001c29d8b9913ea00a406f8d33192a301c45d8b85033e169c2978ad518a631741c184e702b2045440989d1140a25ac2f48c691c8e388c43d8e01139e272c5538daf00b2037c1f5803f05de25ac44285390bd6006c56283c90132051c11080fb036e007a02ccdf100b6178402c83b9068a34a450c8abd0b1211c45d68bab0b22093460d859b09be177c3208223134e107c16f8a6080b736bc43d8e010dea07ac505844307d6301c45d85a7007e0bbc6998e471a3e0f24123827700b6089c11080990e660aba02dc2e1150a07c424382090f5a025c16489e2808f281c0a689f70a761bd44e789cb122a018402382290ede1dc40324047940e0bbc37a899f110a00fc4b58047158a24fc03489fd013a051c11586d908c6202402d864880cb0b6c217850280b72a4c0b840298052168c4fb40599c2a04d424387c70966289c43988cf11a6097201ac2df0ca500a64fa89d11416281417b8029140e00d41148765122a25f404c8059028d00d60038d6d005227dc29d8daf1be2360c60388bb033e169c2978c9515aa16cc4fa8a0718a631741c1811508fe01c46c786fd12a20fac01f8a051406274450585e918d234cc7238e23139e272c48a8b9900b60d1c482806d0132051c0db872b01f217fc0f7803505b60c8408b8e01090e0192036c9f505ee1bd429d820f12d60b74253842f061a0c24067874b00da06dc0d98537076215cc2ba856500ca1d041fe8e010bba024a036c9f507d600fc17b872b0fe2014407f80f90cb60edc2ff844900ca17241e98e0080b306dc01a40299b5e281460388bb170a067c2d3852f192a2b542d98d6d1406274400385e918d234cc7238e231b06221429c814d133e347c2db89f308fe00a4114876f09ca07ec4fb8b990a761bd44c1851d0a6e1d2c22b81b718a619ac4518c5d07260e0c6c78d270dfa016c69d834715960d246bb803506be174c1b782b4805327d450282f713a2282c48a8b99000e14e45018e23005a273c64a80591bde27dc37a853b12d622145628945127e011c6b68c071176067c2d985a70a5e2b5468f85b708fe267c6d7803f0bd231a46998e471b06314c62e838300e2363c37e805b12a20d1c03c8069013a026c04c81470ed2036c0db8463046212043958057114e00a421781ed00d900d64fa803f05ee0fac070808b01f600d2036c1710c9101a64a2814d12d6129c16e801b085e118c1eb8ab30a6d01664fb800712d622145628945008e14e44fa803f140a0bdc50189d1141617ac4e78915003602640a381b7003e03ec026c22101c1007e4768a3506ca) (q (ReplayFast.packedGroup 6 0x2814253830d05420c240108394804b000c5038099028e07bc07d81b70dba28d2010c09500420e6200cc003140e280c2218a05003228144498a030006281c024818d0132254c01e4019804e001c00c8003140a0092013c3c907d6178c0f580310bfd00963b28a071406110c1f585e303d600c4333864b0f921e9a00cc003140a224c5038a0913a221ec5014003940a000c44980188007000c11484f3140a224c16e4003940a000c449821b057d000e02f8915000625ac003805f005a0c1c4fb40238686113405a83a88007000c2d189f680072814001821b11260afa001c00713ee21d450288930032018400183f3133e0bdc0ae807b0d9e260c2dc805b07e6260c2dc86cf0a9a122c4e7899f01d617d403986a90d4603442cd859f0d820112010c1b303a9000e502800300be11e400c401d8a4a35da001ca051406224c0018891111e27dc00385230dea260c50282f30c6e10bc2d180610af5000e0018a0500be280c17988930f3a026403f400380be24540014017911a1652001c00313a2280c5048046800700740018c07117628140038a0305e6204c63480190c6e152421789f71732049c2d3852f0042306c2388ac100b2274468f8a03141228140118def1ade05642db847f180e049c00b8a0318a631746398e470bd236bc4098e23183611c40128d2700e20ae43778951183611c455e85e91a6635bc5018c950b46133401b8d770906364420283b2804327dc29186f50c32036452184df0b69007600b80ed135a007402f8a051412042c22d8a0313a200643df8081004d00766b785e11a66000c60388bb002e03b44b982010b4e14bc2d085ed1026306c4e8896112e2006400e8def173211c4560805906661b6c23f8c6918e6281450182f30c6e391c2f48daf18a62af40e28071000e27dc21785e91c06005c7118c950b4628640308d290b2e01ec1b389cb0041009e179822706860872012c4170389006600c8006803b280c50489d110f5006604e814707ea1b7c0304003940a001c02f8a0305e6282436e85c112922744001803f00ea006400e810b009e0d0c1f68a4f075212ac30384c5087a061405a83a303da199c2ac82510f7e0b6c554858713ee183404f87d9013a04cc09e81b904061ed42a180248033000c00b89d10c2625242e086dd140a001c02f8a0305e631a40a386370a9224f44d689731836314c174852f004e281400b805f1406051c3df82211412089c6298c1b05e618dc0ac8d1f1c8e34cc6d78d6f1c06204c7118449059a32541098ad5184616dc567847f017601c46938d3b0032280c03a803f05e60c7c24883eb00d60e1c02981eb08aa091c0908107073e076c048802b02cd00666f78019017e0294565836705160dfa00ccd331a4e34ec6b781590b6e32540a3805f140601d47018a0905720064184830d13ee2e6401d81490065009e1e28287098a07b414c828c804b26b40b44003802e273c4e589d10c2625242e086dd140a001c02f8a0305e628243b285af0a7a15a44d6806d003a116c085849100062824085845b14060bcc22483ed059a1da419a81870f7e1cbc07d8025004e059c0bb8137027a0cb402880d502c21ca4043828e8007261426281ed078a071c2af828d00061f1c25c81cb0c5a198425283e910de02cc02587bb0ed2080c068839100aa23e2036c6131292170436e8a05000e280c17981470c6e10bc03684b90c5a0434078807a80db01b40e3806d140a280c1798007002e1b740a38637085e184c3b28569139e272c4a4899713ee1bd429181d3042e01842be883500f101ee4fb8523011d01e61fd842d0316020c281406d9406274443d8a08808b21d4448842d03e21c9439c88c70382011455c87b480d70884304855a80d312cc3e5406590ea106a02dc9f70a1a14643408139011d011643a87ba803b15040304017940a11ec0228017140a0bdc112847b013a113200bca03133e27dc37a80070a4621d41fa808d024601842a885530aaa03bc00b8397003901160038a0508f6011404e826a808b0fd403086df00be08940a3821e805b15040164031862e281a011ca0b0062088450183eb03d60bbc5058443063e28841438053008a17fc07d80f900460dc202ccc690bd2173a027ca0b006202d417a403187d6110c0f5831f073e00c2025c7ff0f76080c2c6400793a2001a021c6e9130500e600585ed18a60ba2014c17d004313ac15e80f4800f00e400380290dba00840a388868073282c0038477140900a650580070052100c0608a048053001c1f08021007e00e45058029140604945028887044a051c16d81b70dc60c3418486e5015d00e6505800708ee2812014ca051416001c0928a090052281c025803900860f84010803f133e27dc11282f70b0625ac4428211110e0b6c04d8099085e0c3418484e3009e267c50581d10a36143429d812b0ade293c37284d2809f092c54f804f12720f7a027c03f0fb216640f8816f0add012e0038a0b08ee2812021c021000e08bc505800708ee281201cc54100c100d643e807b039900a65028007024a00841ee803f031e282c1928477041e07641128a5707f2101c175402193ee168c4fa401d8e4a14aa003c9f7000e274450585a313ea245450282bf0435006e2888361006900560be84eb142d001e4e88a0b122a007400d8613002a280c4e88a0b000e1174502896b0aae) (ReplayFast.packedGroup 6 0xe00189fe804b1ce40554023940a11dc3df876106350076047826c802f27e44b983f302fd001e4ff8007140a086c05e82be800f27fc001800700d227da005c9ff000601a44fb40079a6627fc01185e918d2056468f8003183227e464a8a091c060094114861d12e600745028daf044a27dc5cc804902ae111404a8d830a5e2b542db89f3000e27fc64a800318322e644fb85a5170a01246c1844513f21bcc30e84cf12e611442f48c69084e27444e589cf0036002c6998d1f192a27fc0018c19012a14bc56a89f302b216dc2d28b851b0611144fc897308a217a4634887b1bde314c3cd89e5103202bc4a88045180e0bb403e8a19010e1f5c1a3894d0e1a00ac0048027012e016400b880b010a02c2005c047180e0bb404189e518a635b464a89ff0006306404a852f15aa347c30281590b6e0b042f48c69001600c403e8183006d001e5038df1088e0134629879b000e281c50584a310f5001e4f28d6d10321814003803300e501364e889fe806f286401b404793fe1bcc35c8465111e260a022c99f13fe1bcc35c89490b8201544c1401d93fe000c01282291c06282401185e918d2056468f8c19192a280c6b78a051b5e08944fb8b990092169422280951b062e1429782b915aa16dc16080450572347c4ff8159192a000c60c80950a5e2b542db82c1088a34cc2f48c69084e274443d8c531bde1e6c4a889e51032181405285cd126604ec00e4045940e37c422389510e12314c3cd89e50c0a1f5c1a3894d012e024c0048a91004d009650489ff000627e4379861d140a0bdc0128a0505ee27fc00189f912e61874379861913ee137c213844d05ca0274217857b14fe00fa012ca07004a013421389d1089a282c04c809b0e660112012c9ff0dba051c036402393fe000c01189f700d1008e0118a911415008e50489ff0006281417b80470046109c4e88089089a0b9404d8769085e0a9410e804d061627e44fb86f90c3a25cc26f803f004a24ac49a853e8047282450282f7013a01d42138022811302d40b28337075101d64e889fe80e725441a38709129a00ac04b80270013109c004406d884e1132023c9ff0006011c4fb8068808f280c4ff8a09084e2744023405f93ee27e44b9861d126a22444478983007d014e4fc84c10ca60f1a024c9f912e627dc1bc817e807f27e44fb86f900d900c66b68ad5066600fc16080710fae0d1c1a48abd143200c403980750091013e210805e807b27dc26f897509da1ba455a40319ada2b540388a0300e600f406480bf098200c40298d1e806335b4501808b014a00f406484c0800f35b430288191ada280c3eb8031009e1302002c089000e12243fc800480fb30642388193027601f2041c0830ff21afa052c7d7068e2534386802b0012009c04b80590306202c4568abd0149021e26880868163360c15c871a81072e6409380d713ed01be5cc89f7157a01bc04140a594320292051cd3309ce023203fc0a300fd01d603a8df0805b0144016409f8b5600b2028c0510b55025604f85aa80d327e430e842a806f35b40398d8b006e01a41a38aed012902be6c182b9011a09b404740699ada01a2056c9fb13ea16944fb40ab93ee21d4012408d9a660234047837b1031028e69987b1014501261a38d8b069222b43848aed0091014e69980810bc2014a045c50905cd00ce04589c7006501a605580c900d101ce69980728077281c6f8803a815735b450188ad0a5201a66998068808b1cb4118403b807601140158009004e025c02c84471c02202a054ca0504360db2053c97302ad029628482e71b15007600e803c8147183c1bd8086812b0d2404a40538582014a050c10d0b090256386804880a702541c987d7068e0d243d888bf1b1622b4576870d00560024013809700a6016203fc06b068d00f66c58037068e253401e802b0012009c04b805906fe01fc405405184260144030409f888a16b416240599c3a016204bce1b00b1025669485ba8057388c01540939c4610ca019c3130065024623f8032811f0ee4375408d86261baa045c3130ddd001e0038a2481132b045124087815a0c0a042c0ad1af1008601089f680fb0e0403e40838bb2064a040c333007d005e0c18abd1c26385440a801680fb27e460d807c80ff2044456406b9b060ae43eb405380d6014a03ec8130ba901ee4fd89f50b4a27da03ccc53071d01d60358dee805303744fb402180520054439802080e703146bb406d93f228dc4fb403d807a1c342618e0280d7111c4a74069915a0f344088a3b0cfd0186109831080bf21d403440499c46012202dc42f05c1016671185c480ab281c447834080a737bc405405190261572027cd8b014a22fa024c02b1c360124004404b84661d8428a40498b8a009a022c70d007a111c700403b9bea00ea01fcd330db60dec2db403d920a1c2a01dc9051c1900de6c88da68067363c37e40319b1e369a005c00b0d9100b600585ec8057391c38840279c8e11aa012c11d13f1008604289f6803311bc5054007833e13da001c00313a2282a001c915000e274400c8a050006281c22e89ef030a05942ac82db06560a842b0401993ee00640038021122a099c4da80a70dea122c058887512d61d14272849f06b6069c079812f083100860018a0714120c7c502820f13ee116448a8a051412000c5038321004a1bd400380b91412))) (q (ReplayFast.packedGroup 6 0x109c4fb8013000a27fc00189f90c3a01143b289730002137c046849300ca2824414845908da001c2248048800b000c64a8c19000a2b54028800318a601841c740059b0600240008d6d192a01142f08d33002a00141a886db012100260018c190071001600a8013140a360c6d789ff008a000400289cb000627e430e876512e635b42f0807b1a6627dc37c80110fae0d1c19f800f001a002c6d78d83002a0114002876513fe000c4fc861d12e6272c4fb80110fae0d1c19f822d0df2054c00b89831252273c01f820b10e61b640048539035a00dc6f8801a801327fc00189f913ee1be40098339000a25cc30e822d02a636bc6c18015008a1d944e580110fae0d1c19f80171306082c36c89cf1412380c22c8545003a11247018a0913fe000c4fc80050c3a36bc19f8973045a043c04680450eca00045018447001225346f883590bd60a6c00c82fa803b281c6f78021004d002e49e85af140e00ec4568d8b117e206423382f7108e18dc16d809b013208844a98733001601cc504401b9c02009a00bc88f1132281c6f88a091c06111c013400f800627e4002897313fe187411686f909be01143b2848502a6003c35c81a3013a106c0194015802627fc00189f9000a1874022876512e600046b6807113ee137c37c822d001a12140a9800f0d72068c04e80330835003600189f913ee137c4ff861d12e60114006806d0d961d62009c04d13fd00160228765000a00c2008c9ff0006055c4fc86f90002280c02284c100a621dc2594005800627e44b9801501fe281400189f913fe27dc37c84df0002280c022807b02be004c197832506760cf40028a09140e07bc249837d007a267c393806305c610bc23a8067079e0efc0fd80110e821ee41ec80350a7500464ff89f700060df44fc807b00221d7c0b5804b0082030c0a04013802a28140008a0300f6004c00b82db044900464fb800313fe27e426f80111306007c2544017800627e44ff89f70df2137c0af8001008a10bc3f9841b0f8204441ec854b0a0a06843af8983029e08b200ac00313f227fc4fb86f909be000450180151412022c224801712e61874246875a803301141ec802b01c9005e502807b085e0b6c112401593ee000c4fc89ff0c3a000c215401393fe000c4fc84490ce20a94230808b0779003e00189f913fe1be44c186b8800b0cbc192808f1411000600084fd13fd00062138003183227fc4fc86f30002003c5048045010e281c30e85af1122223c2568b8500a200b403082130bd2273c6f7897308da380c00289cb0eca36bc64a807b1a6627dc00b805f011a011c26789831b0610bc4398c07003614dc22c807300f2151417686d900ba0034629827d002a0204273801d055225440cd800918d225340378a1900fd003e4ff800313f218744fb842a8003281403d82f313fe000c4fc804508ee0004379800f0026177c4fb84df0a760df42f88019085e016c43b807705ca027419e8229003e12a43a08a27065200ac1ec804f02be193423089a709f2157a00fc9ff000627e437985df13ee137c2f8853b008a29d428e80a1003d00664ff800313ee0bc41be89f909be011420d87410051004e00789ff000627e43798a0508ee011403d8a09065e1d9430e845913ee14b4087801904060e2c1e584b500260b6a00cc9ff000627e4379861d00f6281423b89f70a5a043c26f8a09010611640228765065e003c179883d10e210bc02d820700ee0b9404e812900ae0f0c1e586b90862051401781f8802710bc01f400f800625cc4fc4001800627e44b9800313f2281403d8013141227dc26f89ff0df2006423b807d00ea158c217857b09020cbc0078089000202143b0805908b6011420d820303c209ec153849d0049004e00c8a0500f611dc00789ff000627e4022897513ee137c37c845d002601dc2c7842f05ae026420d875d09c6080c1f3805904f6078200cca050032281c03d847705e627fc00189f9013a1efc01186370452282421785b113ee27fc001804313f10016502800513f2000c4fd4005800a280c056842705e602a2002c0a50156280c4ff80af013a27ec05689f70df21ae40068c95180e18741f28b851732000c60c809505da001456a8445013e0ccc08a857f0db2272c4e78daf014e37bc03480971ade01c43b289730a72008401f8e0310ea360c03582b90146024a057c9fb0006109c50189ff0c3a025c03480ad05e61e7431b842f00be16ba055c0a5084e27fc30e8069012e25cc036845906b9029e2138a03014e021c50440a780d2025c29c89fe80d3109c0344093868e024a034ca0713ee280c4ff8069000627ea034c069010e2822052c4fd13fd025e02289fa81270c9c013404b8026012c03d408d93f21874053404f84460112003c04f000d00160938004801f003c502401d803a0232047c219008900ae2bc8044800f001c03d4027929a0026384802b012e009c0044045800e01ea013c045004d00c60188a0a80470114011402b808a00aa01dc0450075022e02283888033011400c4013808a004a044c0450439021e022887a810b01142704083808a06f203ec045092901d602283ba80e70114118406d808a13a202cc045149d01564e88a0a809b27445054049886e01164e889fe802305e44fc400f801e004411a811e806f238c4728ac4806710bc2534003800601ea018c9d113fd) (q (ReplayFast.packedGroup 1 0x44fc800512e61874504846d13ee1be426b8427021e001c12f8496800b00144fc800313f5001e502830b05b500164ff861d13f6000c21589f68003) (ReplayFast.packedGroup 0 0x4ff805513fe01ec4fd8003008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080004008000008400000000000000000000008420000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080004008000008400000000000000000000008420000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080004008000008400000000000000000000008420000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 77, 82, 87, 178, 183, 207, 218, 235, 251] 0x800080004008000008400000000000000000000008420000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
