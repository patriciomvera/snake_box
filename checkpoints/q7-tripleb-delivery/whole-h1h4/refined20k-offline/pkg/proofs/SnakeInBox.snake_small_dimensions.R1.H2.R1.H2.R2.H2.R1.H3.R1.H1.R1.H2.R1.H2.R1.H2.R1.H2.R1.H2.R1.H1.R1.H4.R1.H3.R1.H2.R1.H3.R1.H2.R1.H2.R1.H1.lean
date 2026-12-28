import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1822844e821) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1be36c6b8d3)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17627c4d893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc5388f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0xcdd94242)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15229c52889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x11d88a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718a3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d44e83d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19226444809) (leaf 0xdc5b124a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 8 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xb5d64234)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0xd55a3246)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d44c839) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1762b45588b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xc658523e)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x12781e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 1 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 10 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x107145) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c53867)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xb1d5c2b6)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xd1d9c244)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23646b859)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22c454889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xc2d7e23c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822c457831) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19626c45883) (leaf 0xdf5b724c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 9 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 13 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4f01e)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xb9d6c236)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x141852))) (.fork (.fork (leaf 0x18622c41803) (leaf 0xd8daa248)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4778b1)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x102175) (leaf 0xc9d8c240)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1ea3946a8c5)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0xe3dc037e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c71867)) (.fork (leaf 0x15629c51883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1ea3cc728e3)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1de2fc588af) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x122814)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xc0d7a2f2)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be2844f897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x14167b284))) (.fork (.fork (leaf 0x15623445883) (leaf 0xdd5b324a)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c63897)) (.fork (leaf 0x16a2744a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d452825) (leaf 0x139842))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xb7d68236)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2023c440871)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2bc5382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x124818)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1762bc5582b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xc7d8830e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x17e2ec5b8b3)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0xe2dbe37a)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 14 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x13625c49883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11a804)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ba2744d895) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1942a845)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x123816)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12222408809)) (.fork (leaf 0x1822e45a839) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3345686d)) (.fork (leaf 0x1762bc568ab) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc4581300)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x143856))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0xe05b924c)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xbcd722e2)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2d45689d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x13224444809) (leaf 0x12589a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1762744d88b) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xcbd9031e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744c821) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1a233c668cb)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2cc51833) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1288a0)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 3 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c718a7)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1f63cc6d8d3)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x620bc1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xced96242)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16e27c4b893) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x1722a453889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xbfd782ee)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822fc5d8af) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1428d4))) (.fork (.fork (leaf 0x11e23445883) (leaf 0xdcdb224a)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 8 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13a2644a893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c460881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xb6d66234)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45d8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0xd5da4346)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22844c889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xc758723e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4e891) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2023045f8b9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0xe25bd24e)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 6 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1722d452895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb2d5e2ba)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1422744d81d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1de2bc558a7) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x102a03) (leaf 0xd259d338)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13225c4a889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3945686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc357f2fc)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da39471865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc48831) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x15a2444688b) (leaf 0xdfdb824c)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 9 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xbbd702de)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1da3345688d)) (.fork (leaf 0x1822f45a8ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18624c41803) (leaf 0xd9dac248)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1762744d893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xcad8e240)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e899) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1de39c678c7)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459833) (leaf 0x14968b288))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0xe45c1380)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16228448889) (leaf 0x129822))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ea1b)) (.fork (leaf 0x1722d4598a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c63867)) (.fork (leaf 0x1662ac51883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb0d5a2b2)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2c45788f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xd0d9a244)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x11e80c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc54831) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x12681c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7)) (.fork (leaf 0x17e2dc59897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xb8d6a236)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2544681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x12622c41803) (leaf 0xd7da8248)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13e2744d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x120810)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1ba354668c5)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2d459833) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0xe35bf37c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3646b897)) (.fork (leaf 0x16626c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xb4d62234)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d88d) (leaf 0x106605262))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbe16c2784b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e638c59873)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0xd45a1246)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f23646a899)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x15222414809)) (.fork (leaf 0x1722d454839) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2b45582b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11f80e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca38c52865)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1622bc568ab)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b454831) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0xe0dba24c)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 10 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc53827) (leaf 0x125643274))) (.fork (.fork (leaf 0x108a0f) (leaf 0xbdd742e6)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2d45683d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19224444809) (leaf 0xdbdb024a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1622bc5588f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x121892)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1c22844e891) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ba36c6a8d3)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0xe65c5250)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 3 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ee3cc6b8d3)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762cc5589b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xce595242)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x79072)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a472869)) (.fork (leaf 0x1622a453889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbf57723a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622bc56891) (leaf 0x142854))) (.fork (.fork (leaf 0x1922a444809) (leaf 0xdc5b1360)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 4 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be35c69897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e460881)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xb6565234)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x132834))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0xd5da4246)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10e1d9)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1762b45582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xc6d8623e)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4e899) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b448831) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12789e)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 10 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2e45a895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c63867)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xb255d2b8)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422744d895) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd1d9c336)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x10d197) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x12620c09803)) (.fork (leaf 0x1f22e45b899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22e454889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc357f23c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da394718a5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2ec5789f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdf5b736c)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 0 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x16e29c4b837) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xba56d236)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0xd95ab248)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2744d81b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13e84c))) (.fork (.fork (leaf 0x108175) (leaf 0xca58d240)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1be35c678c7)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0xe45c124e)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 2 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10d1fb)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c629c51883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee3cc738e3)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d81b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2c45782f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x108177) (leaf 0x122894)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a839) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xc157b2f4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822fc5789f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x13623c45883) (leaf 0xdd5b3364)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1aa2744a893) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x85)) (.fork (leaf 0x1722dc4b837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xb8569236)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x20220438861) (leaf 0x124898)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2ec5983b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622b45588d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xc8589310)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1f63cc5d8b3)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x144858))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0xe35bf24e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c63897)) (.fork (leaf 0x16625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb4561234)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc578ab) (leaf 0x140850))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x123896)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235464859)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e2b45588b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xc4d82302)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca38c62865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2dc5789f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0xe05b9370)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 1 2 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10416f) (leaf 0xbd5732e4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1de33c5788f)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x15224444809) (leaf 0xdb5af24a)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1422741081d)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x121812)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e891) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1b235c6a8d3)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0xe5dc4250)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 3 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de39c71867)) (.fork (leaf 0x1c629451883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1d239c728e3)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2c45788f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0xcf597242)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc5a899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x1d22a453889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xc05792f0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x14227c4b88f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822fc5d89f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc56831) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x13623445883) (leaf 0xdcdb2362)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 8 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 4 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 12 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae34c63897)) (.fork (leaf 0x16a2644a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238460881)) (.fork (leaf 0x1722dc53837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b452825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11b806)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x17a2844e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10c15f) (leaf 0x20238440861)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd65a5348)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba1540e815)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xc758730c)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239452865)) (.fork (leaf 0x1822844f89d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x2023045f8a1) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0xe2dbe24e)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 10 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 6 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be3646b897)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x107147) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb355f2bc)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x105603262))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x104a07) (leaf 0xd2d9e33a)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1422644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc3d802fe)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5783f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c457831) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0xdfdb836e)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(prev h 9 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 5 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2744a815) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xbc5712e0)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023846c8d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822f45a89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x12581a)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b62744d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xcb58f240)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e899) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ee39c6b8c7)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x128820)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1a228448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ea2d459895) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c62cc51883) (leaf 0x1378be))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xb155b2b4)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1622bc4782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0xd159b244)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822e45b899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722c454889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11e88c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239471865)) (.fork (leaf 0x1be27c4d897) (leaf 0x134838))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x15626c45883) (leaf 0xdedb624c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 0 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 9 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 13 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xb956b236)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2744a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xd85a9248)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f636c6985b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x120890)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1da394668c5)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0xe3dc024e)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1a626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xb5563234)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x1de2bc5582f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0xd4da2246)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b23544c859)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11f88e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c456891) (leaf 0x145683286))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0xe0dba372)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 10 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x73066)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc53827) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11d80a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x13f677282))) (.fork (.fork (leaf 0x15226444809) (leaf 0xdbdb035e)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1762744d81b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13466127c))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xcd593242)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c718c7)) (.fork (leaf 0x14227448821) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x12223c46889) (leaf 0xe65c5388)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 8 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 15 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134e0df8a3889a31f7c1a0439387160e4a02cc059146d133e1a784950e461e82265ca3d058a0b3402e82ed0689132651983e30b8615e2263c3550bee146428844b582020b7a0cfc5f71372268a07bca3701ee067a259c5d90bbe119a258c9dd0f8620b2254c4a90ddd12be4fd89b312ae285a256ca350f521eac30d8623136626bc52784a98cae129e32a8494894b1e7457a87a0894326e44de8262893b231c4648340892b1eb43d3834e88cf20f4233448d847e090419f447f8466201c233c841069d119651b837f00ae0652231c53711921442230c5bb15b216d222fc0c701920d1222ec7c10f8a0d0222dca37033e2a0c0cd445980ae28da119ca3b10060aac4034031846e08cc19f402d86a628c40228049068a00b401880c488af3b5c77343c5878a34d222ac3c51a6511461e28d30889f0f14697444b878a34b21ccc399188911261cc8c42888b0e646204443873230fa21fc39918790eae1d58c3688770eac61a4437875630ca213c3ab186110861d58c2e875b0eb460c441f875a305a20ec3ad1829106e1d68c1288330eb4608441781663022208c3b71765103e1db8bb0881b0edc5d7440b876e2eb2204c3a91721101e1d78b80880b0ebc5bf440387622dca1dcc3b116e10e865b183b907422d52200c3b916a10ffe5178450842728b410943d1947e27743978914879f16ec55d85b8879b14c42dc43cb8b7e147c2bb43c986a610b43e68422878f02fc51843c59a520d5c69543c39836149c60e4029946202ec01480c087832e245c583b3886e28d21d6cc0d06aa303a1d5cc2b185a040e29f8a37020628fa1d1cc1b150230721cfcc471892046e08d855d14650e6661c83731875023e23f808f14710e465fc8bf714f62f32059c0b317e62f8a059c3bf01660e3e1db8bb5076a2e9c1d98b97075e2e1c1d68399073e0e8c1d58391071e3b947718b16871f0e3c592439187222cca1d5c3ab16790e8e1d18b4a873f0e7c5ad439987322daa1d6c3ad16f102ce1db83b507520ebc1d88bc917962edc5dc8bb317462e945cc8b9317022dcc059839d87420e745a98b55169e2d0c0758b4081672d8c5ae80b314610efe1db83b507522f745ef8bcd07762f145d98ba5077b2e445c48a6917150eee5e68bb714ea2ee21dcc3b9167e0d445a043b9873a2d0a1dbcba906ce2eaa1dac3a907662e521d4c3b5076e0ea41d0839d16ca2d9c5af8b5316aa2d3c5a180e116810ede1d88b74876b0ebc5c143b387660ec41d68b7687670ebc5c243b196da0d945b743af96f60d4c5be43ad87320ea45b44399873e0e645ac439f87460e7c5a443a387560e8c59d43ab87560eb47718ee116290eb61c78b2287570e4459843a987320e845ab4399873e0e645a3439f87460e7c59c43a387460ea47708edf16250ea61c78b2087470e4459743a187320e745a24399873e0e6459b439f873e0e8476f8edd16210e861c78b1e873f0e44596439d87322cd41ce839f1db63b64586439f871e2c6a1cec39116510e661cc839d1dba3b6c587439d871e2c721cccb2b072328b4593438f94522c62005c009155e002a1c6c009155a002a1c5c0091556002a1c4c0091552002a1c0c009154e002a1bdc009152e002a002c00514be001a1b9c00514ba001a1b3c00514b6001a1b2c00514b2001a1abc00114ae000a1aac00114aa000a1a9c00114a6000a1a8c00114a2000a1a7ca2f1456292a1a2ca2d145229221a0ca2b145e291a19fca29145a291219ec00b144e0022192c00b144a0022184c00b1446002216cc00b14420022161ca0f00150b064fb800a857f27d400542bd92ea002a15dc96f00150ae63a28006856f1d0c00342b58e82001a158c73f000d0aae39e8006854f1ccc00342a58dfe000a14bc6fd00050a5637b8002850b1bd400142818de6000a13ec6ed001509e6375800a84ef1b9400542618aa6001a12fc551000d09762a7800684b3153400342578a96001a118c549000d08b62a38006843f1514003421d8a86001a10dc541000d08662878002842f141c00142118a0a000a105c467000d080e23280068403118c00341ff88c2001a0fec45f000d07de22e800683eb116c00341f188b2001a0eec457000d072622a8006836f107c00141b58832000a0d9c417000506c620880068343103c0034193881a001a0c6c40b000d061e204800682d3101c0034165880a001a0afc403000d0536200800682630ffc003410987a2000a083c3cf000504161e5800281d70f1c00140e1878a000a06fc0070786001206ec0070782001206dc007077e001206cc007077a001206bc0070776001205cc0070772001205bc003076e000204dc003076a0002040c0030766000203fc0030762000203ac003075e0002037c003075a0002036c3a3001101ae1c8800880d30cfc004406785560022032c21d0009018e10d800480c30864002405f8212001202ec1070009016e0708000809b036c000404380de0012020c069000900fe0338004807b0194002403b80c6001201cc05f000900de0208000806b00fc0004033807a0002018c039000900be01b8004805b00c4002402b805e0012014c02d000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f0005) (q (ReplayFast.packedGroup 6 0x1f9e1ab87028fcb23cc51e47e3922e28fa3f0c91f147d1f5e48c8a3e87170e2c4fc4747800a1d1a3e9c915147d1f3648e8a3e87370e341cd469d8d3a28e234cc69914711f264028a3a87ff01641ff47bd900e28ea209c36508250e061c088ba858b0b1451e47bb86aa038a156c381055909a61348a3a8f6b0d4c02242cd859a28f2164c2c914790b1e1638a3c85970b2c51e42e785ce28fa3d8c2e5147d1e6e1718a3e82170dcc0854147828e28ca0a1c143146505260a48a328297052c519451186aa14420ccc199146d066e0cd8a36832f065c51b4797833a28da3cac8f514791e4e47b8a3c8aeb15d4519456f8ade28ca2bbc577146515c62b88a328f2323e451e478f871a285a3c6c00b143d1a7e34f8a388c37186c51a470191de28f205ec0bd146102ee05d8a30838b071451c41c7838e28e2350c35308451a5e3508a38874f1a5c51c42f980160e9a179c2f305f2293237ec41d0e0230041c88c0314622f8c5f38bd10dfa2edc0478bb88f1707ac0e547899bd6184c6f6422794721a64570869c828b051451942238446089c19f408b8116021c19f47878d5610d425e44b18e5e12c23c2cc7d0b8e31fa283c507147903060608a308ef30d443a683f907a50f362df83cc862b0c5452046fb8df62d822a9c5531d551dde2a98ea887830f045c646db8db62e723b7ca41063e0ccc18a476d9bd6210c6f647638baa05d41a78745800a0d123a1cd0f030a34323a0ccdf0e7f330c65d473d9b361ebc6ce473b8d521a62199c967066628fa39cc10105c91cde24683588d9b1254366834e8e6702340e546d7936626bc52741ef907e20ec52741858dae28e40f78a36830706140c1833e8e3f09bc4218a3a85c30b8451f471986a20f4a374ca3d05d6146a249ca350c462b5430f439f946a26dc059c51d0c3502b638c871b07320eac2038c29075a1ba41cf80b307520ed41db8c0918160eec056841797722fe42498b8a815b2e445d28417176e2fdc5cc80ad1461105e5d98ba117622f1c5ec8be317dd0e7e1cf8bc1082e1c761c88bd48dd3105c1c886e917b22fc40598c0a8e37047c629471998ce319438c83a398aa0e8c62b4719880e1c1e612843b08921bfe08f8c50880f107c38386ff17e2101c3748bda8e0f301c380c6ff17d62f8a37fc40717ae2f541dd86fd88062ef2203c403073e2f0a201c40d0dfa0e8637f840708061bec1d046ff87822e3a37ec6db173d1bee5ae83fd16bd1be668d837b1a391bde6ac80051ab51bd63a78d668de728c470c82a31c351bc63788a3d1cfa254c73d46f19cf60c8473e45538aa63a9c3288ea48aa728f42a946ed9d8e0e3476446eb9d9e002c76846e9873e2f1c20886db0ac70ed45d1439f881e0e7c204c3c108110e7e36d8ba0823f311c08f8c47073e28e42b18c48823f28cc624811f14811b9e6a587311a991b960ca8a368dbf28d44db86dd8a4a186a36dcb9900b22e6a36ccbf717f213fc27c834e8da30d9c1a246cf87be15e2366c70f0f051b263d886ac8d8f188451a46c39272247a356c7b5069d1a6e3e8842b08451a36081805903291a2651a89b90c390bde72f82f71cc11a1651a81b1069e08c412e861c8cf3197c32b85348cef200451d46198c3228d232fc65b0cbe1252337cccf19a2198c51a465393422bfc4d445738ae628ca328c9cb1469193e3978836837f28e40bb812d03d606fa326c0ff0329192e03c8a308c930bb4323c2ef0689191618c83231499190e4018a3a8c830d8c1ac463f91e228f231ec837057220b231dc4fb09fa293a31cc929124a248c493834f09ea18de27b8a4e8c6b397c4958e6086430c84520463381de146a318cccf035a3342317c5010a06293a316c42b097118ae2f085df149d13463f084d08c5324bc52745539d4a3a9c2a989bb1475189e24a834f0e0a1e02312c6b10d31184e429884d069d183651f87250b22182e4968933149d181629d89a08c0712543be4601990632622ffca35086a28ea061c0c3146117f651c85590d4117e64058a3a8a1f1cbc4b285088557143c15584b68383070451c43899d1e0e2474845ed9522070215cc1f5057117ae72f8e61127224ec1a745878e5e27742c345e9946207e406245e7818a28c22f2c34f0e1e202a05fca3114d602fa2dec9a515d626aa02cc059146116a66df8dd48b4b38941c08e268b3f3ac42cf45498a923aea2cfc5491d71099e1338a3a8b33155c29b84c68b2f275c4e78a4e8b2b246c51f420984121c6451e4591947e245c585891a8a1f07fc287834e8a9f27742a745878a7620b2287c50f056a1de22c2c5ef0a21099e1338a9904d1143e0ff850e8afb156436285c10b7115b62e085c5149d0d0e1c483428ad7397c1788e6086870c5c17483290685155651985870b3215ca2a9cea506da3a9a2a8c7a315761e822a7c72f105915363bd8af90ef1152e4278a4e8a933ad41c58eb68a771f6c29d45478d362bac35045458f5625343be4543843e0d3a2a0c477097106de0db83408a7f0bc428d453d947205ec269453b8fb20d0229cc20104ae0d3a29ac7a90f56293a299ca330ae22b742b742ab840612541a782ab0ef114be4e889d9149d146e1648a990595143e155834e8a1b20d4581882e85730ae41a7450b999e069466845098f362be43cc45078e2a26d447841c3838628e223fc47f1475141651f849d07a1) (ReplayFast.packedGroup 6 0x15ca4f6ce4513d3395c73349e78e3e0d124f1c8a3109e152445088b50b3e22e24f0c2e9149907ce0f98a4c93bf07ac51849db953a0a1a4ebccad198527563be8aed0efd274e21686a08c9f07d43278a36939f10cc40649cd88ce0d3c391883693970f843be818d03422af425f49c788521a824e2c63f04b21e424e1ca3909a62a1c0e245e5947611fc23384330bc926fe51d87151392190a4dec89107ca10d435c84b8937710b43f5496f8d6225ba4c9ca31011a07ac05d436d939a0db451d418d8342063425d49918c3607f43634987947a248c4a5497b8d5217f24bbc333066e1e624bac18102fe246a4b9c523128e1c024b8c6a912df156435149698ad204641d3496787b61c624aec5670aca0d024aac115067d157e2b0855f068103f607e87ba929f0d3c24a87250f45252e51e87910f261c44291834e918322fc460834092671c2c3f3492f824e044451986a90aba1a5a496c36d06c6269a087c083021d24960bb80e29247249c494834e8c4b049c0888a330aba189248fc70b0e0524760c0817f067d194607d87ba8287050c542814482cf058c0b38344821f07a40e8810f03950db6328836d1479246e114822b067d221646188c506811aee46184af8e521f9a1c6c885071a1aec25749199c7e395248bce3f1ca1208e7198e11104524566f78dfe8897112c6f049119b923782485cdc91bb522666d08db6910735dc6c546f58df21bd2440ccd519d521f666a8cf090f732a465f4871995233123b1c7631931154e2a98c7290df316c63948138aa631b2373cc5b18d9113e22588991bb9112e22588831b95112e22588811b71112e225887d1b45112e225887b1b19112e373844f1026112c69f46e78dce35e2227c86f089e21c4681486f90c621bc676486390c621a64348cd690c7218c432c8651981218e431885f90be32aa431c76310b7216c64d47638e7610fe21f8c848e77154c210c42118dd154e2a9811f823e3172095c12714720444095873b146501f61a9807d009605e402246f18b9a05bc3b145858aca23041aa85370a3a16121cbc6bb071a223c4ab89c7142d0e56506886286770e5c19d4371872a0dc2201c40311951bb6201841b97ce106c3788bfe8aa7100c20cc4190dda2fa21c4c3890aa5227e44f85529147227c45149099cba39b2482ce5b1cd9240672e8e6a91f3396c73548f79c72392a47ace391c9123ce704884291e337a46fd48ef9bce37ea475cde91bf123a66f38df891c736fc6eb48df9b2e36b246ecd991b59236e6cc8dae91b321d46c143c599ee0f1246bccf90789234e6658ce091a3333467148cf994232d2056c0ad192123360568c8e91972f9c20c44039176100c5df48bb97762f4a22bcebf08ad22e675e8456916f3afc76148b59d7a3b0a203c40718ed1bf62038c74815b101c0568c7a8887110c62f4407916a1bfc224843b0dfa101c61348b58886318a459c44318c1115e76084568a933acc2a445539d46154a451cea10aa51dde74f877691433a743bb43899cf20e2244fce770711213e739884e908b39c442248439c2e210a414ce1510511bce70985a50de6387a2d2c5a51c5522666e388839b6a22066cf887d9b1221ee3738d7490eb351c410481f9a8a207a37bcd4110311bd669e88128dcf112c37a86f71a761b9c6a746f78dee357237ac6f51ad10f1668583c488ab342422a47439a0a114237ccd01089d112e438844b0df233fc3a18d108df31be468f487199d221be6698869997a2196653885f992e216e640843f98d6108608f8c5888332ff420d411f8de2047c21f8421183e2fec20c411f823e312a378cbe50ddb2eec5e746db969e1b6a375cb4d0db5115e22b86eb0dda3b32375c6eb1da9115e22b86f10dda3b2a378c6eb1da50e261c48e8d0de23a0a1c4c3891d2d213e4278e8b0de23a02427c3891d2921164228e890de239fa422c3891d25210e41c86f31c4520e62d28e2e905320943798e20904b1694716482390461bcc70e48238b4a38a2410c82110461b9c6ab48238dee3592410c6f51ae1207e40f88210dce3552410c6f71ac5207e37a8d6e9033206440f86e71aa5207e37b8d6090331bd46b64813902620643738d5090331bdc6af48138dea35aa1e2c3c510261d0c68c48138df2349a22ac45510261d0c68b48138df23492228c45110261d0c68a48138df2348a227c44f10261d0c68948138df23482221c427088a1bf421bcc23086d109e08f8c4e8837204c221842708363082409c11f18991b6e20586db10230f0420283b908021bea294c5291469203e74283331d0d202e462851d0bee1442254c37b0951201e1bd86a50951193e1bf83830c9e28fa071c355024603ec07146c3947e1c94361470386ae1d543958702854720141518a30900b2194143480186aa03a407146cf9466170c367407386a601cc02b80448d370d4c34d463b811a05dc0f5812d039518ce51e82ef0c6518e649189250c7618e23fec355024203f4071462d88ea18b225ac9dd147e278c25a8a3687970f2c5194195946e0b6c16e819488c70d5423143c9891e17c41e440c5946200bc01580c48fef12ec55f84c08c4728d43118ac10c4102fe05f80c28a37146c51e4599919216623fac547147101c61b3807085bf0b7c51f461f8c3e28d23f5c61d14691fa63118a348ddf0dec37745798af228ca131c2631475))) (q (ReplayFast.packedGroup 6 0x28e235dc7d90d75247e45f891e8ef308845204739947e0dfc39c436f96660dba17ec3dd0ef10bde72f8e6105ee0bf258ac30d16292abe5578a3a96d722cc4374b6994620154060445b88b628da5b3c9dd13552d96456889d146202341434b619372269a5aec5f313452d6e04287b496b3281c58e4b55886a2d525abc3e10f012d5638a89c910192d4e28c861a94d31f0c4ee8a6896a338144144b4b947a248c29187e49693170c2db445b83d6116a5a3c193029a16ea5a2c2c7059a03c4190857094cb05ec52f4089810a022419f40c39462030453280c2968723cc5744b418c6a28fa59fc73b0ec62cf6300816b18d12ce659c876d14752cee6f886f395ca38043794ab1897a2ac425f4a598b86296259ccdeb04e637b2069cbf917ee034c5184b379bc627e44144aa18ad617ac51f49159b362a846ce4823922a208a59aca39074e2b2c34f4b3386da28d2598ca3103d6030208bc113022e0cfa54ec45d13a5289e6618cd893db28cc1f28a9c8c632bc457189ec8a1718c42858a4c85bf117c513406385be018c3d84b2f8a6225942d98ae10b6d0bce06580cd05e6117a52dc31b14b52cb61fc855b16570f6438c42fd85fa29323bcc55b0ef114a66678abf19a105ce24e852882e305c40b98a4c81e303c42938a32962b0bc41858a3f068a24e458a4b299bea399c7028e5710522c9e5718e44964b10c41a74b23947e0cc416f492b947e0cc43d842ff85fe24ac51f4a6f8922123c1a040bd817629bc05e4b2180b220b207ec12301f903b651a80e901da28cc354861a95b3040c3dd47d7947e1f8456c87d6963f1aac21a84b8928f251c1b28344963b17cc4dc89ac963703b40748a33146a1aa42f98b199372186a58bc02706892c561b2834e9627087c2db472d8e5a1f9a535c9b71359066651b879714d60662588ca390be61aa411349db92ca0f42357c8bd0a5327744d641b7946603c40a441478d521abc0a340f181e214a451e410982120a5c0db417d852208e44ed417582fa28da0b7cc7d18fe05bc0ba8344961f032c0668a4c81eb03d43dd4aa3910a24ca44ac88d112a293a542ca3b13722a12540c20915261f9a52bc95f0f5628924f1ca3b15021f22375c9e30dd6295a4f1ca3d0dd639644848aa313c52c363758a1a96131bac4f1489f8dd6227a479ca8911e5208e7188a891045211637588448de72a2437948b3951622ca431c9e10de91bde4f086f68db72a2c36d886319e12c164f0881e9603278446c46fd95161bf2221ca8b0885154e36d8a8b0aa5101e5458406889f1b6c4f08a8b089d204e36d8a8b10252bfe36d8a8b10c633aa3b1ca8b0db61d8a39dca8b0db61cea201ca8b0db6100a57ec0ad119d112e54589e10db6112a57ac6eb11450e26375838895e31bac42748f79c6223da574ce3111e920a6544882890872a24705884295cb38c471a4ae39c6238da56dc47508f20d0238bc8950f1d082638b8209147507ee1c2832d054207ec17c4ad781fe1eea092ca3d068a192410282c682430484092833e95a704043cb4ad18aba28cc08c8a40959f28ec1a087d10e12190a563c12d025e0cfa561c7411583328c6564abf8cc219741a74ab98e5628b2557c7c915da1ef23e8c7cf0fa20d02534c9b514d12ab6518807901812aae519857915532b4c2b94aa7917a248c3c94aa59472049c0f481c69547399c73486351c9e394a54ec6b90ae12a6e72f89471cc12a6651c81eb00ee071254bc6db15161cec54ac7850c0121e644e887895271d243a68340919b24ac1808a3e85c31aa451a40ad951623345498c6915220b840564a938dfa02b2548c16b18a92a2e60d8a8b1836307454883c314692a460788a32951728f42948c1c8dd7203c52046db8db60f9c37549e193c2286451d4a899c1e225c70642e18886101a036ca3f05be0b8403682ea93371e1462b498f9336263c3e94947928e25141a7497392e628f2390c7050e421f9a543c1b301d60d02542ca3b0e2e10d43214a81957e17e253dc7810f060f9c35f814492a71cbc49046bf92a61afa53aca3312a2149429946bf864228f235bc6b70d7e14d212bc61b04ae187a539c35b06b127c624a89f1069d283e24a8a0e94d322f44d24a0d941a1e0a4acc7ad12b1297e1bf835894bb015c03e4053946616fc28f83cb156a15e2023c053008d296e18b8a4c93ef28e40f489f694b316fc1a742b5905a0ad441b81f5069d295e72c890913c629567338e690ad63934729439386d20e4a529c36b07351bb651a87eb15a2187a201c40307221bb2528cd7b1b1d177663e85dd18fd292e72f89471cc105ae63e816b18fd292629887cd04be16e2514ce411ca5083651d871714520832523c8b51171291663e85d518fd290e10581fd0f7928be2fc81ff0c8528b638487e6945705dc0bc833e944f01540384a258f3a2bcc3cf495987c625644ea4a23843e09842c84a219b8a373250ecc7d0b9a31fa50dca3f1c9e15ac47c8e571cce278a50ccd37041234e24f0cd370e2e34e2175c2eb13c1285e41b81f51059285638a88fa942707540e78a4c94230c0c5264a0f869e1b343878a0d956a1e02505c5110681282612c86c6940b145428849ff9bc637d2023c0470f6927e66fa8e0493ef049c26942b58e4620dc15a87a293eb07ac29e49f3892a0d3c39187a293e31c443bf41878ae2061c2bb49ef95a2) (q (ReplayFast.packedGroup 6 0x2114688c777194d32fe6d28ca51b9926d64da8cbe8b2f165c4d64d0f98fa31fc0b783670ba92ca65948b089a1b001436c4d0b99de1bda684ccab195e330a4f4c9e916113416185830d06891b3624a86cc9a07119c4f9834f092a2bcc387874683cf079c1e34d0182fe314232fc65f094d32d64418cb499ff1c243964a43946a10cc52186ec99f7210455740bd817a28c25aec9b916b933e651a89c90db933de667861519a133c60f280ba99db1b543c64ce982061412671c22d0fc133860f5808d09a5337e16682c91666321266bc659149d335651985bf0a3e15e23e6ca3f0a6224ec3e64cd3811a211a660ca330b860f7c2b9470d92721d1a25ec47d108e28c20b4cc690e1905160b484bc816710d44e480b2814f02a405381448e1b204c66044af8e1a12ba4dfc435137d33364488ccb8e2a1dea662c6150689291e1c48777148d3306655899b167d32fe38a8642954f28f406b80db0a462a9a625ca3d0e26312a2e6c5cd165d17562e685d5069d2c4e12e8b12997b333c66c46cd93aa0f843664cb9937228d2637c891159d29ce1bb8a729873053425b4be7926224dc5274be592720d3a3d9c7b3069d291e6548ca7148d2c3651f8e4d1ca62f92484c8a1194d1bae63789e10dd62c345f347c798de1f1c4844b3f989e30e459f4a97989e30e454b4cb798de2c32584cc6f161132d63e388988db730e462786da91c71f1c4714ae38f8e16a22a9cc390aa5113e3e38c4f18722b8c22748139872204a57fcc39189e2bfa3b1cc39189e1d8a39dcc390e75100e61c84029957313c3004afd989e2bf2056cc4f015a32866508cb688971f1c6278c3915c6112a654cc6f0a91329e637859e994b1f1c6dd4c9b989e327a64bcc4f1939324e3e38dbc937f22444df4bdd89262f7233cc72f0fc1129e33c84a70a6911fe12b847e925328fc29889290f992f7630f862316662f72642c0f10c3503ce07987ba8b2b28fc2988c850b2a096430c4c85843e09842ca410f9456043a641cc3112f532061bd8a4c90fb21f437b405f80be0d1248ac9151b0d31be6378a3f1d5a27ac7574c6f9d5a2d2c75747c79b6231bc6d887c71b6531be51d82391b6531ae664874098bb28d43d387ad092a316e2178c5998a628222a1c0d701be086c51a86ab0c361b1c2178542941312f455984c08f0f09845044615835628da29cc6150f0e12e40b4853898a7186c29c861e98a303a43284c4f992617d464a4ac39976331c56146319bea18c2626cb271cad312e51e89270f21312651c81eb011207124aac11d12a9311e4408862988b03a428d4c4387f21e7a392c7250f3d310666781a919a1289e0d58ca319a232b45134c3f947207ac04689c2987b07ac08c81d100ee072a61dca39011a27da617cc2f18732edc5dc808e986f32bc6618be8854f0a9c15887d68beb05d42fa8a38986b2db46c946779476224421a86768c632d443184c33852201e41434c318bde17c41a04c2f88062f8a3acc7590eba12e23e6c59515ee1f32616c12302521232615c11d022a1232612ca6f1845089e51c86ab044d308e51c85f3044d308637b8cd919dd307e209834e935726ac4d04c1d81d20b12608ca3b086a304260dc0ff10011bde57186f690c72b8c4314c1995c6115260bcae311ad305657183c498270ff43cf4c11947626e432149ab95ce26aa4faca35086a27d2607ca3903d2134a606c3610735300e1f28a3297ff26e43e189a497fb281c3ea89a0919b125436683e313a90bfe17f88cd0689235619088d505892d261f98b4897f72afc51a45b98a6217242dc4a7194722a9453889f68bc731f42f18c7e8f73366c3dc8d9c97d3336c651887a97cf38ec7204947919a251a3abc75707f21e62583ca3f0fa62c1c3f1490995c6393451f887119b233bc37b8d7b1b1e36946dd8dcd1bbe37c437989e11cae242443d888110c6220c44c890b1046390c7298e6915e20e242a48a470b3e1ddc4228be59cc6399431a8e3d122d2e3672f8e6112762e325efc579156a15da5eec2c501e303c451a4bcf946a10b42fd861a976b1a9c3598a4e975f0fcc2e185b4964b2c9451d4bad800a0d3a4a3c2ff128d017602e82cc95632ac425b808f0d820712592cb2508fd2eae51f810116452ea635286c50d3d2e9e3ee89a0972f2ccc1b189a8972b13d427d85ea95c733f43608cfa880f2b8c2038b8f951e31c2203c40719152a3e63e8c7f151e31a25c6ce5f162a39825c5ca35171326dc30d4b8788f2259a5c2ca350be626e421a80f10d56186a5c1ca3d0a4a2dfe38a8701160e18fa5beca3d0fca2bbc3c945f58bea28d2215c42b0d4127d651a89b90d7217dc5a9416b98ae2dac5198c87191205ac63486e68bdb28e404181d1038728e42f681c2908f27d451c454b908e152a393c467069e1c9c41b4a779472070453b81c696f723446638cba96f328f44db863e96ef28d44db899096eb12ec0fb84b896e305ec54c4b45939228d2582cb45147923ce47988f69087210c47b474390862ba237bc7430ded1bf637e8c8a95c7101c64648f795c623da4f0cae31c8d21d658289e110ea36125b7cb051b012db65828d7e9053381c4144b4b870e28da360c6c11469023e0478a30953b035c5a542df81022a7200fc01f05bd2a8e04d8aa2954f2a9c51e4a49949228fa5acc7cb16b12d564488b5495731d2455c497b92f6) (ReplayFast.packedGroup 6 0x36665b587851a49365e24e872c9aa3354472f4d8982460cfa6c0ca351aa602cc22e4d79918e2ae2585c9a71616268a6b4ca31018e2da266cccd9183135964ae8cfa9aab2db46b24d5388f235a265acc2f196919b66448de31bea19b20a7c14f078d2bee1998a408cef2bec33b4d2d9b52238a65acb6b1a49324e6c3873d19693166145829d050d304644883db0a992c966088b248ba7119c2e981ee98231c3c4f14be995b6089a5acc89118212bce64984568c9f20cc5798830843328cc6b68a33061e08643278a3f146a1d2c50389dd16b234b46aa84910939193e51a89b91b020cbc3a58a3513720ccc5f4891e8b2b35e451a43c9892a362210cca331ada28cc1878a350c9e365c19989b917d22a7c51a84351122190c38486ab147e1cbc62c859504ae08641e44c598e9e247a5f4ca3d063e0d8c5f4464f94660c3c51e831f0c9e090448d80e9058a0d1a327ca9f1b2e0c3c51a8333146e26e451f8a3d146a193c5198a3f14621cbc2988a3d147e0c7c51a89750be6164449d825904c20b2462c80e900e6246a327c74f1462247c6198d53115a35d432784b09b2f28cc1878d6d1adf28f46cb8d6f146d365e1998a35065e1aac21a89b9146e0dfc3a78a3d12ea28d4320891f0be6095a6b7c241185730ac4ba8c1b1235247e58f8495123d354e4ba864097bb1eb451281310f010f2656d8d52861f0f245208a3714661c544488b450e9e0c3c51a86bb16aa10d441e8a31029602cc2f986ab15b62f7429c861a87930f246b78d99147e1cbc4208a311b2e355c4568d9b906e27726ccca411ade20a26cbca3513922c7a494ccbb0db520a6199874f153e28fc39789dd117a1f5c4948829124535be6b78d8590822d5451a4d6f94820f2451b8b45146635ac19785ed06661d3c51a85f31462355c45684350d56095c6ba4d6b937e28d267dc3f9170d31661d98688963f10cc67d491f944a224462c4829892a35ba3e3cdf1105119b65a887c6879329041998a33163e28dc6c28a350bda0f2454f8a40879328fc48f89c910fe1c546b5889d085a0f24287880d07e619b26c6cb6f1b25362e0c080729b130fcc3cf4d8594820cbc5198b1f146e17b4199889d0e961c5443f8a351392273c6ba8d818be635e621a86ab04ad17b651c81190bd930360ed8c0c939f21044e74d75892a27cc6b7c3f31449282e4ae8a0a98b30fcc2f24b1f9ade28d44e48b5510fe11f458f83e10d5610d42f9883d18b118be5fc862f17ed35c621888411019207645f8cfe8cdb28fc233881b103a19b26b7ca331adb28dc0a58a309ad71cbc44e85851ad519b62988b068ccf095c3368667079d35ae3ab834091730fcc3cc4679947e277433c48b5916a22e265ec1b70c35289e29887e2811302243c545cb944e32f22e4c5c90b96293a6b4c89107b62c7a059ca350bde1aac0594d6788061b9a6b2cd931ac736a46444d619bb2242a691c0570f69245e7218e531cd22bc41c488b5122e22e2364c6c91a45357e7218e531cd22bc41c48c9308ae245e68888451cc639942b58e3b122d35766f28df49ab7289409889d49a5b123c6aa4d2389fa0e025f4cb850589289e65d8a371a5a289c5f44cf581b602e45924c179a4631f24a3ce5f128e39822eacc7d0baa31fa43acc1710e9305660a88749603305c5804ca9982a2c02649cca9116d22d665488b491c7324c4714c979926374a644cc931ba11bf637e8c9a880f101c64d4c1999ea3062308cc89192d14e63088538960b29fc5824a43948628ea4dac9b5147512be3e084ae897b023c25e4c3d82f630f26acc22514812dc65b88a38953b036c54e42df80de0b7a00fc01d003d2a0604d80b715012a8e03f8aa2937f26fc51d42138e62084a6a0cd4110c518c66f18630860b0c14183845e9aaf08d46194d5590fe21e20f3ca31161e079c5264aad94622c3c55645b98d8a16e2386c70d069d2f9e5f38e609aa7224458f83db18612bfe57f88629a33346472f4d51926239823cbc6e500761e5a676c9e519d9353e66c887c8c6f397c73089371cc217ac5ca89310c6d30de65d8c368def37646ef46db8db61bda399c17b03d61cca6a6c53710151e963d683f30f49335e6678cd10cde335a6a5c25f0fc527a647c89e89a8f119c5aa4d45995621c26a0cca315fd052e0a58a38948f2bc44228a4694c32bc43bb414b82f630fa0a4c14b14c205220b5c16b192d34fe51a85230e0209843f54cb7964e32da653c33f14562b5a513ccab000a289c0b740d597f203545fb4777871221146548777116e329c22b4a7f947a0b3453f82c69a7b2ccc1b1864298a30c9c1af829303b60e6a086c10d18a134ee38787a70f0110ae2158340894f28d425386b70c3d34e629a879c8da3397c73085eb061a0c2c3684d37999e3344662c1a919891f1e42187c69a0304346804d3583f202ea696ccbb19b22fa469685289a670c2c1664d3190c622040d5cccf19a214a40d581a90e8934be4f08e568f7307340e547b39b3636743dc87b29a5b29146554145828a12e258ac93b162934ae6c78ca49a532cec3754d2799e6306217fce5f05fe3982692cc87192d044e0898c1a9a471bc463f4ca59b4a3292690c4431a3f101c64d8cb3158534763738caa9a3737346ef46cd91221b3268ccd051cc12ca66d488e919262d0c6e888f91bc62ca268bccab195d3456655887a9a27)))) (q (q (ReplayFast.packedGroup 6 0x18c39c8b23044a2994035836f053a019c1438057045208ac144821317fa08521b7c1190c8a37a210ac36f06e2085201fc68b0ce6023c08c803f146e07a40bd81cb03a6073425e8a310e9e08ac11084971236123402b80670ca628f418f8a73062a0cac19a8a4c80cf28c414e828700ce2cc23c6c29d05120a1a329c673007e28dc047817b04561a2c3a78221092e123448d8a3100ae1ed41d98479146a26dc30d851d15b633b429d449788ea11e451a835501c6340456d80f1147a1c2c46089b713222a7430d8495092e12643c044cb9bd20c5457d87d2807f00fc46488c715b500fe5188a37007e18ec047811903d2072c0d7c179123500fe0478a37146a2d9c51e831f16121a2c339867f0d2a074c0e681af08f211d432989dd134214ec51d8ba706aa0894397874f12361e343978355147a27745cb81e90e9e09d448d805702a22d6c598802907fa0ecc01f8253099625943e987990f3e084445484ac8f1b015c5ad828716ca0ecc150829d12ca1e343d184ad01e2084473683d097fb200419f4b67917a1a2c34a8a35136e268a584c68b091e124424e8bfc87ab0f541f68718945b2a4c5164ae79b9a37944788b4311f2394458447038e0628f24d0c9dd16ce2b9c4d04d618de635846f94ddd87f2143a6e4c5f3146936de51e83450c9239d26d8cb9517cd368658387e3126e0b2a5aeca330abe15c25a5ca3d063e18ca59fc42914112ace4e383408f072acc3c14163946603bc0b181488fa31f445ae4169985e05a254bca97167e28ca4f5cb4b13d628fa6ccca3b0172036c23387c30f91365e1f286b10985277e1fe89df01752a3636086ab03811bf637e8c7d080e110c2d6cc5718aa2a3463f40438b5a010a6b2cda114651d760378d648eb71d6c387875d1b912c3603a8b0c964b28ec4488b248db71d8c36d4a7b941a29ea6bcc29f115a1cbc2844d5f9cca28e23b1c7631c1d34fe6db8a32854b0a945194d399b6228e21e4c0d7079133fe04d8d9697d32fa451c4cfb9a7e28f2325c89d0c95335666a8a3299db22fc6ee472d917e1cb2606c56719f5207614c8c0c8f831f0440e4b1f963e28ea5accb591475258e4b18cec94c3357c5304cf581ba33d2581c7c119fd0ce657d8338935305fc56b49a393522c0c4d14cb7847a396a231c56508c5076e0ed8e1c8d67255c35947cf8f9e35e2151c8970545279e4f38dea82d736640b5460580fe02dc4ee86048043006c00b816e803b008400e816e8ee71dcc6b94ba9947a38f465b4b89910a1e1c5be45978dae165a541c6d7134d282e5d48a38884b10946f04143828628ca4c3ca3d117a26dc4c34977946a30c45c4437386e61e220b4c1691a39145e295851714151e6e1788e6a85cf1b5c62e4197947e0b9c541879a80871b142d58d3880831cbc4bb4039808200e40cb403d808600f40cb4e77851e0a24175464b915a192c1434e75840a29fa739c771092a1dac5ba49e79bda2ce44f348e180ea2c3429b88e112a539c60788e6d947a0bac28d426394760a44025826295672acc3bf4e6b81e2146a732c1eb1456134a070ca2501c2275272ec5f3136e26925bbca350be628d429286a916ed396e0258d8a9cab22744ee872f0faa285a728ce671cae2c9c5a88e4b8dee37da0f9c1f314691fde3fb84c109760ecc44b82629c9307e451b4e479a4a1e140b54e43823215a451c4d1d98d228cc62a87851a3938fe194832d161d38e64248851149d335635c8cd48e5b1c2c3964e35947e259458344638c0e118a719c665079d03e651f83450c9203e2590cb210bcd38be6f986f29c5b0ecc170861a94d717cc5354b19963228d2714ce2914691346248848f09a11c0e2928b7889a312741a084d10e0538ae51e831f183b307451e4e298be61aa436f46af936e1aba713c5f30682221428e8a0a8d5f1f543574b0d8a6e282a530ce4d1c86394c5868e6914c138964c88787069d185651a89c9179e221200fc615003d387614c83269c2310d4448880c9c1f30bc4598c711a4a30da701c229148137fe519855900a537ee1f289510af537e62f886a09bdf22446b84d35839207d45574b578f5a2d5a57fccbb15fd2f9e5f38e5e82a328c402b8d3482930524519414f82a2053a316c8910c5937a65208de786620c52649cd731925378621e86a09bbb1cac499416f82de1e145194bfd93ba2ff2529ca41066a0c52193c32714a5376e11a8ba69baf0c7c5204daf8dae36ba6eac75514dd2e0e5c18a3c8b8f171c3dd4ccb92a2332a6e9c89107ca12da152c89107ca374c38482a49ba711d4358855f15b6085c2b842a5854a1dea329c49d0ca5017602e82c488b311643724dcb95c623a267cc379161d1e3e088816782ce0582359c6b30f1d07ce2168cf883c307840f941878abe061a6e4ca590ae5371e2e185749b8326e42f24dbf82062c1a6d0c83f1b412e0e4e48b829b73284c0e54db7946a147c2bb825d0c452e0e51e8951170536d62f989b91615194e4ee86529b631ac46d8492b947e04044954db195b61a623c7c88f0f1d368641d846707c636822c5c58b0ae52d862f98b6082db05b452649b1906a1cc425a478f93fa26c43c745c781e2171c5ef4daf8716293a6c4c1291b1136b62ed81ee9b3f28dc0fc8d9e9b4b03341564da39cde2bc207cc0f91255368631585729b3f28dc1bf81010dc92b4e51b837f15a5) (q (ReplayFast.packedGroup 6 0x28d25bfca31196e28da5a4c28f050d1d1606980d50e8a1b62577c49514190b3651e806705991f4e52d8314859b24843e982f105990be619a82f8948728d451d86a90ab22d245218787141d2a764aa8bfc930f009c2f448bf8f9e0d023f2c0b70a7633fa3e0ca3314b215643548053069e0f8c264875d8ae603c435f82c4895f0c7c0888314852f28f44db88bd130e0d3c5778a9c84ab22fc25782971571090e08a835501e203a451a874f16fe1afc5c187c1062a1d7408a80f101d22dfc35f82210e2a019c112874f146a2724121825511262f743e185e5153a22f2121c0e9022a08840788b7f0e9e08943f2835508ba36041218e818c9637723f2ca350d7e019c07888910e2a27245ee89cf12461f9445e475d84321d7422e4b7f946a27245bf4b97972e1e6273fc74b1ae92dd61f28b749ab71eb46ad4bb59a6a193a4f4c45d1bdd1bbe1a086eb86a6246a192c08f08fa134a184ce4f1bc623c46fb8b4316a21bac59386f313d237c4525878885b30cf4192830905b217045da86ee96af22445ab4e7d876600d41cf8a8d146939ee1d9839e9cf3277472e4e7592a227c2738c74f044a253a735ca3301e20b842bc4e6587661bb272dcb3306c616f2345c68b0ae9253e24a84a512ca0fcc4a74e51948204446f44e399456306c19f4b5d946601fc037895107ba2d7270ec6c10d5207125fdc0df17f5383e3e18b609bc3119c4f1464d946e0dfc3264ddb947636b410c4db78192008c0554dad8412190a22cc9eb08b11ef651d8cb90f7934ce08c81c29a5731a43c286068f732b0c693422f87fa08bc28441e383c61ee2594c329065a29320b4c16910f526ee51a85f113750dce1b989e696132c246f548dd917a29aa46dc8db11ba24546c94927985e1b9a470cb6d11be364c5718b288a2f28f438889270a2d172e2e58d0a8f232d5c3d683e111c1181e6388d248a2f1e4451e407580ea020405b86070a2d343651882f30185334e6698a3899d3331c66e4cdf94960dba640cd870baf1cf469545d198fa31fc2e885d7149d30de0378a350d5630c421485230c35130e21a84c2917322e415a487d8d5621f215bc2b70f052e9e6f58ded04da320471c45718ae228ca5cbc1650f452d9e3a787a094431db45104ad5946a17cc36347959bd609b46f647918f222b543ca4b5b8a4a15ea591cca312512c2671c8dec95bf31043a28528954702345184a49918e1cac540487d885e282236dc9510a4a27b207ac84b0e8d039e07380f48bbb034c2ee8d0d02dd068e24e89a080e3068c038457187ca15c20b5ca97194621ec617816b186e28d443e86db19ee14a4002816e896712cc6d640f381ce03ca4f2c72f13ca25843f042fb94661aa453a42f5946a1aa40f942f385e60bd417d8b0e8e67086c3994a2786822a4c60646f198fe31f46678cd119ee19843784a11947a0d8c6828a110a3603bc1a24a11947a081469948e195de1df2399c21f0d8d1a462928b5c8c0b33dc302468b95be15ba15dc79905761e8233fca4102321dba339c2350c81025604180951379194e51983e514e918162948a3706ca31041a2453f8f8605f451d44659276289a182c305161d07560ea839a88b728f407482c886df1e241b289e686d328d44dc84350c3d0b6e35f806795f60c52009c479002501263c5863b035d004e0098a36805b28f410282ed19bd004e23e8089005a28fc009868b011e1a5408c8475146207ec51a8215147a0c7c18a8e03065208ac515878b1836074c0e680311236015c3da8067009229341b48652811300b451f8a3702f60dfc3488a3103d608d451a8641147a02241aa880b020600fe232891a805b1a2c34a847908ea259401689dd093a00fc23c847502321a54345802d045208ac24e89dd1bb6060c16d80890b0a28d216dca3d063e190416d8314807f18144d18341161a14dc47080f112a628f418f853e805b1cbc01f896508ea11e433f86910e9e0dbc45687a500590dbe23e822b04521cbc4b28a3108ea11e4345808f0d2a04644ee849d0a0a376c51b87d70a6e0a1c515878b15b6022429d828f051207343028a3d125a2a043208a7f14e60df4508402d8e5e25944ee849d0a0a29243eb85370059004e1158012835b11746a34013835a004c48d81191c061dbc23a8479146e03a408c8a2b15ae33a45fe41ad947a004c04480c586aa246a044c47508f20222009c08f146211d423c8365018a11f4047847508f21a2c33986950e66004a062ca3f12ca28dc0f58057005222b439785050a6214dc24e867913ba00b2044ca9315b614ec551402d8a7618f2009c23700260044518801b0032046451b81eb03f628ac02b8089018a00b451a8b5b08b6019c0e981cd07660dbc18f8343149a06b42498e710fd11cce11b801303062c24591847d046e023c1ae8a371462046439981fb00ae073403386449647297c51b4b0988fa023c11b8a31023228dc39981fb00ae29940e981cd00ce0d74526832906292a8e3948aa28e07012402887b48ca718cc6db403f807e28da25ec9510e05125e5778780807f00fc035c177035d00fe035868b0d2a28d423c847506de00fc51f811906e30c7c6f4436f947a08564db88851345084e115803080d71a2c3398a3500d608d41208a3b086a26e430d80f101c6246a035c03f147e023c5188119097a07ec0f481cb039a074c198810106fe) (ReplayFast.packedGroup 6 0x292458182191b8a083c0268cbb147a088439e8d73045208ac3a78d87185e22cc20380ad1bb20cfc02b87b519460ecc65882570c3e186c5bd86d90cbe03c46548553058a391c18d831f0d7e0c5c5618cad146631545d38d2707ca2a5c04e85730efa19bc13c820c81db28ec58f8891086a11fc4b283c8809b11e43a787e51ab202244cb8a41044229244ba8a3d133226043978475093a2b2c4ee8e2b14660f9411180f1056603b402685710d8e26442bc806709320b343b3821f0c4e057c3cf422384a60b12070c74f0e5a35341a0408988f227740448a3511ba353429d40899b9211f40708d5908ea11e456589dd011e022451a8a37147a290411a89750c820df4539836314be1d3c1a0849d160614ec5248721135a1cbc4d789b30432083c139872f12c222a411189e484e709f419e837b04e622b45a482870512293418187d684e714ec51e872f093a161c6cd8a1707fe114c1ca886104e62c544b2867884fb14ec3a7872f0a6a165c44d855084a70c4456c89da844724ec15a421994fe300c582420f92b624c433c420d8e5e223415182b512c203aa044c0e1148228f43978a311596023c0448a37045208ac1aa833f046a0d8c02b8975041d022651b872f13ba08344168a41045208ac1aa833f146225d402b8088841f261452f87b50766186c1088965131d08366ac847508f212744ee8a35041a2904114822b06aa0cfc02c8089030228da106c1e70a5a28120f3c72f02b3285c3a7894e81d714d4527895b0f450226520808f00ca11f40708235115a0a1c44d88a90546277423a8479093a26b4114822b06aa0cfc51a89b3147a0d8c110874f14622b2c32087030f6a0ecc1298089146a0f9428c8545096e1fa413e8596811328cc6eb808912ca29fc59a82d7030a19e40148a1081c311e423a8a3b093a2e0a062c1311871027e4ba8a5e813b2db446d8ae311d2364c6d4866c80cb2594032406984523622032c09d09622904062872f13ba023c03480eb063a1afc5188d5900ca0564456886d1aae28ec3e7809f063a28c404780691ab2056443688ad1aae28ec35f84670e9e356a04fc831036a2a4c04f80e082e702fc51b4159905a056415a40e192b203842338341036a20c20acc1b51525055e6ab8a3a80cb0274032815905c1041636282d881d7023c520872f096201a4032809d01d627743a7810509621f3c56d410594760a4411a864b142e055c397882d036a08a41128d890f320ad46f381050a0a127467141578f4a055c2ac83cd0cca05666ff8a3482af08944f9414385c203c458d8ad5146a183c311410988be041a04fc7ad092a119c5da8cb880d31f743ea853f0f86042429d8a3b020a0a44325879880cb02742588a41018a1cbc07589dd011e0c7c04f817318a2259410c88ad1152226c3a7848f1462355c51d82210f9e1acc1128e03062a08ac48d80e900ca28c418f8347069a2ff408182dd160e1f8c6d082cb12620c341858a4f08be15f40ab8159078d01961518c5900ca0c7c18a8b3306920d6c5fe8a3502060b742f987e314860cac19a815903cd01960a180e9063e38ac165806505aa01a4106820f067628dc4ba8d0106b20df419c42198e5e277404f882d036a12c40628a4101d62a4c111414399962a1c4da409f8962134204ec4b109a2290451980eb091e29040628a3302e60894047831f08b622b43a78a311aae28ec4ee80eb09222594258872f1c060c54110822b1236086407482090f9e052404e8a33063e28ec10c8209068e0d345fe810305ba2c1c3f182cb1272119451a8685163e0f2204ec287054617e45178ddb17ba20f40d9834f068204142e6814f013a027c0a144d18fba1f543e1853b147604144b28a311af230ca22dc74f13ba29040628a33096203ac111c2250e5e20b40da8965063e1e6415a81050a6212741a083d112a6088c17888e50412116c48d44919aae32e451d448f822a246a111c07f0e9e1f920b9c0c5148212c407589dd140e123c248889d14de3754268849d06ae37240b9831f12aa019c104872f166623b460e82cd044619c629882b489630d5452080eb12350ad65cb82b4818b290407580c50962265c51e872f14822774338882d142e06d43a782250e5a0d0408284a50f5a1e9c14b8a348ce319c42588a07148222b45188d57130228f445e8a3b18961cbc4ee874f0442089438a89c50d0a25946ad46718962281c51e872f148203ac4ee8671115a28c46ab8a3b123625445198965022a090c51b8975135229aa338c4b1132e29043388999130208944b2872f13ba28f445e874f142e2e5c45c89230e662482535cdbf0f7512c651e88bd13ba12c43e18b1c8d0b1f0c1a784671b32072441844b1948203ac0628a3b147a023c25887dd0faa14fc29d82911d0112c645e89dd14d628d2083c3c7115a2c82075c74f148208842588a31020a03ac083824116fe28ec3e1808f044a1cbc51a85f313722c7c6ee8965115a0a8c3258d81144a34ec2988a371b16015c1d9809904ae1a140618e3299ff28d451986a90a3e188c12e857889630d4c24e824116fe28ec4ee808f19fe26045208b0309620d0415182250e5e28ec3e189650a6e118c4a982591b0228d2258ccff13020d4c24e8b7f14761f0c5818341096234d451a8d5908c614544a74d81963e0f242f24cff86a612745bf8a3b17071f0c4ee8b1d963a))) (q (q (ReplayFast.packedGroup 6 0x2a8c34c49879976330c494852c8bb7176c3c449699bd609c46f647379ace32ec51b8ca311c605ac39b8d1484a7308412987a48a7f35ec29f45dd9a2e177422d47df9a2e1f7a4b0cd171a89176e2ed8b08898305342604637954218dc43e453f8a7e165a4a9c51f011124c665d8cc3146e336429682531253328c68a486d9b8a2b9a261ca330a4a21b2098c14d0262130a48ac4f910f923ee2928dfa898304c426041b7836e1fa2422cd111cde211214bc0d701b6037c14b48e397c6100c6518cad198628d4518816b1a9e22fe06a81aa818f28c402a80c70bcd006e00d80191462117c03c8986805f1f54140402b805600bc05f487998d2199440988788ecf1d9c51c46f38de6390227ecb95154213f45f347df99861e923b2cdc11475066e0c2819a82c728cc18f81628e6f034c0b7472b8d562cfa261c6ab098519d6551808f0bf919a627c842f096d180e3018a3b06c619a40ab8671947e03b2301ca350c0619ae11087490fb21c244dc8e1116ae119a334ca350c060c2e11087490fb208d451d8709046a28ec4dc830a8c07180c0ab80b7947e02dc51b8241147228fc51a83a7185502de51b80b7013d0abe4ba82af05662b5c39b43a7874e28ca301c7d902ae17fe51f8a3706fe05ec3398a3b0e122d6451a43a78d5237fa185ca3b16ae378205bc07f013602dc59983630bfe19b216bc6bf1bd10ae651a85f3041d003e007891d01c50a9e5ba86028503221c16b415782ae1f3c51d8235146e0a04142c7490d750a0651e820d86c6027a0abc07f016e0a04518820d02ad0a0629d872b118e1d243f3420d850a0a0439588c712ca28dc0bd8357054e238c36082210f9e0ce451d83a70572277419d88ad0a6202346698d57041a2b1c3cf805713bd0a9e110804d050a0a0439588c712ca28dc0bd83570f9e0c2c19c8705147628f411a864115460ae45b289eb067622b444b82910456040c298834f054e08345ba879f1466277c02b8a9c854f1b0433a866b0cd21ac445f878a82af055c153420d8eca0832153c7df1472013451a85f3044e260435588c7067614c44b289dd0e560a04153867114691f7e3a4831c8ce30ce462d834e874f25944ee833b113a19c20abca31118e1cac1d388ad02ae227404d8d57079228ea0abc7df0f86055a1d3ca39009a259439588fb07e60e9c46385a106750e9e48a8997133e263c2c983a6922b231c39582b891f725942a7c72b0a110ae64b28d9b0a9e0cec33c8531057123b651c85f312f523962328d1501a6305a471ca39189204b453b470b92ca310a35dc70b0d7523762ae8e431465236e44889b4917f25a451948b98dfa22ce6958c568ccb31a433245979ac6165c1c9c9151b1d0c1e158834e834f069c183839290f3345c4cd845a90db28cc4a8857090c3246c520482d8102026c3048d388fcb28fc3f1833d17c91e9665184d1197634520a3c14719791e3e44e82b48efb27ac1bf87e08ecf013461146f38de60dbc6f847639a4a2a44201475b8a762682396c42908ea12e2381c95114291bf62018be28d4f28dc48e8d9e8d23001455f45d3907e17242e9464d82fe1932155ca3312a20aaa345c6b90ca50aae1ee82aa8d0b227473f423f847e2b1c669468380b228c451b81eb02f61b9233bc3310f1d19be4f5837f1cb919b66378a3a8807100c6928611151e359a332c27318e218446958c571acd17e62fc8a3a8c1f28cc62a8785196917e638a89c90cee26fa2f1cafd04f9173624884af04f9154e13985528b2f36ac644457d9b56325a2bdcdab11c515e66d48c968a7f2dbc6ca452d99b63062268ccdb1a1512f637e8cb089631bf465940ad8dfa02b2203c407196112be2038cb28923101c056448f952e21c2232ca9710f5116e54b8cae88a730bc459440388062daa024c0770091010e36a804285bb254416e42cd81b60b32019c0331cf90ffe3b18b22879b1d6c5194117822e38e21e4c0b714590f1e6418a38872b1d8c494437d816e2c321bdc5590d8a1a9c35140e1911a038204ec8c901390d362578a4081df03bc7354349813630da1a3c4bd14790cf62328a3e8677276c51f433981720f2218ec07f0fc908be57d822e80eb231403a430b8e9233b2181c74d18190b8606b8bfa85bb14944918715139223ea16cc55914b22d6a16bc74b10f10b3652c851f0af50aae51986a90d2109f65bd827c85130744699427d8f723052139c4031165094e67b80210bc62b7a111c68b146508663978d9a841f28d421a8b1882bf38f44758b43166e2ea2070c7a909ee0e02044cbdf1465019642081dd0c9d0136520804d13ba019423a8479093a022429d83411ab21cbc565808f02be2ae451d823504422a4c3f280e112ca276c2c98531144a08363b387690efa1eb424a82ab106207740e484b682bf11e423a8089068214ec24e815f009a1a0c4ee847508f2127434780890a7626b4599823501d9057e55c8a3a81db027c51b40e18e5e0a8c3b2855081131594026ca4108ea11e41158089009a28d204ec53713b5022611a848d14760d5445f404d946e02244cc899713021d3c6ac872f159603b4520806508fa25d4047847508f228c40448999132e038451e8a730d2a339450189fd13021d3c7378d59093a2f8c6fe8acb179a27741b1864114be0df4026822904560d5419f80570f6a0ecc30d821112ca1412026c3410e42) (ReplayFast.packedGroup 6 0x3960a08731044a02d401c80bd0be629a451f874f0f420aec1988111136a145c38a843501c9050651b80b5017a00e42f98a69022228fc1988221136a1d3c28b87c30e2a27240cb8bab12e619bc4628137982227a436640e58f521eb43e185f3139233ec24a8467139e285c286888f0a5e07c424940c1822228fc198831506460c640fd8cf903e502f605a8a37007208ac0fc8079044a039405e82431236123402b8d8b0a1e0266456864b01320302072c229146e02d41158a3f066204041bf806301c902d601c80b5146614943548b5d146e17cc5348615147e1f0c29289c90cde1c0a05ac039016a095409b40b5946614943548b5d007202d451b4137946614943548b5d186225440c340b58a4a272451f837f0c2a1c0a01cc079147600e451f80a1016a1df435787dd02fa30cc456850e816b0a4411a82250c96143a055c4a50b5e1e8a01ec49b0d2d00e609c80b5146e08ac0888a3b0be607ec19881f900f20c543a7831906461aec01c8239006209ec3be8355144e2b6c4e38059155a343401e40398d5600e201ec379125500e651d82910272044405a8d590c960cc44da8517136e17cc01c8aa71ce2264428e8ddd0e5500e651b8a3b0272044405a8ca315fa08ac114810f19ca3564110874f0d761cf4198831506460c646c385171c7639bc4db8e991ae617cc0fd8cbb1bb2371403c81371bfa3164619850b007a234c62b80ab1952110c68f8cad11be349c6618ae31326308448a8038826f26dc50389a3118a309205aca3b146e32dc09c810103f23944430847d002a003c3268d57026e02d42604139946602c63548559098502ae62b86fc807b28dc080829103f201e42928e2d028204e409f80ab0162130201ccdc51b9a00e46ef80b9061100e66f188f1168637147278dcd10da392c6ef894716a22ce4694401f946e00e401e801e81cb28dc0fc837f0202044419886a7123a015402b816501ca2c5a121c17f0485284604e8a26808328fc050804085bf11d416f44fd9b6213dc27e4a05937216524f2c4ff11c526d635f831486570c5c195831486d70d5407180f1053326e43e78bcf0681075618d836b0532075233bc0270ced26a62b08b2a85bb00b41a241e183c236e200fc01f15a907ce0fd8111066224ac18a832305e5061e0f9818705b9269e0568b7b194612f24c9cd731b0e1cf46aa44938d4a124a34dca3f0f9e28c42f9843515b622446cb80cf0186016434d855f093a2a4c0508b86814f2e1405349159af6320240ec323103923065bb89f0901b308440987f781aa13fc0d540e5867e0394071457d8af20e4c2be44ff97f213fc5fb4131912204c40a24725892a1c941a746539b0e363432942e199a20b84667470392a21c0c51f47839476119c0b347038e06141c178892a8b1f28cc2ac858f01111df645e8e788ec7269c4f580628ca71cf46b1451794820bd6198834c85bb2724354852505ea264416e44c1866204440b042dd91820b721bbc37706b1059e21687c5155d05963cb8166817b02f4026413196ae1c2456d40bd946e17cc0b287c31372224409884350d5602f423f4165946e28ec2f980bd809a028408082350b561aac1fe8a41066224bc04f8315045225d459983630d7e28f455388bd0a2e28c40fc84c102c2194c09b89a88143028423a8479017a28fc0b285f3093a079e4ee8bfe82cb028451f804c8143028451b415593721f0c40640a1814216ac52085f3125e02f451f87cf137210d435583fd0e5e29a43e189dd147a2ffc4648a3103f205545188891086a26f46cb8079019e041a0aaca33069a0c7c5c28155144e32f40a483e70c5902860f385f307fa02f44488131148216ac4978a31147e08943b180790d561cbc51881f907fa1f0c4ee810701421e0c0b241e7947a079a3b1ca31137a28cc6808e0313b625943a7808b00ae05442f489b9115a24542ca89f28e5722f429d8e788d3b0f9473a45a79a8a1e9205ec0bd03cf28fc3978965147e169c58389dc817b26d451e80bd148211d451b85ab0be20d4c355891b01d224940b2c59d0d2d02f61fe8dd9136a17c42148a3d1c7a059474c8a3f08ea28c45f187db0b5629044978d591b0e1de46b98763146e07e47378dc51c9a315420180bd147e27740f340bd88ea17c43ed89c700b22f8c1398a37084a11f46fe873d0d5622b44548817132602f46f68ce50d3a1cac3fb89fd09f91d8e5208a3f13ba1cbc35583a7063e019c51187e90997096410d87e282cb059451b430798e21d8a0b2ca3d148228c44da835308ea16ac2f889db146605944ca897082cb26d41a984750b5617c44978a3b1ab21f6c4ed8a330e9e109451f89dd08fa1cbc1d381650d7e169c2654165892a08841f28363046a1aac3bf89750c8216bc3be8165060d276e680891a8983022c11a86ab07fa246c65b80570f6a0ecc2608a09069e13e42f449c5929a15ca4daca3f12ca26d446488c7144d26d62d383d091c308746a5478382f61e0a3efccbb0fbd090e12180e28fef347c2e68d2711c11e0e0f48aa303951abe2f98a070d5d06b668b8986816702cc2ca81ac82cb05340b283e1172e1e0c4568c330fed268611a89a0935b37146b149a186c629923c1c209040e1e0a4cfcca50af91c5e35589fd13661c5a153c89705220a9a070c89b01c111f623e899e8ecb28ec3e18764933f281c017498f811e)) (q (ReplayFast.packedGroup 6 0x1aa43978e6f1bfa38f451d8dc5196e08346ab8ae31bb2246c6c48e4d0542328c007832b024232b405580f119ca330c3d687a71a4e14a44c98c210b3a35ec5a18c811b9a377c2b88b51189a241419a8e610bd638944c28a16866b399c5788389116a344c7318e531c822cec1d3878884ef1a441a2414f947628cc354856107aa17742f2412b946e28c400f872f13ba1f0c3a78039147a1de40be8a331b360cd441d883f0d661d3c00f804d0be629043978a370256053c4978a0304ee03aa19ac3a7055f285c15a89cd12b2019a0beca41146201e408889db18a225941a6832b00ae09040c0817d066a29cc587416d83f201e461680991b11053e4ba8229185a36244dc8e6500e504a6182814e8247130c45a40f9871224142e9856b1c99031e59d8af11c822952060ce410b5d0186233834f15da1d1a00fc039147a290451f8331146e376451881f90202145c62a844317c6100c2578553003e28ec1128d870eda370c2b58e4f1cde37f471e87791ae61cf406380611bd208a411580c10f862d844f58d1f0f622c0415988df15c623a45a188f90a1a2bcc2618af11cce31345a889ff1326349c6728a2b124a116448d40c99b0e1cf446f40c7948200e451e8a3f0a2e28cc00f8a3b044a1de439e8d73146e376462a844317c6100c25785531b0e1db46e186a90ad6393c7378dfd1c7a01846f482d70e9e25642f98a0313fa1f0c4dc80c1018e2c0446f8ae311d22d0c47c850d116a130c5788e67189a2d444ff89931a4e339434985dd1aca2c92063c443018d03061158a3f06620dfc157873880c3393c01c8a3d147e15ac6fe8e3d003e28ec3b68a41146e37646e18517044a361c3bc873d1ae631542218be3080612bc2a9812719ca32a446f8ae311d22d0c47c8123146201e473782291236015c00d80610a1a03042218be3018f100c68f40c1916a349c26189930c6101860948a3f02020cc41bf891d185a018c02380f8803f35645208a37147e28c40fc807900c200e451e89b90f86040406085f30a2e28cc3548331041a03245b084c113d612d407c873106ce35a4063801f115a0ff428f849516cd039e6f58ded13ce09c4136816c80c329045188dd9146e28fc0fd81f900f22f8c01c8a3d0202371406082910a2e15ac1988e4f1cde37f471e8779041a328c2e3812703e607546f4832b123605dc3fe80e705661ec40cb89eb06f21cc40f08b0f053a31645b480bf155a08e4013805910620d1413680611b49171e62a8403195a32ec6618d870e7a35cc22184af0aa62b0c58088df15c63394693899302be37346408d7b18420e9c620836f0e05057e2ce8ddf168615c447c8b510a1a31345798e670b8d030651f80c102be28dc01c8a3d0a2e28cc35485f301931f0c1b28a410a2e28cc1988a31003601e4064802700b202fc2ac88ad0bba119c4d8864e8e07110c20385530e7a35cc6c38ce50dfa32a456188df1a4e2b8c4c988e90d5f27fc353cb4316a219be47c8c4d0c9b14347338615916a171e57884c2818337140af8365007228f45208a3f0ef21cf46b989fd1406361c28b8c55088628cc354856b0662393c7378dfd1c7a28c45f18027080637642578553146e040400d81f9041a156402b8ac31602237c57180c111d22d0c47c850d116a130c5788e67189a2d444ff89931a4e3394093816184560584114891b1456171a060ca330f1203044a945e98ff61ffc50645dd946634fc55a8cfe8bb7278448045d993c239622e9cb27120116be5938e588b5737946fb459d9bc623ba2b8cde31bed124624888d28aa712445bd40ad815a2dea286ce9915e9130e74c8908854f225c4338286851b0a341534299853228d2260cb0b0ec5124e5f1873685b31aa416c448f9076174a166c0df05990b7e2f882de88b7100c2ee416782ce28ea1bec6b911f50aae46d8a3a80df01bc155432399c228e2184c82d14710206040837c857711e44d4427b84f6123a04ec09d147d09ee37e845a82bf09ec4dc85f3007228f45208a3f0ef2145c51986a91bfa28c451b820d02be3394093869303e61d3c115822905ae34fc48d8a2b0ffa03c458d89910ff623320afcd87147a28fc3bc873d0a2e3154221849117c6100c2578b7b1ae6328c5618b0111be32b474c8dd90eda17cc51986a91cde349c61a8d2d02be15e46408d7b1976330c61084351a6e06ac2ac802d0d7e330213dc039147a290451f851714661aa4518827b19ca049c349822b04520b5c51b8a2b03e6246c32880f10ae109ee01c8a3d147e145c62a844309222f8c20184af16f637646e289fd140629043bc873d1ae6361c51986a91cde37f465488df15c628dc1068e9907ca2b0c693899302be156412a420d846a083212aca33147a37ac6f68b3906e6279c424864901ae05942b980ef04871afc28d404983a201220f9c23714b904860bd81e9024236e20c3ca310192009c083409980ae02646c5417d946217a406183fd1af105966f58ded0f1221443154039807229020a0c5531a4904de57188ea81cb22b444e8d5681831e242ec85da817b35cc48a4039807228c205ac9750ce500e651b80b5045608a4087874f007202f42f98a69147e08841988111136a03043558ccd093e16ac2ce87f4818328dc01c89c9016a02f42f98a69044203940608a3f066204444da874f0e2a01e445680c300ae246c1aa8595026d) (ReplayFast.packedGroup 6 0x246c02c80e90fd620c43f887ed14f5019e19c834e80bb28cc51e831f0222029c3254043807228f45188079003622b400f800f13ba01042f98bff1192010c28b869a80871aa401c8a3d146e28c400d88ad003e003c4ee80410f86383c4fe85f317fe232452082211372226c454822b0e9e37f471e805d163e010c518807903f235a46e18c550e5e27743e181871a3223243b68a41044208a43a78e6f092a032c066891b1946038c078892501ca1254397806705b623f44ac8061119903963cf83fd0176376402c87031062393423389591bd1038e24a872f0c460a641ee856113aa02244a682db04f21e7c52783ed057e340a067c249049638ac01840cd86a6054424e83fd07ba289416d89d4819723243e78d8906a6289a02ec6a9003e23244dc87c313ba17cc397803918660924125803100ba2104219864f03e2187a02ec05d0087147c021405d947a12542f48b1b058e235416288cd12b21fbc576870c808717742b082988083006c4568a41045608a45188079007228f451d8c33046e00c46c4832b01ca290401c8a3d045628ec00d88ad146230cc11b82291b120cac0188355146e07e400f872f00f2277411c81871ad21d3c2f980410a2e0c7c4b281db01d2294c28d8d05060a1f8406180bf118e01641fe8adb05762aca020ca37146201e40fc801b115a007c4ee8a3b186608e43a78c5500820e9c24a80cd18aa01043548a37146207e400f872f00f2003c4ee8a3b1482006c4568c330472061c01c822b006237646e28d69113622a43a785f31bfa125402e8c550082290411084951b8a361c39e8d7317c609cc114822b007228f451b8a311476328c203855308062b0c58088df15c632b403c81f9003622b46b4801f0e5e003c4ee8c330472061c68c82371b120cac01880fb1bb239bc6fe8e3d1666032c078861701c624946688ce51a4e264c2ce8b43019e062c0c48cbb05f2330c6108d7b190237346ef857116a2174c28688b509862bc47338c4d0b5e393472086491bd2010c09240cb98aa0104354801f0e9e12542c780ca80bb2c2c4d289fd00ba03c407180e7199e335c0c4895b182602ea073cdfd007238f45208a37146228ec6ec8dc51b0e088439e8d7317c609cc114822b147a328c203855308062b0c58088df15c6006c4568c33006208dc4928ce51a4e264c2ce8b4301c6010424a8cad00f207e46b4801f0e5e003c4ee8239030e34646c4832b01f639bc067818b031232ec17c8cc3184235ec6408dcd1bbe15c45a885d30a1a22d42618af11cce31342d78e4d1c8219246f48b3b06360dbc073810a80bb27f45208221092a315451e8d19045208dc6c4822b0062328c7378e3d15aa0b0402e874f0b1e241c512405d9c9a03ac6f5824700b903ae3818a2b0d2603cc04483450c562eb2066c64f00b20332072ca33063e0d340ed80e914a6146c0948148819f28dc518807903f2006c456801f0e9e033605d83fd0197259451240ab9c82176c2d78a550133143430a405d9bd60dbc0b28373048a0f8c02e86bf0445010e59d810b0636039a020c6a9007228f451b8a3100f207e400d88ad1ad2007c397800f13ba28ec5208c330472061c68c8229046e36241158031194637646e282210be639bc6fe8e3d01720dcc0208d870e7a35cc5f182731946101c2a9840315862c0446f8ae301720dcc4748b43035632b43548d190be607fc10587e901e224946728d27132627fc5a885d30a1a22d42618af11cce16bc7208b3b1bbe37346408d7b18421cfa020c64f00b207c40e480c30fd21bb406680cb01e22ccc49287031c9a07ec3248de9024a0b1c52d824506f2069a00dc043001e006c4dc87c30be6007c4ee8bff14821cbc3548041163e026408882290e9e23746c48353093a177424a84a507da1c9a04cc00f0036007c4ee8e0f13fa280c35487c3148208843a7801f13ba17cc3978d9b055e20fc41d851f01d619543114043801e007c4ee801b1c1e27f450187c30e9e1cbc51b8a3103f201e401c8a3d1466145c4b2834d0f4608bc3d581071b360ad4067883f03de23840218806808308843a78a171b361fe43f787f304ae2bba00dc74f003e27743978a3b003608e450b80410155006e0208a330d5200e451e8a3b05221d3c00f89dd0e5e03943ed87d90abe006c0a1804b04ce048441780990d5217cc0f881c90fd21464095409981321e8c16d83cb129d050e0728a41003e246c1aa812b9bba14ea020ca41007228f43a7851700820d32090c72f10a602aa00dc3a7007228f451d8291148208a46c4804b04ce28dc518805700360c4409380e50d5237646e282210e9e007c00789dd0e5e2f8c7378dfd0242214c4a74121905e39c465185f31c7a28f405c836703e20724368861f0fd225fc25080f10b8e081428d86471c9903963a7801f13ba1cbc50b80ab815602661d38494801f007c02689dd007228f451b817d14661aa4520872f146207e403c874f045208ac4ba8121115a03940b68d6914761f0c0c380990696123407d800f06d603cc0cc81430ac20f5413b40999482039451d89b90f8628dc4ba874f003e01342f98a330d5207e403c82a30132246c0a7836a8243048411a812b147504860958a41146e00e451e897514e628c403c8c5904521d3c00f89dd0be6361c3bc873d1ae62f8c139817d18aa100c25785531466347c58088df1976))))) (q (q (q (ReplayFast.packedGroup 6 0x116e1868a3c879728dc193cc3f14610c2646e8cd4819f390448c80cf0795055621a846702a90ade51e894b069e1c4415b428f988e1bc46a041598c722822090c28f03a60c9a066c5a70f0a1bc462b80cc807f356451a81210d5600fc51983e506060c341d38a41147a180c0ac8a35007e0c3451e8a33024215641f286ab08b618b41848a37134228ea22dc03f146604842ac8a35061a28f41d3805507a319cc1bf8a3682b328fc3b3804d0b322a8c4de8a27147610a411a8673097227ac151872f0a760562176c12705ad07fe31689f5159d066e73982db00bb1d3c512405594661aac51d835d086a22446a989b91ba62b3c0c9805c807f28d409085f30d5601540cd8a370be600fc1bf8a3d0ce628ec502419b947e2594397853107a216444c1878680ab04846ac8303146a17cc35581ff146a04842f986ab1ab200fc51e8a410c060c7c5188a3706fe19cc51d835d086a22443e189b9170a0d941f083f30a2e186c30f8145150a18b425b8adb059225740c9821105da19242dd8cc500aa066a0ffca3f146e02743b3804d148225943978157142214ec55189c7084a016424a874f1aea07fc3cf43ed86922e220ffc8ad13bd00fe23e83030d5629041558285046a0c3c51b8a5f06c228c40fd81ff0be61aac23a801315b6257471383550d3e040c0c2803e83ff308c551811903fd08fe551823383c61e343224121946a28dc6b68a330d7229045188cd311ba014c6ac873d1b0e339c6b98bcd08a635b430784af0aa632a446f8a3318aa28d451b83ed147e29041868a3d17c628c461d8c69124e116c6358d27186a34b451c8cd311ba02340df823f0f0a3934119864113d6376465181410b4e1e246bd80bd0afa27fc3a78dd91482055c71e85990f0a1ae45e68e6f092e03742178e550db237f457f8b51192631346e78ddf024237143e180651ba508ce51986b912ca28ec21a88910f8626e46e98aaf0466190c10183cd069e1cbc19c44978e5e125438586ee87db28dc51c8d59146a35b4519830d0d720f945208a3d134228ec21a88910f8626e404a8dd3072e2abc11986431462211c10188dd00a60f341a7849507e613ec1ba43d592ca398455088ff06710dd62a28a2512d607ba1aeca3b11221d92187c35d06ea0d6212dc7c304b61b3418789b4879739a452342ab947610d415543898e5e14c44ee8e3486d704641b5437784222d1a1b5c8dd16690556387815486972f3408388791a2e034e5fc8bf701a613e460b43358c6a28f218dc35d06ed06361f089cb031a125a186c68b14650c162148540860327fc0c5846485ff1b6c519416d82da38ea17cc9111ac10b1e37b85aa858337642ce42ab94761f0c155429f8b7e14842ac8dfa841b083451d424b915a0a7c15a412591d238f451e8aa10f66092a00bc0170ced039e71e81251479010e71e8dd90b3a2d0c6b98d7b1c9a28fc51e8d59017a373413c82bf1bbe397c7308b390b561f1c49d80e6808337146e680430082281c6fe40439b8a373423e8dfd00850afe6ec8e4d147e377c2d5829882fb100c6568bcd1986308426882e102f90aee203855282532fe45fb86d90a0204a2157c18b13fd0a6671e8b51189a2d0c51e86a7014e036c5c6427b8eba022213cc57d04831674353810b144227fa11fc241047d09de2b689c5149d03866348a3318ae249c07041219c7a28f42ce890b168638bc4828e41024229547298823148e37ac6f68b391cc6214c5c642638b562d4471e8a3d1c9a042c72f8c4d0f9a029a125cd630d5d038668a899b01c10926454896284730a14513422f96720bfa067ce41019e246431a8e6284472d4471e88eb16761d0c07c420d88ce2c9206ac0d515fd03865e680e11a29082e2e7841281c3287423288e501ba1b6204ccb3b0131031e2a580e08133026400fcd2f1c7605b400f40999c8217640c380c7013107fe0f1878d034f191459483148317035427f8372818f399c31a80c6831337ac6f6826d04e22ca2067c0cf147d061e2e989050c6a393a067ce4f019d05f636c846482db15ac5a041658b0228920b1cbe709fa223425d40f99c7a28f472085d914aa2bc426180f91169057e6e2810b029f373439e8ca482931274490414382061f920a0c72f12ca04ae3a783388253140c305412591d62cec5a180aa82432414530410b9bb216746ef85ab0d4d041e22988b881f712c456140eb817a346a073cc4d014d03960188262803b27fc010801d13cd029e482801f0a1a397c73088b5061a029c26140e3947205dc60740cf920a245a066c27b1841017e51f810106fe1ce4031805e81971cf42bc40c79c9e28fc7338e691cbe39845258e5306021bca00dca33003625340f740bb93a2383a053c36f018d019e2978a8280bb1464044400f801e11f2021cdd902bd01064758d5d0d4d00e62018a910281003e5208225001d007e482864c803728cc6b2851f09660222007c01f13ba1cbc51b8a3103f201e45208039147a1d3c115801b115a35a402087c31372061c0218a330a2e04444b28163068a001402e80cf163e019c265800f007228f40218a330a2e007c3978a410be627740208965146201e451b81f90e9e088400d88ad1c1e1f0c6b481870222058c1a28005137208ac02e80cf163e019c51189fd113622a431186c10d4a029c4ee87ab03de14d449a8dae814f1e7c1fe81510176) (q (ReplayFast.packedGroup 6 0x376400e829e822f35cc6bd8d87186a09e2068ccbb198633643788986806705ac52283fe8027019400b8a35064e005c0328a350606004c1928e4e802728c41178a35044a361c6b9845318ae1bf425785531a3e2c0439e88df197628dc6518be3055e30d4696822f18ae28dc65d86fd08a6347c51a8a311946005c0328a3317c60abc2fc82251b0e07ec73789b70be61aac6fe8d73063205f46728aa3002604640f1878b03d6018c0e9874f045608a401982f7128e0a740688b68806700cc4db80650be61aac4488715041e0da42ca8b57056e14e2019c3011546046408b8353046e00ca180cdc51c76264c18043199ae628c41178a33002e019451a85f9044a361c62b8a3719761bf42298d1f19462f8c1578c35050a39bc4db85f30d5637f43a7822b0452006471d8319022a00c402f4327947e1614181872a864b161439543018dfa32b46618dd90b3a1a9c4ff8deb1bda1db438f884d0c0a0b045e6803f0d4e0c046a742799bb2320413c417d99762f3462b86fd195a330c51b8a331842172c0be873b01b222fa18cc2290456306c018891b01160d4c019cd23006608e200cc0bd019635cc6bd8dd904f2006472f8e61149637144a287150f8637bc5ab834e855f2f3437e8cad1986336429687f708c90a7e6ec859d179a00fc35382af07fd0a365f18cbb179a249c6518d15146e27941ca422f80ca1564358829f12a20f9451a8b7706fa170c3a789f081330f94143874f0519007e6e280bd1b9a0b1c1608b511086007c00cc2c1168637646b98d7b017a37341638ddf045e2d4400c827919be0262117c2c716a237646ef82c1168609e4117809880cb28d40328887079628cc35c83e5060a35643a58a37063228dc51c8065146207ac23d8887079628cc35c83e5060a35643a58545071a1f541928ad1061210bc55884f709ea080c0ee852f0c9d0c665ba8b2d061215741918a30861328cc35c8053113a1d2c24a86850aa22aec39484cf0682146436742ff820e2b0206acbe31462008406a40d3979a034a0aac155069d0ade448815483372f3440685a681a7033406985a680cb066c6fe84b319ce28e400b8d7308a635646c3873d148239bc1e58a3318aa183c35c8785095e154c65488df146e0adc6938c351a5a28c41918c3b15a231a402989271a2e376417f89dd02821e240328dc5132627fc1118ddf1b9a02f465185a685ff31544938a330e7a361c6b984530c1e12bc2a98ca911be30d469687851c7a28fc727856b05861f7a032c6b9086a22443e18dd302aa01941a742c39ae6361c61a8d7b017a09e215bc4531a3d00fe6e28d7b0a7e00fa0cdca37033506860868860833728c40afcc3f064628cc2ae82fe807f363c0af40178336005c0d0803f054728dc4c08aeb132a096c1bf85950ce628ea12dca3f0a620cea0cdca3d146a005c0d0803f030f26dc2f9899506e9005e51a81a10d5600fc5208017030e26045758997132a262c6ac86030336063411a8673146e0dfc51f833b1422259408183530852109424a823f0e9e08a4115894f144a2a7415185a10cea28ca11fc4b9028a0f941a78a330d860c7c642851a8337005c5208d590c0600fc0d08aeb130228d433e84750d1e013456d8a3f07a21aac51d835d00aa10d444883e10a2e12dc1bb861a831b28ec1ae8435112205120c3ca41002e28d40d086ab007e2654155823506c628dc52f8a3f044a180c067ca110606259433c842911ce25da00bca41146a0684355803f147a28dc5018995131627f414282c302b228d401f81a114822bac4ca8a371406265c4c589fd147a0b0c18182850d560dfc00b872f0b0a25941a08353085237e450489770c7203c449081030d1a1a0c0c2869711ba2b5c48d4017946a0684355803f13022bac5208a3d146e0b0c2fc823500c628c418682850e9e08a402f8d591b0e1cf46b98bcd08a6290451e8a350bf208d451b8ca3057600fc0d08981140e280c575899513fa0b0c1868a31002e041c63480fb1602237c65d8cad1986393c3558c5d14be37f47378e3b019e036400287110e461e2454d82b7068e15444a48c5704b6226c66b84931b8a336405e865315c6373416082c716862d4447c8c4d1cce291c7318e531c822cec37b40cf9ab2361c39e8d73179a114c5208a3d146a17e411a8a3719460aec01f81a11302281c5018aeb13fa0b0c1868a31002e041c63480fb1602237c65d8cad1986393c3558c5d14be0d840fd831b1bfa39bc71d86d90baa0d3c1f083f3031a295c512819b1122223466b8afb05b2371466c831518ae2b8c4c98319047e249c1608ba719ca1f7c68a8b43017a311c6e68c93058e0be45a88c4d030e033c411844f17c5056651f8a110e5e10a40ac87d680c702e406e8c5a80bf04544aa808b06a6348c73d8a26802f0dfc0fc810106621e5c5698063002e017a161c28515d617e411a86ab011e2b6c51883550a3a2e2c1d98d231235068651a8a37058629041938a3307ca0c240d04375947a148c5be82610f0e2af43f542c389820f2c51983e5146a1ae45208a37007e262c4ca8997130228e46ac860303422374096812f091a03144d08a3f013a1cbc51887d7011a050431e88ad05461d3c48d849700ae19a459841a199a628c2062ca3307ca1ae451d8b5906ba2c7c21a88911ba6068427d80c519820f3455782c306e9130651a84b38796) (ReplayFast.packedGroup 6 0x19400b8dd9003a049427e887c808333943ef80bd0082373473082c702522d446a08c4d1926244405340eb8a1e226c4b28a030be61aac34a81410e9e1c945128a5710fa13d417340e788ea2b6c24e8a930e4102660098a3d0ad6089401f8065146a1aac00b8069140627f41d38a330ab203141f2859904823714229860f095e154c3c28c551cde28c439e8d871bfa35cc68f80e7044a1cf46c38d7308a6183c25785531a3e2c0446f8a31002600fc0328303002e28d451985990a761aac0348a0313fa0e9c2ac80c50e5e27743c28c5512ca39bc6fe8695137a371457180eb011a28cc1f2874f05da092c299822b013203c407e40eb98d2249c6ec81ad132627fc1118ddf1b9a0a3405e40e79602339446f8d2715c6264c152801700ca28d43558a3307ca16641208dc5179a183c2298d1f1a4e264c39e8d871ae612bc2a98b0111be2b8c51e856b17c60c0c29d83a70ab203143c28c551bb2039c51b81f913ba28cc1f28bf917ee1b6409487450a02140c13b89af10960e2c32781a900b203da073c9ff0e762d443ef80eb01cd0a966348927053f1f7c05e8dcd04930b1c5a880e70ded09063e7862d144d03f607e8030818b28cc1f28deb1bda1e2442488510b860fcc3d6841309f609da01fc013146a00fc51d8435002e26e44488dc3147a28fc2b58e4f00ca01a473782250e7a361c2f986ab1c7a37f46b9876d0f86031428b8c69020e03ec4d38b0111be2b8c12081458d2a0512120cce51a4e08be4c988eb03ff1a9c0b5cdd913fd05160a2847e818b28ec3e189b900ca020651983a70ab2031201fca31147e28dc0098a3d0ad6393c00b8e6f044a1cf46c38a351c7a37f46b980810a2e31a408380fb134e2c0446f816b044a1cf46c38d73147e005c0328013147a020428b8c69134e041c07d8b0111be0c7c5188a3703f632ec2b58e4f1cde0c0c51a8e3d1bfa046404681e30242044c18a878b027a06841158ca30652315c5c28135006232b44938dc518fa1e3466180d115c63454285803e82d733946938c351a5a2f8c05d81439af609e201fcd4f007d02060098a3d002e01945188225146a1aac71e8dfd14660e9c2ac81431bb2089439e8d871ae6114c30784af0aa6347c58088df1466004c51a806900ca1a544de8dc515c628c42ac8785074e315400b8e6f0d5638f451e8dfd17c60204634892702d6345c498414399ca2f8c6ec873d1b0e35cc5e684530c1e12bc2a98d1f1602237c6938c351a5a28cc3c28c55147e15ac7278e6f05861f7c493873b18d213fc36c8081056e3712040c73d1b0e35cc229860f095e154c68f8b0111be2b8c62a8cbb146e39bc117824080d301a403280171462004c51a822503fe050c4ee8e0f14761cbc51e831f12ca0c0c2f98081146e07ec51e89dd1c1e28ec18f8303023202340f181210226068407884630eb61bac24e4081844e11d424e875b0a6e084c040414393ba383c51d872f147a0c7c4b283030be602743ad853b118e127456d8be906a6109408c8861028203a440081430a35084e3cd892083ff01a40328017146a074e1818249053d02ee65d82ff1986308437881fe80d328dc05d845300d2041c257855318d2089439e8d87002e004c51a8d730426315c49382a5002628f405d8065044a005c51a867f0e9e0bdc112873d1b0e35cc2298069020e12bc2a980bb1462328c5618b0111be31a41098c57124e004c51a8cad01a230d46968065147e04640f58a3d011a072c0e9831f0226078c0fd81a1170a39bc0b542f78be628ec44889b9086a383c3e185950f7a33d440a8d74854b33946548be311be0d2c6358d27186a34b408b8ca301a5045e51e8a3f0ad6393c71e8dfd1cde045a109c2250e7a361c6b9845300d2041c257855318d203ec58088df002e01940098a3514620c0c51f80bb0d5617cc2ac898f027a33946938c351a5a39bc5f18785147a15ac7278e3d1bfa045c0ffccbb05fe330c6348ca3033504f61f281fb147a0c7c355811903c607ac08981cb03a604f40d08a3b112226e421a81fe834339b4109878c81770684112873d1b0e35cc5e6845300d2041c257855314661e146348c55124e345c6358b0111be06b461a8d2d002e01946fe80131c7a28d47278a3d147e15ac73785f317c605ac4dc8e0f01761acc4d189d9054a253431783ff022d05ae5188be3002628f451f856b1c9e08946c38e3d1bfa005c6b9816a8343089439e8d871ae6114c0348107095e154c519878518d231544938d1718d62c0446f81ad186a34b400b8dfd002638f451a8a311c9e28f451f856b1cde2f8c4de816b9b8a264c00e406980ca0c0c00b8013146a28f40348249053e05ac0888a3d06e105ae04e8a370eb605ac24e4069802628f451f8517146e089439e8d871ae6114c30784af0aa6347c58088df147e28c46ec8cbb0202005c0328013146a17cc5198be30ab239241d38c550d5638f451e8dfd034239bc1178c3505ee17cc4dc8e0f13461164152806905ad0bde6968dc504810a7e2f986ab14660f942ac85990eb614ec463849d16162b6c21489b3135e0dec25c888d04ed09064c98a330f0a2f343078c55147e15ac72782c104821a9c05e89ff03161e2439d8cc10fbe0bb4672422f99460aba0d0ca330ab20f94312896f05ae162a021cdc5147a145c7378042821b043448d416b86a6068200ec2c10d4e))) (q (q (ReplayFast.packedGroup 6 0x361c6b98a31003233946548be311be328c6568ac31a4e30d469680c31b8a007a061c3e5146a019435580130bea224421a89b913ea374c69d813118a5007e51f856b00ca356423e8dfd1c9e2f344c982c102161a9c6e680bd0b4e1cec0c5816a803328dc52080d4802f01946ac847d148228fc51b8a350e7a361c0098d73179a114c00c8517146231a408384af1946154c6568ac31602237c066874f1ab2019451f80190a2e041c51b8a41146a328c6568cbb19861cf46c38d7308a612bc2a98ac31602237c634830308fa37f47378e4f002617d406180e118ae33944938d27003e172c61a8c931af602f46968dcf0afa005a066cb4b0e8a00cc6728d2717c630d440980cd1a5a045a019c17702f2218200cc74f1ab21cf46c38d7308a6004c51a8065146e28f40618c570dfa12bc2a98d1f1602237c52089b71c7611f46fe8e6f1c9e08ac1148a2b19ca328c6938a3117c630d40be8d2d0031005e00b88910f2200ca070ca3701ab004c03540c387ca15644a8837d0b862302059cdc5132502665248e5b14fd021e1f68a3c80d322440aa40659482004c020ca39146e01aa01fc367085e0b7200fcbe301c231a462b8a33179a007c27f828e80672724059401f98ae2f8c5e68c6901c2035469840138026290200bcdc505f2007a009c06508fa019400b8a35044a00fc009801d94761f3c21a89b911220c0c2f986ab0e5e079c3e188c9093a190c5578adb04820b7c3ac8769102e1542009c03f00d2019451a85f30d5600cc0628cbb00ca089400b8033013a28dc726803f17c6004c51e801d00d239bc4fe8a0314621cf46c38a350be638f46fe8d7308a6010462b86fd095e347c2a98b0111be0264112873d1b0e35cc229804118ae1bf425785531a3e2c0446f8cbb00ca005c0198a371c9a00fc5f1801d00d239bc4fe8a031462004c51a8e3d147a37f40478aa3010e3394693810d186a31a469689270696330c2e58d7b018609e204cc141013231a4493834b01a2330c61a8d2d01ce01940098a3d146a005c2f98225146201a450189fd007e0074019809d146e0264634814118ae39345f18e6f1c7a37f46b98bcd0d2a030c65180e111c6050a073cce50b9635ec05e857d04f238f41608b4300ca0c0c00b809d17c6259451a8a3d179a398431b86d1025211d456d80211a8212743e78c931b8a373c4888262818b1cbc4b28531067616444be878681330c7c4b286ab0222028404c8d79021a0f9c11b80570f6a05443a783b302a6289432f81b681871aac27e863707c20fcc3d684130b9e058a020c065044a005c019809d146e393401f801d00d239bc4fe8a0314621cf46c38013146a1aac71e8a3d1bfa114c1f282411b8a0104672809918d2041c07d85cd1a4e237c4c98ae3058205043c481ff07ca1aac72f8e611aa213f45508937085e12dc44a8657020902664b286ab014235e40868353010e08dc02b8a930282030c15386690e49010600b8065002628d43558225007e00cc04e83e5048237143c28cbb146e39345f180691cde27f45018a310e7a361c71e8a3d1bfa35cc5e684530d2a050465187890576010405080ea808331a408380fb195a2c0466188df15c618dc11780fb035a336445f88128067089439e8d871ae6114c00e801700ca004c51e8517020e12bc2a98a31007e2f8c17f8c6b1602237c2b58e6f146a17cc71e8dfd146e32ec651804118ae03841578c351a5a0264672803301760b846bd80bd188e15f464982c11b9e2d0c1638b510ba6143445a84c315e2399c2d78e4105f2029e5028dc48067004c51e8a31002e00fc00e809919ca089439e8d871ae62f342298517020e12bc2a98be305fe31ac58088df146e32ec51a8ca30082315c1578c351a5a0384634831f0c6615ac7378dfd06de1d140198d7b017a15f41478c931b9e092204cca37063e046408981eb062a218402b8194808328dc112873d1b0e35cc229801d002e01940348013147a145c08384af0aa628c401f8be305fe31ac58088df0ad6259473789fd14060c0c51a86ab1bfa0f942ac859904823714571804119ca026469380bb0b720b344c980bd129a373458482488133005c0328013146a28c41128303003a28dc0208ce50e7a361c6b98bcd08a628f428b8107095e154c01f8be305fe31ac58088df0d560f942cc82411b8a2b8c3c28c69063e18cc2b58e6f1bfa0dbc3a28813035a264c14f4041811a04f200ec03f00ca28d43558a3307ca16641208a3b002e01940098a350d56089401f8a3307ca16641208dc5179a114c30784af0aa615643c283a718aa01a473789fd140628c439e8d871c7a28f46fe8d73018a2f8c65d8d1f01322c0472688df15c6007400b8065002628d43558225007e28cc1f285990482371439e8d871ae62f34229860f095e154c51e80691a3e2c0446f8ae3013239345f183030a761e141d38c5512ca39bc4fe8a030be638f46fe80a10a1e226c0758ce51a4e264c0208a3307ca0e9c3558e5f1cc213f45f389390d8a04142e084a90cae307a020c10b1b9a02f43ef873b17f22fdc36c85010c1a039c2d1897a803b31a449381ad13260b045a1804100ca28d43558a3307ca16641208dc50c1e114c68f878518aa31a449381ad13261cf46c38d73095e154c58088df15c639345f18a0313fa0e9c2ac80c51cde1a540a08d73186a371451a8e3d147a) (ReplayFast.packedGroup 6 0x35cc35481250ab21e1439e8e4f1b0e31a44d38c55074e110c69580fb1602237c51881f3194e03c42648789061a2f8c6b381ad186a016c0b28dfd022e2d444ff82b90165059623e8056816328f40584155946e29040b18a30814b1d842c1816480af28dc520808300ae08a41158d5f1461015e5208225148204b40978ad1146e020c1448a33146207ac0b18a3b1372015c3e18b1f0b321cbc3e7874f0452246c51583531c3a0d0402984950e15015e673812518d228dc520808305122f8c0a880571462058c6e18a3b025a04bc6fe8dd90eda05540bd848d16e2246c052807282ab31542218a330f0a181c2e680fb1a4e03246c38d8d0e7a358c03289ff16a20c340aa4163825a07cc48d4057948228dc04180571462025e0df8323035d015e51b8a41010604bc0968a3104fe0a0c114891b1456015c0398a99012e2cc2091cc3514a237644cf80e100de048a0aaca3f1c9e045a0a9c2091a79054665d8a3718d228cc62a81291ace094a099ca3307c6170c4f781328293359c07340ef947a28cc2ac878906de0f8c2e180ef0ae60bbc1214133826628ca0a1c3e305b1045e51e8e3d0ad6045a099c3e31b8d04c63ca896903121f4a094c66518d228cc62a87851ace3422092c00f01c729040938a37010629c407181ae82472d4408bcb43020904463408b60821b275c2e54105989a174c082410b96a232fc08540f78182028407b8e4d0ad60cd2085cddf1676210c05040f78bb60412050cd2f120a022c45a84c30132028407b8a28820b022c04c812281fb313404c40f782da38f2056c4bd015903d625880ac81d7029c25840e792c21e92070c9ff058e1db406240d58e7a016a069c5d110ba1752066c4670b9e123a063c13318ad03166e28cbe80df376403740c3818a28fa05dca350be62812053c66504e60c1a050ce691b4502667338da2811739bc28640879cde227a03fcd2d0b3901be2bd859c80cb2b8c2ce405b9a5a23a202acd1718d5010e0d38a40807f09dc5194039955609ea01bc389147d00d64b48ba6804301fc037401f90ea032200ec83b1136222c364401988ba2b6c2154017846e2552009c779002e004c51b817f0302218200bc017146e28d403286ab1ab2004c2fa801906062594298801d0066007c5208297074e0c7c4b283250a622774397802100b6246c01c835312760522010c31505aa00e200fc505018a11d4611401980ca28d400b80130bea029c0328a35002e0e9c00c8d59146228fc06d80d71542393c23e8dfd146e1cf46c3801308a639bc28b8033020e339465184af0bc62f8c56188df1a4e2b8c4c9801f136e01d41a48238803f38f40858dcd017a02ea00cc01700ca28d418186ab002617d451e8523136e021a00bca41146e004c00b8065146a356400c8975003900665208a37002625d40328303002e1cbc51a86ab002617d400f8a3303a60f942ac859913fa280c29d80210e922be45498adb0852109400c8759111a1d7c6608573069e17042b6860b01e9008600f8065002e28d41818a330b3214ec0e98a0313fa28dc00985f500d600846ac80170e5e259419c8a3307ca01941818a350d56004c2fa809b08ea10a46fc842500320f1c24a8d750e4a0d3c44686c50aaa205c30587750e8d00861818a330b3214ec2ac83e5064a28f44ee86ab093a0d044d28e5b063a292438289af04f61f042e085c5018e15b200fc74f179a114c00f8107095e154c63480171ab2019451a8303064a2f8c51889650e5e28dc39e8d87002617d46b98339006a393404e853b1cde01ac6728ca911be00dc6518cad1586349c61a8d2d004211d43c4847d1bfa10940348dc51bb20492010c49d0a0a28440d181e70cf2160465d831d0e0a27f45018dc5025231fc661834f0a52264c0b4819b06ce02f401040379ab21cf46c38bcd08a6007c08384af0aa635cc0098a37002e019451a803500d6339465488df1cde39343978965067231a45f18a250e4a1e9c1b386d90a52328c65d80fb10f2204c06981691a4e35ec05e8c350afa34b4010c2c1194601946ac847d1bfa005c51a8303064a38f451e8be30e7a361c6b98bcd188e324c6e782c702160a6468c89110042371422580c318ad00d61818325147a0c7c4ee8a3112ca1cbc2fa81fb007e0ff4115822900720b54178831500b62554018808b06a600d401b849d124214dc29d8341134a2924250827519e239da01fc303064a28f418f8633146207ec3978965067211f435585f50a1e28946bc8725115210bc01f84ad01e2146c16a8315045608a402d8955011600c401b82870052079473b4039947a0c7c4ee851b01e203a4231891b0a760d4c24e80990681007e3a78a371ab2005c0328a3506060c9451e847d1bfa2f8c4b2872f0e7a361c0098d73179a114c19c8e6f0a2e380c0508a250e4a08ac3d3836714561b642948ca319ca32ec01c8491080e32b45618ca91986349c46f8c21186a35ec05e8d2d0afa007c1608c5708ca311c6498dcf057d007e6ac80bd1ae635ec2be806508fa37f40618042803328d403286ab0e59005e0098a41002e25d451b4017947e28d403286ab002617d418180190e9e005a00cca3b0bf20d740c68891086a26e451e83e108ea12dc56781930aca015428b8b19042e08444d1867d079d005e22980170c1e12bc2a98a35061a28f471e8a330f0a31546ac8e6f0e7a)) (q (ReplayFast.packedGroup 6 0x37646fe8ce518d2315422187850c0e12bc49380551a4e1aa41d3873d1b0e38f4077812b168603f45a889ff044235cc61a899f14a21f7a095cdd91466003c520800518d2315422187850c0e03d4257805519ca349c00f873d1b0e016c61a8129844235ca02bc00514720e9c51989650b32015c54981b51bba161a07ece3d147a28fc727856b01f904966e28dd900c9048e0958123024a04a46348ce5148228fc2b580131c9e371451d892718aa315c24d8cbb13ae38a46108e3d16960b841b78dd91b962d0c47c808b013231345a889ff0442264a095cdc9021228d2094c00f146904960028a34824728d40028ce501ce1e1451986f1020f30844eb8cba81fb23e407e808a816702cc0b3403f80a600fa04fc7db08ea027a010c0b900410296002800f0149030600781068033290400c80128117030405a808a822f04c45204111800a23b2085c00514150426002822681a7001458840c1818222d2002c005002502b66518a35001e31a405640c5994628d40078c690979030626180b59482356400980191469027e3048424809333940248be2810f004c0848a34806f00dc04388590ba1021e01b80d2809b037406f874f04421a72007c00f002501262018c690f0a0522021cd871ae6237c024403790aa215c2ea400f800a003c51c4019803228c2010c0d912a2050a00cc021147e1cbc0028a39001e259404f89b913ba00642988a2311c22cbc19d87e307f2127412c89ba8033001451c8021147e027c0888a37008600dc3e1809d137217cc18184351122006451380b30f7900de0848005147228fc4b2872f013a04444ee804d010e0c7c3e18cb7123600dc1b1811701d20cf4165408793721f0c0848005147228cc1d385590d521acc58888ed05fa045c50181228043042401082211ae6010c51b8ca3063e0dfc05a8dc3013e1db465d8dd90e7a361c6fe80051472003c672810713ae021c59d8ddf197e294461082e119ee1f0c5c2835d086a22441b286490556042a043c1091bfa376404f876d044228dc021837f016a370c0028ce51472003c634810701f6349c4c989ff16a21cf46c389a71ae632a446f8dcb0ad6021c51b804306fe02d42fc40879c7a2d0c2e980c1013203147318a291c9e259439780bb06ba04aa010c043013e37643b68109146e0dfc05a8dc30e7a361c62a8443000a339451c800f146634ac2e688df1b9631a407d8d270d5215641d3856b1bfa04443e189b90d662c7c24a80211c7a2d0c3bc8d73132627fc5a880a50ba6294465f8ddf1676030404c8087116a21147318a291c9e16643b3804d140623b417e81238d8a0d0400d8166814b33940a88be2804328cc3548559074e0bec010852507c602243c18765014a389a021c09f147a048c22d809f147a272402185f8824717e401bca3f0e5e001451c89650b0a04246ab874f115a277401b8ddd08ba092a08bcd570e9e092a04fca370212001451c8a3b196e355c11a891b0e9e25d44568355022e0d8c320809f13d628fc4b2872f02f20e9c01b833d063e311208bc109147628dc65b891b06aa355c456874f147a26dc22d8043147e00dc0bc4043821228dc65b891b022a207411a89750636355c14e82a1000a28e41bf85f301fe010c56b819901e206943f58abd15a9044614286031479042e51e82cb02a60b2201fca331bd637b43c4884910a204cc1f18957007d04260028a3908f903160438845116902c6681834f141e223c30540578e5e1e641fc859913ba05b2024ca510e7a372c4c989ff021500165208005146e02c45208225009228cc2cc800500ae01342f98a4102ae0e9c17e8341018a0e9c5198599052208d43a78b6502f1031651d89b90f8610b44e98aaf016725943978783102e0fcc2844049946e00145208049016330f451840499482089402b8049003b28cc51d86b3074e1d3c3e189b90d52156458f8495041a10d41ef801d0b860fcc5578413144a20fc27d896b007d012651b8a3f000a015c014ca33134202c2002cd59000a28ec4dc80570be628dc5208083024a1f0c01489dd03ce2c2c08886950d2628c402481d1023200cc3c5404992ca28ec4dc8a33074e2ebc17e8783093900a651b8a41010602cc5208a37010601245208221024a31a462a84431a5603ec02b8785147e00a451e856b1c7a1cf46ec8e4f000a28ec3b68dc31b0e269c6b98b0111be372c5f18d67035a264c4ff8743020a2d4423e8dfc816728cc024c1d1023200cc08b40298556001651b8a41146207cc00281d102a900165208a3700ae02cc0928a31009238f451e8c6917c6199407d81f303d6020c0a0873d0e5e27744b28291134e32ec5198c55074e04a43c285991ace1e240d6887501921d3c11082290456246c6b98ac7145603cc6518d1502d237f40bc88ad113622a432587dd005228cc3548559074e28c44b285f30106329c07880890b8a170436b8991069e1c9400283fd08be05ca014ce4d021237646c38c3500b62d0c4ee80dd0a52353c5288123133e03843688b51005203dc02c8b3b0c9e377c42080c482130d3c392800507fa04220bcc72f13ba25946ee816d8a760ad20b4c7d50f1d0126192816300920082059ca37148202cc51981d1146205960f981558c76246a059c155146e29040418229045628ac05981d1022f1e2c51840b3948208a451b822b00ae28fc6ec81550ef2) (ReplayFast.packedGroup 6 0x28dc05f85e7053a0794036402d8e7a361c0028ce5001e31a406080f51952237c00f84b10026021c6ec8e3d052237f411b864b0aa21c8c2948ca31586349c61a8055168603f45a8802d14a2041a00fca3d00360fcc3d6801f01ae290400d8a3d063e021c002800f028228fc319836f18d2030425880f51bb238f46fe8ce50e7a361c1108d731952237c01e8087000a28e45208a3d003628c4009829100f2047408a8031050e0a843a78c591236012c1108141147e0d9418f81db170a2d5c28d8e6d04120bcc32482c500a228dc1288070807b37146e58b4301fa2d444ff89930f71007e3b7805c802f28f452080130522006c1ab87490e52007c3d683390aa21dbc00b864a803f1f640028a39007e001467280c51946003c51c80871482006c51e831f002628c403c80ad00ae2f8c3328ac31a4e0c0c03f86331bb2076c71e82911bfa1cf46348d871b8a007c10282071ae632a446f8993186a04945a180fd16a200b44ff8a511bd62ce43ca89e7049a05bc6db8a3701ce07640fd8d671cda031c08b401f8046007c4be89890036021c007800514720c0c0098a41147a28c465180c5015a015c03f87290fb21d241ab8dd9063e37f4672873d18d2361c033803d000a28e401189fd1406290400982910be6006c00788dd023a04544aa80310096192c1348551106e1eac3d488510c26293c2a185c90d8a0f3a01ec779062a35cc1968ca911be023c6938ac3014e2f8a00fc01b010e001451c83030026290451e8a3119460314056805700fe1ca43ec87491bb2008c4fe8a030d560a446fe85f319ca1f9c54087050a52019c5998e5b13a228dc65d81fb19d2349c00f808f11ba047408a80310c96154429a84a70d8a00f2047cdc5148228f418f863300f2076c71e82910ef2264c0928b4301fa2d444ff8deb022e279c12781d91b6d019e5208a3d063e019a03fca41147a1f6404d831f000a28e400989dd093a1f3c5248e5b00cf307411580e51235015e00c87d90e92026c6ec8023001e001451c83030d5629040438dfd0be6339439e8a3f1c9a030c0a0849d0f9e1c8465d878917c63714294822119d219946b98d271602275c610804280471cf46c3800519ca003c634801917c6199407a8087148228e418185f3021211d410a8a3d00462cd41108d731952237c00d831f06d61d3c4ae87290ede0ce42b2853b00fe38f46ec80eb1bfa328c5618d27186a01545a180fd16a200b45288123007f26e405d84670e123842016c99f01c1008e00c8a41001e001451c83030be6042423a80870036085451e831f00fe00fc3198e3d1bb22f8c33282731bfa339439e8c691b0e03ec2e68d2711be008c3bc8d73186a01545a180fd16a200b428a836f00ae27fa016c0871bfa0064520800f000a28e418185f3021211d400d8215147a0c7c03f8e3d0e7a37646c38ce517c6199413985cd11be31a407d8d270ef235cc61a8055168603f45a886ab1946083c0918dc514a2194c07040238e7a361c0028ce5001e00645f1866504e628e42e688df18d203ec69386c50daa290418185f3021211d400980870036085451e831f00fe126c355803f005a18cc71e8dd91bfa0d0429d8a9306ae1ca4058829500ce001451c8ae10daa0c0c2f9810908ea085451e831f0026128c24f808f052222b444d864b044208dc2a6878112aa0af401140678aa21e9c3d587a91a1e019c38b89570ee6315c61a892700aa1f7c5a18a51014a03f2058c729003214ec39e8d8711be393c5208a3d010e37f40028a390be6268c3e889ab136626bc6e28535194615440918221102a37b402140a5933e03845a8407f800a28e42f982150346012429d403f80260a4400c8a3f013a00fc0d14057800a28e43558d631b8a1f0c0cf82170571015602d807f0eda26b2015c0871bf9008e0098005147217cc084849b0d56042c34f80670dae28dc0c287171ad2255c1a280230056051a024ca3d0e5e27744b280051472027446484630a6e084a01fc0130fba14ec74040399946043200dc0b5000a28e40078a330ab21aa401c8a410e7a361c6728c6918aa110c3c286070b9a237c68f8d2705fa034c08880a5140e280c3628d8d1bfa376401f80d5061a38f45a180490282006c39e8d870285006e4ff8b5101ee2cec6ef80551466166429d89dd12ca001451c89fd140617cc3548559074e006c0f382210432193c24e889b087a1d3c05840559b8a32fc09440498e7a361c0028ce5001e31a462a844314661e143038a390ab21aa401c85cd11be347c69380a51b1a034c50181110d8a281c520803f1bb203546fe830d1c7a2d0c02b40398032021c009808f052204c4143830d014a00e40028a391bd637b41238245109a214c3e04039861a38f451e8049000a023c00982911466003c5208131050e1f746ec8dfd18d2315422187850c0e03d4257892700aa3394693801f0e7a361c6c680d51686015c0028a3908f211d4009849f1152226c51985f30d5215644ee85990346127456d89fd134a396c52489af0ada00e202bc0fd16a227fc0a14049861a001451c8a33001e015c51f8dd91bfa31a462a89270d520e9c71e80ef02562d0c07e8b5113fe05246518048829328cc0078a41000a33946348c5508861e1430384af124e0154693873d1b0e36340a1c99f025329440944131861a001451c8a33001e29044568057147e)))) (q (q (ReplayFast.packedGroup 6 0x4e51c811900250266457880480af0d4404c400b8016015a060c6e1001625ac4588a1e817f0d9c23440bb901228ea05ac265147502b61358a3a804b00941f48a32802f107400b8c0100f72fdc5fc84ea802f02b405d8be1002e02ec5f080ad00f602d45e98bbb081602941e0840507721bec2008b4d14c62d3a00bcbcd17a2005c05a407b976e01ec5dc40bb81762faa056c0bb17d902960528b9c814f28ec38a8893100500ee51b819d0dca0b9401d8648803f1e84252873105c5004e51c81d10381003e05f871b07320eac0598c29075a02b400f800f07520ed41db8c0917ee302c5db83bb082e2e445d2801317722fe45cd84c480272ecc5d08bb1178e2f640098bee803f029c5e0801f0e3902b600f8391015a2f645f8800f181502fe6338c6507461c1c059c41f017e02ec5f880b3015a2f6a05fcc0701762fac5f08c0517f229f45fb40bb81662f5c5ea83bb016b02c45de40b38162029c5e140b1881a0e840528b9e815f38644578e1a815b029c5e38411014a158a053c40f08122e84052cb99089a2e6a04fc88f1112293a04eca350a4a28d44db86bd0c41026623683d907a5023e034808b88d611b41a04087946a087c10d861c80ff16d403881b1069d01e60fa820309ad01c62d8821d0b6901b610d82310b6501a626c805d00cf13941a7405d89b2077426a405994721ac451c855908de1b4c2a34057914e1b845008a1e80ab1b4c371853d146d014626d8ab709b9013e2358422809b1c8c41a40499d5a0e1c757404387f6010a022c4d51592135a021c6d308de135201fc4b9159212da01eca330a66146428f8341069e1d44382877a80731d2401bc7290f3100d60278439147500b641a8af7106500ae1f187ad0efd008e4198359070628da010c23d04760cfa00fc00f1811006e27884f3149d0066025804480272f84057400f801e2fcc5f08017001e0ed41db8bf300262e8c5d98bc5001e0edc1d48bf300262fd45ec8bdb179a2f045d883bd1741005e5db8a791771004e5f08b9914da2e6a007c3bf071e0edc1da83a9075e0ec45e48bcb17722ecc5d18ba517362e4c5c08b73073a2d8c5af84cc800f1cd40034003882a000a004c3a5001100361548008800300040068002800b28d46ac8a410032004c51d87c30442004c51d800519ca003c693876d002e00ac6ec801a801f003c63480c101f5006e0098dc313261cf46c3800519ca35cc0078c69018203d465488df1b9627fc5a888f3137e03f200bc01b002e1d3c0028a390be6004c51d81e7120614c44dc801f1b6a27f450180211476001451c800f085a059c41d883f0b92199a010c005147217cc0098a3b03ce27743e7800f12ca257424e85b907f21c2c52b8b130f5207bc6d740178026006c0108005147228ec4dc801f0be6008c009801b000a28e451d80171b69008e557842d03ce232424e8a930e15005e0028a3913fa280c4b285f303ce119c066890f07e6005a010ca3b13722c7c24a401f922624342de401b802628ec4dc8005147200ac672800f18d228fc72687cf003e36d450189fd00361564110895d18ae35cc2168443155e00dc30380f51a4232a469380230026370c51d873d0eda0082011c00f18d2315c2218005147228ec6da8a0313fa26e42168aaf006e181c6728be31ace1f7a010cdd90085006e0028a39147e004c51d85f303ce008451f88c9000a28e40098a3b003e36d44fe8a03001e25944dc85f3152610b4557872f107620fc00d8a3f000a28e400785310b7218a42c8401b8f0602cc06683f30036274a010ca3f117a28f40098a3b003e39344dc802b163e0f54110800519ca003c6348be30cca03ec693801314761db407a88bd1c7a370c39e8d871ae632a446f8993026e2d0c47c808b013231345a8816a803f004c3e18a3a803719f42304017800a28e400785b30cf616da009ca41010e37f40028a390032006c672873d001e31a4181801700260c940608e4f1976269c07d8be31a4e30546ec801f01be03743c480691b8a0884026804318ae359c01c401f802e0a140028a390606004c0028a390d5617cc01089b7000a007c51c4021869e027c2178341073d007e03a83490681004e0078c69148a005c0028a390042315c22186070f5a0f841f9874f0032008c4fe8a030606021c6fe8ce500260c9452b8e4f01f617345f18d271ace37643ef87790f2200b4255801e805b1cf43c880431122371200fc20b1611005e520801b147a0c7c00981db1c7a001451c802313fa280c00783030d56021c1488dfd0be6339439e8c691b0e28c403c8dd9002e030407a84b1003e047408a8221006235cc3a7891b050e316465483530542237c1a0809d009218cc01687ab0f5e197c1b48ac31b8a349c4c98125168603f45a889ff12d2279c01a81710685007e3a7800514720c0c00b8a41003628f418f803d00920d0404f835315b61cbc4ee876f003e008c35585f3062a246c074851b05aa1f9406187250b26168434b403d801e006c51e876f18d2030425880f50026021c0028a391482376418f81db1c7a008c4fe8a030d5637f42f98ce50e7a361c51f8779062a1d3c6b9832d065232a446f803f0f56197c01a8369007900fe5208a3d147e001451c85f3002e004c00d8a3100f20c7c0ed8303144a0ff4016891b06aa03a41a0853b15b61ba428d89c71c7e0b4416982cf00b2) (q (ReplayFast.packedGroup 6 0x138c03340f787f6136207ac6d312e103ae242856107ee0452073c46f0d2d039654480f6815f2a2405740d59516039a069ca8b01d502ce54580b2810f021c5458106802f2a2c00b40cd810e2a2c08540c7810e2a2c0848cea80432a2c043802080332a2c0438018818b2a2c04380fa81632a2c04380b081872a2406240bb9512382c063406981b20fbc03440a994661b3c1ef85c31551029e1fd89650f3102965db84731771028e36985ba813b021c5458019152901f654580f5013a31a4548807d0185027607580c2810f02941f380cc80fb02cc00b4049817628ea023c48707ea045201ac4e507c204a4012cabd0975008e27384e9149d004e1a783f100d1002610f85b2800728e40018137147632e451b8a411472020c001816d050e04dc0548221044a28e404189f70146047c0098a3303820714096855d062607b448d83fb1156143c51f80d505260a2c51a819900120bac0118a350b7e0f3c08180870f6200d40c887b48047055424a85c3003e040c1e7400f86661e72001ca41044a000a004ca3b147a25442928715014e141c3bd842d07ba2212001ca39010629040b68a3713ee31a40098a330f0a003c4568c551bb2203c7378025176e38c464a8dfd1b66339c6c38275044238346b9873d000601f40eb8cfd146a328c1e188cf016603ac6388c8b190e327c64e8cb1195a33243a088d119e6235c22a80e511be011c4db89b906da38f451d8dc5143216a440f8d7f1b2636a46de8dd11bc623c407b88f5001228e404181bf14ba246a004c3fb0a1e28fc02480230aba134c0048a5f1d32286c7228e37018a38146fa8deb1bda00341388a1306520c5c18a4023937228ec50c8dc5136e38f44d7836d136628cc1e18cfd18aa014c3c28c69016631c46438c9d195a03ac6458c9f1962003c4678be107f602c4287807f0dce28fc7278601009215ac43880230172170c3d683e3000e104c4b5801a80471cf46c38db3099e1e2403c818b0882008c4198cd11d3225e465d80d2808f28e451a81d71482020c4fb88ad002628cc02385570aba156c56e84d303d60fec2878199147e0524267849507c615443ce872912da0d0418a83530642246c2b780ff0a4e1eea023ca39146a075c520808313ee22b40098a3302a20274096831312360fec2878a3f028e0d942e187ad079e040c023801e828f22b41fd84cf02ae066a04eca4113ee28cc51c84d303d60fec0cc8007099e25b42e183e3062a0c842b9407d800609d451c808313ee047c4568013146607040e2812d0aba0c44189891b07f6143c0bc8a35137201f40a38a3a80fb28fc00489b906da28ec1cd804b00fa099c0c8800d013905e645681eb07f6066c0bc85bf079e086c10f8a350d721b1a0bcc4cf092a170c1f184e5082505261fd8a3503ae28cc28f8149043e16cc4b6831506420f942b740478c92011a0abc157009601ca0a8c5bf0292087c1e74147831e01f204ec2eb0f61000e51c8083115a004c5198a3d12a2051c0eb81510a6628d404e86df07c60f744db81fd02f2157426981eb07f6133c1308002828f28f451c808313ee004c51981c1038a04b42ae81eb1236051c4db8a34828f0fec1a98a3d115a28cc0a38a33147a25442df8521079e15d411683dd110a1e4a0a3c19b099e051c51a40038f2622140d9800309a905e651981d70a660f8c0bc8577099e16344f9419b87f622b40ccc0fd03161bb20cac4ed0a5d062e0f8820109ad06062e085b481fb07dc0e484d6816302c41c880fc82a307440a88a34804b033401280a482ff111c1a0417d8d6a07ba0bcca351466075c0a4851f04ba15da0b9c3fb1156001c0b8c841088220ca0b6ca39146e00ca0b4c3f10f39055e51d85e508ce10cc57687c882ab0a4406a85e482a7144c28841518a4a28ca0a4ca3503ae0744363851f1465028e51c808303d606fc0e2891b014601ca0a3ca391482004c51983e312a214942e185750a6615740eb81c08287155c2ad834082830fec287413781060a44143413187ae1c62095c4df158a1362094c3e109ca12fa05dc467069e1c3c05d412589c6110426d4123888e1a8208fca39039e077c0e2411d823e1974330811c823f196433086630cba1ab4527411d8f6e0d3a08bc333065e1e6203fc95f0b8a16d2003c7990f3a001c03f411587ba1c62088c793056218fa086c4810d41035614d88931475034e43d88d319b622041e28cef01a61bd446c8cc701aa35f444188df19ba04346d388990b5233cc6dd8dcf08aa207c6bf8d931b5236f46e888eb1bca03dc6fa88f51c0a23e406288a31c6e152472288b71cae115c733859f109e2282086cd771b21035637c80d48043008464c4107820e31ca085c10718d90426434886510be216c010c43f0033041c210401186a600440108018820f03ec08f404f8fb610a41a985fb088e013a058c0b1119503f6058841a81f702c420c40f79c12031a072c0e51b05030e0618c9081eb030c647400f991e003c63c40b1917602c45df4017802e31da075c01718e9030e00b800f18f502ce0618c5e802f03ac37f84490876005c0598c2681d7030c63140e781863182063ce17018d031670a80c4815f384c2d280af1c3d03966a4882081ab350c40c40d39a0e1142052cb4f014903365a680a4818f20e40578e22818b20940578e208187109c2228017086d029620580a51021) (ReplayFast.packedGroup 6 0x39840748943112908ee7078dc515c63a64707810b1359088e10580cd98d22f845e6807b019a088a0a6c14d1479060e35480eb03060d0207bc107091617f205bc0b714760d8c11d80f70ce102de51a80b70cd508ee51a830b016f08ec07b80b684771f642ff80f7915625941fd854e80e30fec03880f684472f8403d8222846334b41c9857a845f0314459420b98d2082a113c1850da6134a111cd1713360542062c0c51a4a184454781bc82df311c0b78d14843f2f8403d80cc82f311040bc421b84222b0a058c0b11a4a184454781da8417082c63886111a56315c0ed402d946631543c2802c8433083c108827c807700ec51f40878416021a10bcb6d1b29034e0698cb08427034c659407d81a601f200bc0171961084600b8cb2841f005c03e4021804221c2101c02110f505460108cae818b03140a840d5818a0352058c0b102a10006000820280e30174038420b81620352085ce3d11d603940858ba881ff054c07f42099472257407342078ad20c52012c025097d08163a78225014d080e5158d22801328ec6d6800884030fbc20941bb87f606ea05fc4ef017d027604e887a836b06d451e41f58e5e25943ab41bd818a1b9a0ddc8ab09c1012e02587b481af24f44a08a4e802702e406b801280cf019c43e419f820e024404688ab0086111c51e8a410e9e246c0cf83550682221429d81f4820f35640a08a41147e1d3c0de81bb016a08941aa88ab146e306c56b8a35146603c4083804f07ca03ac1a0872907f61e6416d85328307060c51a403b946e040401d414d92a21c02038c071029907fe51f832905d2065a0fec8ad114a0a1a0fbc9bd0d7210d45648dd283eb1ca449941698f5a05a20c7c8ab0aa10276062818e804302740108a3283e311bc218889109c6365a069c0d318fa005c05985ac813f177c04f405580aa28e20e2c46f0389039e0738a38807f00fc51c410d8f8a043204cc897013107be18f831483cf28d451e852302a62e220d1c1a3068214ac405418f831e34720f2c7ad0825077e033834f088213720eeca330a3227b2088ca3d0a4a26dc08841d7947211bc11341d3910e00d201bc89d006d02be6f980ae839f0ecc0258aae838b1b4c4b741c181e219420d8c9510a4a141a0cdc89107ca15320c9c44d03ad060e2f78b52822b11740e240e9822a397a04fc5e10c56064c0d881ef013d01562f986a9007f1a64566869e805b03140a88d24801300241988a3f066e0502004ca9f0012005651f8140801328cc0048a3d063e35bc51c8119045600b424680e9039e0052016ca3d146a28e4114822b030626e419781190e9e10d41998a3706fe306c32080b5123e0fec02a81d303810026520800906620cdc1998a35044228fc45e874f147e272438a8891139e2f744918678801329040048a3f153e0502004c02d148228dc519871511222d146b8837f0e9e0c4c4ba8d6b046a190451a8b55107e10d4197833311560fec0ee8d75001e14240a585230012206c022899d0dc200fc283402d833628fc0ef8841088222ac01641df9482066c414414191560502053c72f1156029a0cdcd85148228dc519832f0bda0ccc3a78a3503b90606369856512ba06040cd41dd91560fec0ef810d03ba14220efc6d311560fec003406981ae01a2061cdf101850776394895c829b05341a740e78d56039a0edc0b10dcd027e04f838083b3398c3bb4179908220d201fc76b007d005600a817881a7034c64d4017802e326a0e4c1c91465068e3a981a28093037c024419f8ace067a07ac48901e905d60f48174826f155c09b40eb8e9a03aa063c0c710c5075e1d987b480d3036403440c79946031a0e9c6c100d9073e16982c8823b333c08e8cd0839b02bc6bd8df11b1e377c65f41c98b7e14842ba41c586820436223810c833b22ac0ce418f98d203340e24009946a272421a852304ae1a2436086ab031e00220e2ccab13360082009c0d900250496369812480d3019c03483ef158a137a0a6c14d032616d2036c06d0c32002612e8008807f1adc3b8803e836f28e40e681df038d02961ad835f1499008662780a50041027662780a50139021e0528086819b029406640c7814a313c0634019814a0062058c0a5016101f6627807d1941049623788ab024a004a0dac51d16f106ce1fd805d000d04c61f58130835f229407b41a992ba1b4c35141a5814a2f8403d8018818b0294062807a808f1d4c02341a387f211ec4b3400f865e003a0cfc3f5170d01c61fd86d300e1012606c80dd009106760b889cc81eb281c2f980f48337111c26a41918d82063e0c281c682db28ec41e816c82a717dc2fd8340802f054c5c78017191506062408485068105e60c187ba82eb06141fd85b482db1c4c4f1415793820e2a01dc03b147d02ee05d88f682ab02ec57440d381a6322a0a9c0171919030e70380c28127024404940ff8f7e10b407f40e794721b4c07340478ab6011a034c0d700d104362f8842d02190046000801080af0fd402b411b82ea046c34384d282a3035443741499c0a030a049c093067d051e0c289c2826f14ac0a9412981221ed2072c0e515d1008600c80211679048e6f880af95ca38040574115927e3982085cde313f2030a084c8a507f61e7205ac0911235015e2ad8056815b28ec1028a3b015a299c05a41078d5628d207fc483024503ee365818080cf))) (q (q (ReplayFast.packedGroup 6 0x812045c08f011628d451b8d59146628e40fb8a3b13420052047ca3508b6022e51a8a37187e35640a08a3f06fe023a043c42f012900862d387850de2315c0104019946a00646ac8087147a290405b804c810f0a14026c5f30d5611bc02781a8804f067c11940199ab2006400a401f941211b40454019946e28e451a80dd146e0dfc51c8ce71ab21cf46c38a351ae62f3406a814b17c201ec06c82e1143a021c108810b1952237c0a081011976086c7278dfd1a4e30d46968a411cde04640db8009046a19041878359147a38ec65183611496007c6618c211af602f42be809f05820b1c072814911f231347338a471cc6394c7208dd91bbe01343b687950312009c0d38315003207b462b813f038d0376519830d147a268451d81f68013290451d82ab086a22443e189b903ee28f400481ee813f2f346e68dcf1b8a324c04f8c4718ae080a06ccd59146e052c1bf8a35011f1d3c51c83fb115602e406e82350c8228f41428055099e03641f084e501e615fc2c485831016023a06ec8ab05560d7451e867f02d102e605c80dd0161045602b8340812328e41a68e0302ba056c11589c301222a72087c3e101f1022e0a9839f0115007e03d8be1179a32b400f8222820f085c2cb410188e200ba07cc4e501e70fc40f240ad89ca170c10040ab9c7a37642ce80e51b9e377c05585ab1b8a052448580ac80a31104028409d979a0272075cbcd043d02765f0807b013902fe1208dcc81630d3c0ef844108e6051c02240af8ef222443a78790815b02bc07c40ab9c7a28f46ec876d11d227fc6ef80e50292048c055409f8e2a25440cd409b88de1b4c22084e3037502562718a08811337140a780859bb216746ef85ab01d901e606a822e80c3084c561405591560962026cc4d1cce2bc4475812301ca39042ed8e5303b100860108c20807f20f4026403b8e7a34b2013cdc51476048c0578deb1bda2ce4485826f02de324a006c00d08f9007e0588a91010d003652082050019005e455817f0b0d0036087800d1476290451e8a3f0a2e28cc35487790be61f0c4dc8b1f004e043c51e8a3f0a2e28cc2ac8a41021e28f451f85171466003451d801f1bd21de43a78959146e26e43e18b1f1156005c1d389cc804f009c6f4874f12b2156411288ab07f617742674027824e157401f401f821e28f451f8517146629040938058802f280c51d89b90f862c7c51986b301d622ac3548a3f066227ac4c489d1096a24ac39882f10136045428c84c70112087404f84950bca0182006cd59148228fc2f9810f147a145c5198331004e003451b87c3115603ac02a81e9024e02544d083fb1bd22d84195874f045208ac4f58085145601e401d400d821e28f451f8517146629040758055024e0b5c00687db0fb214ec2af81dc801b290451b80551946043c51e8a3f0a2e315445580270ef228cc0758107024e07a41fd8de9065602145f080b1195a32ec6618d870e7a35cc059801702162b0c58088df045608a4515874f1342376408085f3066239bc6fe8079007600344f58031124a03cc15989e7003e08ec3d68c3503563362006ca4100aa043c51e810705220a1c51b8ca3147e145c62a88ab004e1de451980eb024e07a41fd8de9065602145f080b1195a32ec6618d870e7a35cc059801702162b0c58088df045608a451581d5134237642f983311cde37f401d89eb070a0de449681e1001a37ac056823b1a6e090a03cc8ab14661aa41b286d30ab2014c52b84cf088201e40cc80fd0316135c32780bf13660652042c22b045228ac3a781d5024e28fc0808291066207ec0f9891b06aa249429d82b30f62065c00f89eb06f21cc43d781e1161e20dc14e826d055901560878a3d147e145c51980270ab20152013c10f147a28dc51f80850a2e28cc35483a711560d9451f8517146604740808a410a2e28cc198802703f2156402c812703e6058208ec0590d2a1a041fd874f02390546059821a823b017426740ed81ca05243374085947e03b40878a3d0a2e290451b81010be60cc408e8a3301d622ac08689b90f8627f450186a9147e27ac4c489d1096a1ec439882f1013605e41a0855f010a131c28c85dd0ff21ffc04484950e8e027c11e411d947e1de428b8a0313fa26e43e185f314660434354874f02a2147c12b811d0d8d05464558171033a12541f887a10e5217a4042411d8ff61ffc08e410b841e2dea042c1831469000604280008137026c1e44021804203140a840ed93fa280c0878a3d148228fc3bc873d1ae6361c28b8c550166083c51986a9066239bc6fe8dc5115603b474c825d024e1a4c3a7822b04520c5412a8261146e2dec0808a2b07f6328c6ec8cbb048e33a458088df15c6042c4c98cd9198632b40588be103e607c40e0891a848f334467b865f048d09860598ca3002d09760878a3d147e145c02c8a3281db28fc520823506c603b212aca3306e60f8c12a410f821e2902043c0871a4909660b489f284a322ac284424f96ee133a09cc7a90a5d043e51b8139045608a4087874f0d7609362f9824b809e0822122c74d099e12541224249910a3972123c649003d09161eb877e83e31afc18f89ec81a707c4366407d80fa2dec65180d2823b197c50640db823a311a033c46f01b6019a121ccd9186909066be85d681bf037406f87b280cf0374033423d8e6626441a740e99cbe) (ReplayFast.packedGroup 6 0x54c09b4009809e0452000cd59028200245198059146e2904000806a801300245208a3f146e28d40008019063e00b40194019800228d451b8a3d14820a142fa822b045228ac125400994820104000ca41003e11f41128141000228d400c8a3b086a00244dc88911b8628f451f856b1c9e007c0128e6f044a1cf46c385f30d5638f46fe8d73179a1db43e180210a2e31a403c806100fa2c0446f8ae3028a3394693899311d603b40b5402194761f0c4dc801f0101006651f8001147a007c51a8027063e00b4112873d1b0e35cc51f8009003e000451e80270a2e31a403e8bcd00f2018458088df063e008451b81fb197615ac7278e6f060628d471e8dfd023202340f1812102260c543c5813d034208ac651832918ae2e1409a8031195a06f46e28c7d0f1a330c0688ae31a2a142c00c402d8be6013c45583fb01ce082410387290e92045a00ccd4f0031009e00f8a350be628cc2ac80e71bb2089439e8d871ae62f3406a802d0422042c10d8b0111be28cc0008a35004a007c34a89bd1b8a2b8c2ac878507ca0e9c62a8a3d147e15ac72780091cde1aac71e8dfd00ce22ac1fd80270e9e0bb466084ce804f31a40de8d171262264c16080ed13fe1e242e180f8804b007c51a85f303ae08940128001146a007c51e867f11560fec01c804c804b28cc00f8a350be60712010c001146a007c1128a3d00420c7c355846f0da6050451f82f5004a2bec33f82070fe900961fd86d308de013c45582510e461ca44ae80708043007c51a86d300ce11bc11283a70e9e0fec03488ab099d0006010801f146a17e414285f30d5628dc027824b04720d541cf83b3045608a448d80310001008600f8a3508de1b4c027806700d208941fd88ab047201d43a784ce803f28d40108887003e28cc35c83e5060a35643a58025004211c2012cb75165a0c242ae81430e52074c1fd803d05b6094200fcd59028200846ac889d0e9628dc00f8a39147e044c238802f140230fc33f8a4105ea042408c81d307f61e9c3d487ab1c0621840ef809305062a34113812b008a139c22686d702520ecc03640219ab21cf46c38ce71ae62f3406a8021005a08440858ca911be290462a8a330f0a28dc0138d27186a34b473780251c7a37f400f8009028207dc51f8e4f1b8a15ac4c980851b9a02f401a8c3b18d206f43ef4035979a06943ef4027979a035410d40219cde356439e8d87004a37f400f8ce7147200246b98bcd01aa19fc51b8c3f00422f841118c6900f205041fd88ab1976086c10c8cc301d628fc1288d2711be172c2b58723186a35ec05e874f1a5a15f40b48ca30a5202746238c93015500666e28d7b0a7e0062012c01f147226dc2fc830d148204647018a370042057c6ac81410cfe0fec4558a3f04a2306c391874f10c2024c0b48237044e2a340588045032601b2011c6b90db900860488a40803f28f41868a39001200d45208119117a393c7378a37003e221c71d8ce71ae62f3406a84711ab2361c39e874b113a00843c889fb140226240af804f07f622140138a5707b6011c54d84cf004a315c50e84e909ce008c0628151034a2c2406b865b02ae086469387df107e237c61a8d7b017a371469681071b9a0b0416381550cde030c37b4035946e002400f8a3d061a221c4db8a39148204642388d590e96227414280210f2227ec500815f009e0fec0138a57099e148c0d18b7d1282008c0d786cb0b3614d40844027810e064402e4021850a1f54140847b08ee054c10a401f803e28fc0a08d58803f007c0048a3d146e057c6ac8e6f19760504727873d1b0e0c3403d8be11bfa38ec6738d73179a0354239802718d201e406680eb00c208646618d2711be172c61a8d7b017a00ec6c780cb0042292c50e80851b9a373c6e28c9303ee022a010ce6f147a0fec455830d1bfa02e401a8dc50f8602bc6a3401f801228f451b815f1ab239bc1868a391482046465d81411c9e1cf46c3807b17c237f471d8ce71ae62f3406a89f7151a089c6348079019a328c07580610432008469388df1af602f461a823101961d3c00f82e11496027c042401f87f622ac0228441050a133c27280690f22126400f4035947a38ec3d98ca51b9a021454d8069006a1b8436580e8804f290451c8119154a0cc405a83150276249200ccd8f0111002602f802700120064151405f947a28d401380090032061a013ca3500121aac00c8a41004e017c4c08aeb132e26544c58d59016e018c0c682350ce628dc1bf8a3f067628444b2810306a610a42128495047e1d3c114822b129e289454e80990b4203dc5194063801211ba02fca41004e28d400486ab00322654155823506c628dc52f8a3f044a02dc0674027946a00243558019147a280c4ca898b13fa0a142378159146a0024355801913022bac5208a3d146e356423785f9046a018c4ca808f061a0a143a7822900be356451a801900122604575846f0d5631740138723031d009e6ac8a41147a28d42fc8235146e00640048981140e2bac4ca846f061a023c3558c5d03f60c6c142834f07e6289457d8315004e092a047ca3d061a0a14092804f07f622ac3888723144e082428481b502320b6a045cc57018d002600c8a35146e022c5208995133226041ba808f130226644ca8375147200244d0825a801328e408c8008811f023c51981f6811f28e451d89a1147e)) (q (ReplayFast.packedGroup 6 0xfec26a8447050a1d3c0058075144d003e51e801f0066218411b804a801722ac36983fb09aa111c142895d00ba1254267818f0262209c4158248801300240018a371482020c00685590e9e08a41158a2b00160744237878b03960bf40c283fb115606cc26a805d0cfe111c51e888512a204441f282d8801729041148a3704561d3c0018a3f00121aa42ac800b03e6329c07884c9074e0fec455809b099d002e6c3873d000628fc6ec80090ef235cc0068c6900fa31540598d2b00c22c0446f83a70e9e1aa42ac87851c9e29045f086d301ea0fec45581db00fe37f40d68c35001603bc02d803b029227fc4c98dc50f861acc00786bf01a5003e18a8afb001e03ec09c8172801722ac1fd83a70d52156429284c9049d00260018a371482020c097812d037200c445581631236012c2268042800729041128141000628ec4dc8a371482020c1448a330e9e10d402789f500ae19b2001ca3f0106290451b801303861b0400482891466002c0bd8cd30a7a268411a837f06b21d3c0c28a3d11562ccc1fd8525050a29d403583e307ba133c0a981e70fb6000a005c73d1c9e28fc6738a371482020c1448c55016600346348a330f0a181c10c80611a4e03246c3801303861b040048dfd002e37143a78221045208ac6b98d5f14562f841138045001628f471e856b0081002e45583fb137228cc29289510e2a0a145e7806b0056002c267401799ce28dc520808305123154059800d18d228cc3c286070432018469380c91b0e004c0048dfd00b20884114822b1ae6264c6af8c3517c2076c022803914a20b1c0378149061a019a009ca41044a05047278a3f0e7a339c51b8a4101060a2462a80b3001a31a451987850c0e08640308d270192361c096812f15a200246fe8dd91156004c4dc876d0f86005c6e18b1f1b96006400d81eb03f61d3c11082291ae6264c51589ff023e38740a48053017612540108551091a297c3988c59009900866e18e4f001a290451b8083051231a462a80b314661e14303805919ce019c05080230399006e0068ad11c9e004c00b801919ce28dc5208083051231540598c6914661e14303821900c2349c0648dd90eda370c6e5873d1b0e00246fe8be1008a194c4ff814901761d3c1108d7314a232fc6ef8123014202dc01e401999ce28dc520808305123154059800d18d228cc3c286070432018469380c91bb21db46e18dcb13721f0c58f80091bfa016451e8e3b036214940118951050a1c540728653026605344ff8a9b029204144ca898d01820e5c0ce800b00a624f40be8166802f004c3e1876d115637647278a3f0e7a339c51b8a4101060a2462a80b3001a31a451987850c0e08640308d270192361c096812f15a200246fe8cbb044200c46b98229123630d451581f30096016c5f0844d03b6011401f8a51133e03840a480bb08b6268403380a112a2048c0998ddf0a5200840318c92802737647278a3f0e7a339c51b8a4101060a2462a80b3001a31a451987850c0e08640308d270192361c0968ad1001237f451d8dc5044235cc4c9891b00ca0d4c0f98be1008a294465f80e11bbe052405d80131342019c0508951050a048c099800b0f11004e51b8a4101060a2422d400b80be0062004ca41044a002451b8a4101060a245198599005e029c3aa8016801329041128a41146e020c00d80970106290451b801b0386328c36080370eda28fc0388a3d0ad638f4673800d18d20a2462a80b314661e1430380611a4e361c3bc8d73186a1cf41c6887f043203247278cbb17c2011c00581db008a3454528899f004a3764013801b010600345208a37051228fc01b877900e228f411582291456089c6ec8ce718aa02cc6348a330f0a181c10c80611a4e03246c38d73186a2f840228a510e7a267c0128cbb1946076c68a874b113a1db42b58e3d10fe393c4d080351bbe00846498c4708e227d41f2802d0012004c1708626804f370c0138ddf006a02dc03485570a32014c264876480371d2c51b8a4101060a24519838d006e21fc3e589b915a204bc096805103d6006c51b8a4102c5006e58f82830452246c51580731c3a0fec1d981cf00a6295c024883f0eca2964005801a80a329045688a3701060a2444e847100d9006e00d805080e328dc520808305120c3201ec9f5001100de5208225146e29040418a3b006e07cc0df891a806f28dc520810110e621ac433887701060a2451983fb0ef20bf435c83e5009e00b40368ad115ba050c087803705b600f2036ca3305fa013c016830880d703f40c58618808330d45288dd9133e03840378040801727644b5800a80cf019c51f406981fe0d0202fc8c300bd019e727803a808b32ec51b8c691466315402281db04a5018e6738c471251008e51d89c9001a31540598d2b146e1e1463487df1842076c6678cd105c22f84330807703d610d40b686b900460d3c08d80a880b332ec65189d6807728f471e856b007500664a880590031017e4a8888500b3050c1ee81c8803300641a0405187c603ca026c1ff014901161058c69146631543c281db1a11003600680e28083052401dc0e5020900d62b880c3006900065208221000100e66c3825314a2053a01ac155020900be44e81f4804f32fc0138d9d01be036a016c4e300a100963b68024804f361c05f40258af623aa010cca51b9d007e0bb81128033) (ReplayFast.packedGroup 4 0x328d46ac8003000228e42f982850015000e0048001147217cc5208007147a0c7c3a48729002a000451c83fb000622ac08b8206800f000451c85f30002001a004c0010011002e000824a8007039c000c0030001002651c824c800f28cc51c855901cd000e5208225028228dc004817b1482003c08c808303a2072c0c28779187a35640018011147626e43a78a3b0f8600341fd8b1f1156001c05b867f002d001e455800d07f6046451e8715050a060400382db0016148c0098700802f0604003401384be08b40514011800600245208a3f001e28dc61e83fb02f6046404181d10396061414889a1046a11bc0fe8a3d09aa1134008891b06aa0a142238a26801f29041128003003a28dc51f8009000600a2004cd59001228ec3e189b9000628dc5208083001a2c7c0078a3d002e29040078a3d001228ec3e189b9163e000c51b80830ab2004c0e881190cfe00cc0e581750e9e16fc02a401380060e9c0048a3b0f8626e458f849507ca004a00bca3303a2046433f80330f16072c3a7818507f622ac12880070e520602009c0ad0419003e00482aa80170fec455810d048a22140da83408013050451b8a41001228cc0e8816500060024519846f147e28dc04186d307f622ac26a844d001e000c23788ab0da6))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 2, ReplayFast.get4 done.1 0] = [0x804000080a000004080006000000004000004084008000010000000000000, 0x804000080a00000408000a000000004000004084008000010000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x804000080a000004080006000000004000004084008000010000000000000, 0x804000080a00000408000a000000004000004084008000010000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 2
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000080a000004080006000000004000004084008000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000080a000004080006000000004000004084008000010000000000000 (by simp)
  refine peel_all [52, 75, 86, 91, 98, 122, 157, 158, 175, 182, 205, 207, 215, 234, 243] 0x804000080a000004080006000000004000004084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000080a00000408000a000000004000004084008000010000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000080a00000408000a000000004000004084008000010000000000000 (by simp)
  refine peel_all [52, 75, 86, 91, 98, 122, 157, 159, 175, 182, 205, 207, 215, 234, 243] 0x804000080a00000408000a000000004000004084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
