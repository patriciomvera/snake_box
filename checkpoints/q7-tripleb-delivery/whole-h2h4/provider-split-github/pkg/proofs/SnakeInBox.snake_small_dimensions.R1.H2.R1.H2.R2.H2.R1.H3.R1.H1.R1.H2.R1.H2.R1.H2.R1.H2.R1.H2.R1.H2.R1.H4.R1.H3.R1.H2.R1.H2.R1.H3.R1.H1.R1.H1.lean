import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0xee1a433827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0x19224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf5de4258)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdc5b124a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x134838)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121892)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a626c49883) (leaf 0x151872))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe6dc638a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de3ac678cb)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11ae2e26e)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 15 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1d21e434867) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba3544e895)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x114621440)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0xde19c2782f) (leaf 0x141852))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x109e0c264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3d86f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xeddd4254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb4d62234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x122e3e272)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11e80c)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6704e)) (.fork (leaf 0x15626c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12e8ac)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1161ef)) (.fork (leaf 0xfa1d439835) (leaf 0x145683286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xee1cc33863)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11161b434)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd0d9a244)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2744c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x102159) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11ee36270)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x120810)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15222414809)) (.fork (leaf 0x16224447889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xffdf83ee)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x1458da))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2ec5b8b3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x10c15f) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd85a9248)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf1ddc256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8d6a236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126645274)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4e01c)) (.fork (leaf 0x11e23445883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf7de825a)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b324a)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b62744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x110619430)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21b43282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xced96242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2744a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x138840)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14620c11803)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2ec4f89b)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x115623444)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd65a5348)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x10ae0e264)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12b8a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb6d66234)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a433865) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc357f2fc)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfbdf025c)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc2a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b924c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc4087f)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11361f26a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3ac7186b)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44a815) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1328b4)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12a824)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1398c2)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16228448889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x101dfc260)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43b869) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3946a8c5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12581a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xde19c27847)) (.fork (leaf 0x1b22844c889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10de14266)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc60881)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf3de0258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbbd702de)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x128649276)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11d88a)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7)) (.fork (leaf 0x19226444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12d8aa)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdcdb224a)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba16c2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10fe18268)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1b43582d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xcdd94242)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xba1540e815)) (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e00260)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe75c738c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b235c6a8d3)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11be3026e)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc658523e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11620c05803)) (.fork (leaf 0x19e27c4788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfe5f525e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee35c5b897)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e22442)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021c43786d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10a60d264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xeedd63aa)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb5d64234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13a844)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 17 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xd219c32849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc2d7e23c)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6b056)) (.fork (leaf 0x13a2444688b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfb5ef25c)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1cc32835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023e440879)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x111e1c436)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3b47586b)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd1d9c244)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153876))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x106e06262)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee35c5b877)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeadce252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xda19431845) (leaf 0x11fe38270)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc9d8c240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14224446889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x130830)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x128820)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x117e2826c)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xee1cc29833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd95ab248)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xda19426845)) (.fork (leaf 0x1b22644a889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10d613266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb9d6c236)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b846)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc0d7a2f2)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x5702e)) (.fork (leaf 0x13623c45883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d439835) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12689c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd219c32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x110e1a432)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x122814)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a25449815) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc728e3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11de34270)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 4 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc7d8830e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12222408809)) (.fork (leaf 0x12223c46889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xff5f73ec)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc5a8b3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x124898)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x133836)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1021fc3783f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf0dda256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb7d68236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643484)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d21c434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xc4581300)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744680d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba24c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be33c4f88f)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x113e2043e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63b47586b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10960b264)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1021f43d83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xecdd2254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11a804)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x121e3c272)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021e43b839) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe65c5388)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1a233c668cb)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdbdb024a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xba16c2684b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10e615266)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c470881)) (.fork (leaf 0x13224444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf4de2258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbcd722e2)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12964b276)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee19c23827) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11d80a)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x85)) (.fork (leaf 0x15226444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d82a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdc5b1360)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b5))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1348b8)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3282d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcd593242)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff3fc)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe75c7250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63ac6d8cb)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b62f26e)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 12 5 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a432829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12789e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f897)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x114e2226a)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x109e0c416)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x149862))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xee5d53a8)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb5563234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12363f272)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a433865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e88c)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfadee25c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2023c4778ed)) (.fork (leaf 0xea1cc32855) (leaf 0x145683504))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c440871)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x111e1c268)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63bc768eb)) (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd159b244)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x106605262)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea5cd252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11f637270)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x120890)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19222424809)) (.fork (leaf 0x1a224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1005f93f0)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xee1cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd8daa248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xba15426845)) (.fork (leaf 0x1722644a889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ce12422)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x14622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf25dd256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb956b236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e46274)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746689d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x102139) (leaf 0xc05792f0)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x4f01e)) (.fork (leaf 0x13623445883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf85e925a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439865) (leaf 0x144681286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12681c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x20238440861)) (.fork (leaf 0x1762744d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b42682d) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcf597242)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x129822)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac728e3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61bc35863) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18620c21803)) (.fork (leaf 0x11518f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x124818)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10ae0e41a)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021fc3785f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xf05d9256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x11b806)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc3d802fe)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744888d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfbdf03de)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe05b9370)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba3344e88d)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x113e2026a)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63b4758ab)) (.fork (leaf 0xde1ac2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xde19c17827)) (.fork (leaf 0x13e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x108e0a264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x102a03) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12a8a4)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb355f2bc)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12163b272)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xda1341680d)) (.fork (leaf 0x1a228448889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1025fd260)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43b859) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe65c5250)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c678c7)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10de14426)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e470881)) (.fork (leaf 0x18628c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf45e1258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbc5712e0)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x128e4a276)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3546685d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbf57723a)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x1922a444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf75e725a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x143856))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb2362)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110619268)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xce595242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x116a2b)) (.fork (leaf 0x1d61b435863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc6d8623e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12620c09803)) (.fork (leaf 0x19e27c4780f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfedf625e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14227c4e89b)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11562326a)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021c437831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10a60d418)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12b826)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb6565234)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13a8c4)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc357f23c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x79072)) (.fork (leaf 0x19a2444688b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfb5ef3dc)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdfdb836e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f44087d)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1358ba)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3ac718ab)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x107607262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xeb5cf252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb255d2b8)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x139842)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xca58d240)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1a224446889) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1308b0)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1288a0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba354668c5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x14167b284))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd9dac248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1942a845)) (.fork (leaf 0x1722844c889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10d613424)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c8a8)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba56d236)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13b8c6)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 7 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc157b2f4)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x6604c)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf95eb25a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdedb624c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1cc32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11161b268)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d239454869)) (.fork (leaf 0xda1942682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc758e3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc8589310)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1322240c809)) (.fork (leaf 0x14224447889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xb215429845) (leaf 0xffdf825e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc037e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x10115f) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd7da8248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10c611266)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10ea1b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf15db256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125e44274)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21a433849) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17a2d44e895)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11462126a)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x10960b414)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb4561234)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12263d272)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca38c62865)) (.fork (leaf 0xe21b43582d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x121812)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13625449883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021e42c839) (leaf 0x14685c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc6250)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1da3ac668cb)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdbdb035e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e2744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10e615428)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x20238460881)) (.fork (leaf 0x15224444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf55e3258)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbd5732e4)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x129e4c276)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2432287c7550eae248a286c5b3134e16c216bc2d70769142e46488cf124514261f7897707e1141e48a87cd13921f1a282c9110e9226f43a345038f2618e42c485428a031e441d844ff8df621ca17ac91105ea25e417842f585ea244227ec633122d13ee1d0891089f315b448a44f7849a08a227ac6cd0e4113ce48883b509c21b7c3a744f187d60fcc054841507650d4e3e283530f9513b6468865689d7066c11444e789ce1b0a274c17b1219139e340867f09c1139645d88bf0665138e4848083046202da270c7590ea60ed226ec80f102e248a26dc7d50fb20ed226bc0d301aa0eca269c8d1122913463a68910899f0c8418e83ae899b24241c984c380ee02ca260c2af08e9021e4848393010e02ca25fc2fb06020eca25ecd7f1b1d11be2378be2897711bc5f044b988de2f7a259c46f17b912c62378bda87cf0f9c58044af87ce2bfa255c3e715f912661f38afa892f0f9c57c440188022bca24ac40115e1124e2008aee89231004576448f88022baa215c42b15ad12362158ad4891710ac569448988562b42243c42b159d12160058ac688cf119c53a448388ce29ca240c46714e111fe2338a6e8807100c52a443f887e291223ec43f1485112e2258a3687ff112c51a43f9944e0fe41ff8a1888f70fe450a4479920e1b9223bc9070c1911d61c1837088e7166447586a088e30324485446f97ae00045ec446d8cca199c334866b076a1d9c3b5892288d705dc4864469906a20dc1d8445391ca21ba218ca4d149e02262ab8089122510ae56583c9159910065738ae9023b047448643fb9606050c58243e795ea0f3457b43e1956e2ad4545894f1519002e53c800b08ca119c55883e114ca29d4542800b08ce100c55883e115662a6454d8a8b151a2a04539846914c50f865518aa114b6253452e400b88d611b42338a7708ca29a42298a59087e292c21883e707f6100421583e1001636346c589da8017002c4f443e187c227da215c42b140110062008a0e87f70fec50f43e787ce28ba218c431147911b653c8a8888d7119c2328403153a2a7c5458a8d14f22a1453a8a6708d329545268947149d0fe61fc8a03077628121fcc3f9140d119e53583cb14d91196201845314ad100e232846708060ffc1fc8a291456288c50b8a191426281c1378a0488cf112c51c4465887e291a229c453089610c451d4453887e2922225ca31000628ca21fca3f07862902218c3e7080628b21f3c3fb07ce28721fdc40107f62832200c42b080227fa215c42b0862362c6c489d88863002c4f3442b87c227d2201c3e707fe286a1f3c3fb07ce282a1fdc40107f627f2200c401080636246c389d68807002c4f2440187c227ca1ffc3e707f228221f3c3fb07ce27ea1fdc3fb07fe361c6c289d487ff002c4f143fb87c227c21fcc3e713f20fe41fd8d831b0227421fdc00b13bd0fe61f089ec87cf0f9c1fc8d851b06274a1fcc00b13c10f9e4f783e1920a27aa005c90113b90026004899900150f66004899700150f4e004899500150f46004899300150f3e004898b0015001e0048971001500160028933000d0f360028931000d0f2e002892f000d000e002892d000d0006000892b00050f26000892900050f0e000892700050eee000892500050ed64838903123d0ece482890112390ec6481890712350ebe480890512310eb600588f900110e8e479800a871f235c0054389912e002a1bfc89500150dee449800a86f31bc4003435f8dde001a1a9c6ed000d0d463758006869f1ba4003432d8d82002a195c6bf00150ca63098006864f17fc00143258bfa000a18fc5fb00050b662bd800685af15e400342d18aee001a162c573000d0b0e2b88006858315bc00342ab8a76001a151c539000d0a8629b8006853f14d4003429d8a66001a14dc531000d0a662978006852f14b400342958a22000a149c50f00050a4628680028503142c001426f8a12000a136c0070a0e0012135c0070a0a0012134c0070a060012133c0070a020012132c00709fe0012131c00709fa001212fc00309f6000212ec00309f2000212dc00309ee000212cc00309ea0002119c00309e60002116c00309e20002113c4ed0011082e27480088413139c00441ff89c600220e5c4e10011072626e8008838f12f400441c5897600220ddc4b9001106e62338008836f119400441b5854600120d9c2a1000906b614f800483570a7400241a7853600120d0c2990009053e14a8004825f0a4c002412d85220012095c26f000104a61368000824f09ac000412584d20002091c267000104861328000823f098c000410d84be002207dc25d001103de0978004818b04b400240c182560012054c1290009029e0938004814b049400240a382460012050c1210009027e08f8004813b03dc000409b8152001204cc0a70009025e0528004812b028c002409381420012038c09f000901b604e800480d7026c002406981320012033c09700090196036800080c701ac000406180ce000202fc06300090176030800480b7017c002405980ba001202bc05b0009015602c800480a7015c002402580a60012011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ca448747278e4e243a3a8c75112211d3e3a789108e971d2c48847c3879203e2198c33112250cd619a8912866f0cdc489433b8676244a1dbc3cf076d0ce619c89128f6f0f0c03740bb81762422059c0b3121102d605a8908817302e448442cb8596243a013c3bb004d05f60be890c85930b2448742a5800a0a923d9c3cd026105e60bc890c8c030f243004261800e0982177c2ef12210b36166890e8e3f1c7c48747218e42243a3d5c3d911e11c96392890e85ef0bdc48842ed85da24423d4c7cb12291e563e289148f27228448b4791914a245a3c4c00911e91df644e89168b9f229c48b45cd9146245a2e5c89f122d031e063890a8b93172c48545438786150a2e3c5cf121517162e2890a89df1734485448b8b8e242a240c5c91215107e00484ee8837106c20f89208897122c2408abf15822adc55a83e10efa120455f83e1156a2adc56085db15462a9c5488a7908951df648480db15422a9c5488a7908951206240877d0f12120453c844b152629ec23f869b086211f41ff86dd08f6284449c8a128f1312045468a9114f2112a3beca8b152229e4225477383361dbe125822a8bd332742f48c9e8ed70e443f883728ecf2434087818503010f1e1e383ae8197032c485476590ee26fc43746dd8dba289229fc53f1aa51d4e29f8d508903120455644318862294234dc69b14bd1c8e391890e82ef06940bb474d83a6255c0eb47498db21eca181cc4b060631320bbc3c3064205da3a1cb810cda2e0a3a0cc9d0fb6327a339cb810ce62e0a39ec90f059606841664735899e0e1c1bb472b977a094c5dd4715971e2e044b78b828e27312c3ad8c4c859f0b3c487470181662422169c90f05a624dc167452784fe244a027c04f0a4e242a37ac9110e9e102c37189148d23138434883b482ff05fc48646f3822e24322a6c8b5115e248a2a5c54b0a9a151c4898909070e02ca343c91105520e8434346f184fe12941f546ef84f610541f746ed921202ec49b80b68dd7228c3ba89128d7b15ac276425384a61af448546e9846a0882372c56b0b89144e0a08220890b243c14f82ab0e3d11961a387db12250bce17989108857186430d83b088070eec289440188261422094c90f0df6220c394409d813a04a41d743e798960c4c626400b8dca1ba41f38401087e2b94215800b14f2100c540848507c22a52005c48507c2119454c8aaf00162b22374c3fb161d1b965888b1e891b0fec586443f891a1b942408aaf087e119454d46e5958a12045558aa115462b0c55b89511569120621f8a9714f2112e1fc8a7c887f0fe42018a8287f3120437286e9087e112c36e83f88dd310c452946e58d36298236ec6e50dba242c510852714451b96488890d1446014451046dd9442013c51146d79792001c5e546cb9806001460246c998221b2460882b318251b2648786c918220aec60946c992221bfc60943a78d92242c66583a719991b26665857319991b1669184511a4914fe29f8916890735bc1ec8d7088cf35dc0048d7888cb100c54384670d361194532440389061b1421884028d8b1a6c5314431949a10c44848085149d1b0e48a86c317ee0a3c5fa46c392222fd43718bf68d830ee427846bf822206140bf46a9921a062402084e88a03245c28a850111391a6e52d84f914b917b655a8ab70be217b41da417b988a316462d8c4b189a30fc4c18c3482ef01e403740a1921a05dc050817a8d2b245c45c862311491a4636987288d1b19a433384e08c9f21dc4e088708a9f153c327457f8afe16041d8431986321d6c487441d9216157c2e382d10cb90c6e684841d1a150c5618d831507651a2648b889d138e2292343c911097e0ecc02182f48d0320b441783b08cff012417642c19216172416086798baa0ed20cec19d033e0eba2dcc5b9121119864a481d48cab04e4081818502cd19160f9810303ad18fe0cf806e809f013c486463788860f141f5462f877a18ae1f68625882a105c1d9461f92220bcc17b893f0ae6242a30bc7650ede0ed2160c90b0b920b042e24615814603dc20546138f56244a308c1f50765114e04180b287830f0422989168c1b07444a181d48c13129c142884507d911462288887121d17fe08285088bfb105c08283f08bf7103c4ad84088beb0ed400284d68be717cc2fa89228a031e4c28045ef8b0a1faa29fcd4d1a9e14fc45e89128bd31f943f083b48bc7129419945e192b205f22eec679124516ee3e4891485e30bc448845b796762d3a0fccb8103f22e0a2d8c55f0cb916b64ce85ce819b033448545a7921a06044ad84e8819f242c12680ce87a334dc1e88d388b4b25ac11045a1819e242a064c90b129603222cfc373130a0dba2becc6f190515ee66b83cf19b115d66ac85748af3242c12680c88adb15b448745778f0a1e3c1b745398a72358a2bac5391ac1154e2a989128ae7209448a45718446259c10f456f921e0d3c1a8871e8adb1cd439787228ab315fc2a14557901a1fe41b84553866e25dc19c454190ea273c43944199a121064685453f9a9a129c6a7453b921e1c844de871e8a7335741e98d5e8a6f1e34234452d8a5a242a29ac63d0c760ec2288c78d0a2114ce485859f0b52172a298c8df11e914be48a878509da23441a9865d06520ed2296c5c5134e171a28bc2d90769145631c86350761143628689088a231e2c1d841818302) (ReplayFast.packedGroup 6 0x11941d9492d9a5a118c697492b917a1a6c29c8821091a15d425749298822248214ec29d0556122a493c669076924961278920923f0dd44bf8370923b2d845ba491b8e4626dc39242d7922a242c2b587a906a60b5c2e449198cd21972094c90f09c20ed436a8128920b19a42b1865c9207245426d83b50dbe1f22480c5470a8523fe1c3837491fb087c4b082248903171c4d1848085431c8415087288acf159c2a14389911621f443c437f86fe0e244394675911621fc43c466f82c625540b440f589c219d433740f381ea03cc49048fb8a32100a47cc249045523de1df83bd075d114e0158452907320e448b48f581fa045c3e146918d22243a253c4a70b9917860cd822a8113022448443c7921a178427443c5878a0f1a229c909047a114a479c109089e09fc378898d07d123c60158137004d23be0828166822b04543e148e3889e042446ec15f12be058246dc18503120eca46bc08306652336487827f089e0b2a464c249046a04d411548c7806a06240b248c5922e22dc41585ca918716442a143998732201c4894833857a0afc1d748319336242401c86db0fe202cc04189128ff720c441983b08cdf143c33784e08feb20c437086c68db71b6c3fa839512251b6e3fd890e85070a0c36d890e80ff01fc10381cc9183242405d8945016922fe48480eb105b01f405b44b399ce330c2594827994232ca407cc771925200e63b8c8c8fff314463347f788fa30ea3f3cc2518751b5e6128c408d931b5c36447dd970e2e6a3edcb8717411f5e24b8b708fab2d745b8472b96ba2dda247c48f169d0f0e1e18b2c8e132c5459646cb87862c9a362cb15164d1b0e361880f19451b0e3428803191d1a1634287ff18f11a1625887f718d112c6248872b18a5124623e86cb187911f6342847d092212c45f646858d86309a23ec68508fa1f9c5d946858c5a1f745ce462d8bf21f6c5c445f9892e1f5c5b94497892e1f545af4497891e1c245a8448f87f6125c59e43fb8786123c59443c3890e0fec58b406f878601dc0d8806e8ab31e342a383c30c5a159c2ac452b904e14aa29fc8ef0d0912f647785f887f30fe4416443187f22a9c21886c51579121e1fc8487097a2aa21e8c3d10a7d205e40b853e904b0f4441248bd902e2092453cd071a2922966828d149147341c68948a19a0a344a44fcced19f522766768cf8913732ec25d4899993232ba44bcc9b1959225664c8cac912731bc6424889988e317243acc4918b921ae6238c5e90bb312462f484f895630c2237cba708dd21365d4846e90972dfc5c9484996fa2e4a41fcb7f172920f65ab8b688017002c5a3482f80162d12416caa7090d0fe641683f914fd20b653d8a9288cf359c23344af9aca119a24acd671ad512366b28d6a887f10fc598447b887e2cba005c43f00162cca225c47b163110fe416848d095e1254225843f15c520b623d8b1c905311ec58d44679ad2119a29ccd5b0a7114fe6a5853e904b352429f47539a8e1d4a410cd450ea50f4669083d0902f347c1e846dd9a3a1b7234dcd1b0db915ee68c869a8977332425d44b9998e12e21d3ccc50af60e9c668457b8af63372407cc8b100731d43ffcc650fef313c395cc390d971b0c61144ab97e612aa24ccbf10931124e5f784928d932fac24846c389621b243658be90d862fe2365c6cb180d1b263648c1488df2ee42374489976e122223fcbb508fd1b5e5d8847c89631f9c25886d7175e1cac5df46d78dae2f323f3cb990fbb2e143edcb6f0faf2d6c3eacb4d0e132ce424bcb25091f0fec5894487957610c21fdc6c507f6125c2478add1572121a1fdc3fb160d1b1655284bd94f62a3a1ffca1307fd120e50883fe88cf12f423384831ae9119e2338d7c897b12f436284831ae51b162338d7a87a30f4469a86c51a550f461e88d3e8dbb1b7469986c51a511b761e88d3c8d371a6c69886c51a4d1a6e1e88d3a897712ec1d38cd4897715ec67044b989720e9c66944b98af6337a259c4b3074e333a259c57b19b512ae25584b30d863002259c6cb181d12ae3648c1c8933126425586c317fd12ae3658c0c89331b2460d4493892612643618bfc89331b2c60544938d923062248c49109261b0c5fd44938d963022248c6c9182d11be23784910e562f1a248c6d717a9122625d84890e562f12244c6d717a511fe25c847f0e562f0a23fc6d717a111f6259847d0e562f0223ec6d7179d11ee23d84ab08962b84249447b87f62c2a218c431093212442448ade88630fec58443ff88fe1a6c218847d07fe11ec36e457399820e3465f43ab8ae6242c1d5891110422452273c0070d46139a375c4a9094a1baa27dc7050e121bec27d836e8c7f0f0c048863e8f9f08bc08481d48f9b0f0c03a806e8a4f22e445f88bb0a4e0fca07cc3c9077e03fc07c466187860244037464583e6040c330864482a306bc12584d502a208aa2ffc4170bfd09c60008277077a09c2298c3c9028a045c07c4009801214c23e5c3c30ab1140e1e185028e8f08844b1822482630f3420b8111030a041409840c9819203321a9c353122902ae1e580aa86670ccc48946c780021b1a26fc74712210f661ec84de816f02dc48445b38b6624222dac5b512111ec63d889128f8f1f1c48a47c98f9e24523d6c7ad122511de08e84768f8b000413847af8f5e244a29ec0030a790f3e1e788288e53))) (q (ReplayFast.packedGroup 6 0x244c1c98083066d29d635b86568193010c06440898d4e15542d94085810a0222539c043019929c6486817d127a05fa537c23d039d00ce01983b294db09542354a6b88e201a40634a69986a244462a8c570e2630843f344b7896e1e42533c3870646247a1bcc72905420de41da4a65922e12dc48a87850b9927c605980710169066626a89f0832f2cd459b819703320eca33cc5d30cf1298e13f84e494c30584052816294bf073c05381d280a3035c06c8920809f0144027891091d333f445088bd0a72120c6808d0f0d3620842ba88e91445297613d83e894b7025c03881cc94b3042452bc02f0dc704fc0b0428f8dc60a3c488497187c2121c06d8aa092d7133c49b492b921a04440c2817c901720044058922889724b4591890d1622274c2258b2b167d120e24189709137120c49548178906205a2b9c573113512ce4b58573096515ee241857a874f15cc1d34829925a20a2364c9690d9111f6496896907fe11f4620449392d2124a316c92d07fe18b45d0449992d21262427c969109d2956496844a87870ffc49683c2887f24b421f468587fe25a4496868519191246496896907fe12423fbc3ff125a25a43fb47d7925a0ffc3eb45f9925a0ffc2fc44b187fe24b44b484b118cd1b2e1ff892d0d95294e1ff892d0c5a2e6a247c92d07fe123a1fdc92d07fe0fea243c92d07fe121a1f0c92d07fe0f8224bc92d07fe125c5bb483d801620f245ec48311790f4624183d0904b120c41246dd89061b7234dc4830d35227e4b5889e913b25ac44e44b98ae612e225dc573197a12ea528c96b19d1293e4b58cea949b161c2c583b08f57202c3d5428592120e0405b428385060a1448949b78b0e162c23448818766189413e83ec80b3058402c8166828b05140a483ae90fb21f444089228f5f10ec68b40b9817224d405b47ad8f5a26dc3d74a4b8efe1e041d84a4988b2045c23541a7834e0eca523c037047a238a522cb81040e2e0a521c4d911ce1d1a520c2ad05620eba51fc9170c6623443be4a3d8ac616ea51dc2310e8d28e648983870aa5176e55b85db156928de26a84c0946b092c11242ff905623942e742fd85fa0bfc4904a33902a1faa4a1c909016a250c05c45618ac22452518c07b03ea075a516c109145928be4868249023605fa4cfc4a5133d28b601b844f02d528ae61b891118b2316c514c303187e289e60f8c2893bf14e44108575144526b632c89ad0cad0fe635b863107f125b62b884d90d1120be12f82330a2a245a23dc88310f1002e496882f0016274c590400b88f6002a4b5cce310723392496cad902162b6a241c92d12190ffe4b583ff13be242428e848292d7243c241803b07fd25a64b4896d122515ce6608cbf144a15cc4b5890e944b0e544844a239ada119a510c24d12f9287e0a48235142225f2024c13f0091115e0a0845708790bd6270861705e928764848235005602ca50dc10902c100fe01f8029004d28660a5814d10e123be0c288ee942f2424229898688c7118c22c887881b72adc06d8ab4942b242c509c5930b2e0ec2508c2a3005605bc3374a0f86f20d443e3498f921e1fc44c7404980920a8a506c9170f0a2822151c02b004d0a6e14d82a309150a06140826f0b89282e2e482990b89282648b88d10f2524662af8918940f175c2ec8922940b242c2e9855f0b9100f6014803d004d280e22c843c936b220c4da4a01921e1c9c394851d08a205823e5c5650f9521b643688690ef927fe0a589fd849a15c2443c90f110e1c8a4fdc911121a046c3a78751009e118c235480984f220224fcc51d027e009a406c90d00962434230811b029211aa357c6af026a088a404c28d0f890e56404880d072a243a404c809122527de485852313e527d6017802693e7242c2b5852c93e308d40a0822293df148c486824d1215031606283b293db243c27083b50daa1ca24f5c309076512b6256892093d302440374009919e00224f3c91511a215ac3ca499f8106267a4f2ccff1a19278e5c08677170516c624f83d88863138434685b087f3159432b43e187f20f8421849e185620ab44c349df890600e41ff49dd89c2246a4edcc5513b330a461f49d7826a27424eac0b700ae02ca4e9cb35031a2cda4e8c3b311b600c43374929925224524e5c3cf124525e62048979081915863ec85610f51271e6788cfe937b19ec1da49b980f618924dac451132926ae03d81fd0e99269e24684ae934b2d645b049a1805619ba4cfc109039d266612682228d9b20d43664997970219ec5c1499582120fc24c9c65d0652195a004c88d00111b3636686c69323118c486498f85060a824c5c2b9056a0eba4c4c1af03620eba4c3c1a3034a0eba3a5c9110e9626ec26849858a461d2a4bec235026a088a4bbcc7318f525c667e841911423404687892a92db2f941428be6927324e448a496b997e0e64660496997ca0a0c5f349298ac61ea416c865c8f93104c49442c38f920b0c3ca496791a215ac35e83290cb91e4e2e689cf0f252546332895092c72adc55a80f181d603c41d949618c020ec24acc9591215115622a892092b3093406349518cd6248a4a7cc95195125366548cb692970e8448548f1809623c214bc29f052e122a49cc93909b61ea24a3c91109c20ed436f8750927324544d28563120524de1c38370926733d46808d0e926309342b5890a925f) (q (ReplayFast.packedGroup 6 0x29e44858aa10bb60fea243ca79090e25c257acb6316ea2bd2596c8d7188524ce25c8932932b110c4ca4b298e061c1c1d84487890e0f842ed8aa2964f14643934b258c32180258fc39b07020dca371c02b0dc52c761d9827d09e12c6e48480d516090c56625831518992c6623f8b8b173d2b5e1d38cf089d708bc27549af935e1df252ec19b0451226e11781090f9e01640b380930182189452e83b2891303fc1f540958666025419d4119823203e223fc96108fd11be4b0883f16f611bc5c7884f17462224244857d11ae2254621857318b222846368ad711351b264b086c8962f2584244484d92c2213258ac96108dd12464b084908fef25843fb44b192c212c2589c4a502122c3e1f4898d07d52c3646886230ef926be4d785ce940f22ac5034a9b8b0a2a6a585c39312252c26124821e960f011c0134b05921200c44604a2392c22d9c41f8b7908de269451149f9809627e2581c22f11f105ee622817a9603242c026895895ff0424117898700f2073a57ec5830d4e1a8257dc107082e0fc24d2cb8f0e2a1d0c4d24af9894a073a41dc451107620e41f54af798961d7c6264af583f22e2a579cc4b189a0f9c4f549038ac2240a578c0050769168603d80bc83ef07dc0f88920811f023c2d046179896185c6264aef9222118402682ec95db10ac486822f0e8d10964c8842510ed2bae48b85d30ef92ba6254879094ef245c41588e514ed25865d68241175510fe21f8b2316551fee2c588fa8bcb1fec4b045df8bbe17941da4ae784fa0fa2572c083047a073c4b2c96503992b8e01c823d02d120c6487872510621ca2570c2530d6e15c256fc6e10a4a0ec256ec56b14150ce6096814f06712b6e0da81ab0671130e48484c3075d0a2614487c48b2316442ca83b0955f244402683a105d92aa60c581871241150e2a48542938b24543ca89c50f8d2a9e1d98611010202ae5538aa9155e02aa56cc4d5029608aa56bcc7f1a1e32546808ca909722a122d2c5a504450e361c6890e95ab0e844c5859e95a708bc4c3822091f3066c47c4ad18d6e160c2e44acf84a6092432e4acd91ce10ac35b85830d412b2e11882208f1f0eac1b9428f851e24522e9c78f122916e611882208aa324242a885d30b712a4e485881f13e525260ea894903ad29de3bd896e949f02041d94655845e1952524cb8104062e0a38cc4a9039d1c5e38b87190a2925be45b89b29097297c1d9483f909620fc5c08b8316f225bc5b64a2d8fe21dec3f549b3922e172c4d985ce942b16442ca84688a63040429848f5954229e41f0489f98963134181876d121d227609a81771066068c47a44bb8976227a249c4bb113911fe23f8492887f10fc5a1489f949e227a255ca4f19ed126624c8969095630ca48dc499185d235e24c8c2c91ab235448a43dd9502088c1268a14862f097418b43db87b60f7454942258462261c112484189aa08c40a588f890130ad418e8808903b244c25288d68feb12a453b42ff85fe245a3d6c23d1459051e0a38a488d9b0ef440446af8d4e1aba34bc7030d9918861418841021212a41f544e38f161fd2210c909070e138a151c04705450c6e6848d0b063610822aec7ad1225151631085450aba150a004c81d0011189e48d890e8ab7189c2ad85451185050e0d481430d2e087a384c8290e11140e2a485690a0520b641689088f271e4c48b4ac98e321c5c1d84ac7875620541ba4ac591761732561c8d10b992b0645b8916957f04240e644b9996e12e255ec1490096009a4e1c91713861c6455dc4690ef92ace5598916957320ac45b85ce95671dd445d862314112ac648a877511a21ea253ec77514f92a7e3c9891694fb11a445d862314f9033e4858047019d24f648580cb127a03322b9c57311390c466108c28854704dc151430d861a0c44490448f87f6123c2db89d3164124fe54f89150e82244a027c04f1219168648580cb127e1682557c06700d6074a556c90900f61bb2528cca5074f294465a83a6832b2cd40ca8b369557242c02685789553025404d81d2954f01c404b81d2954b1adc3504a9f993a0d3464f40df803e007455b8ab512c6037c48485db12152a762b58914929b32544a684b88623312c1888c4c862f1a0436886c6861b3134625830d062e260e4888713121d0c66625898318990c4618c83111221209e41384b29537206c54cc7f30fd52a5e37d845110f124ee0b4893b02cd1bfe1c189128227105c08989788a8f18842b48900857716242a3862115110ace09e813f075d02e605c890881df0aec15989110dfe243a074c7c901d203bc3124a95835a0eca549c6250127073c04981d495232db43a18b75171528ae252808303b125c64848a8d12e1288e4278ba3111212242be8499112a30b42b98c43113a31644508c6d117a31fc29c8c95144632a42ba8cb7104212e4499c69b149e24ca0bdc17b14551afe35f890c951f00c43c3c18902d518460f9861088a724241c3845312111e0e3c1878707612a263c385690a851b06252827d0d81106e06b80d90836135a38acb910e2a2db45ba4a87804e0eba4b9c9e3132e0ed2210c42112410b3e11a8162859b243c16789730599145e4c9865d0a2e16ea53bc8bb14ed2a165278cf4950725cc19b4a818b3a166c1d84945922609f44a24a7f8c6629f646888a8928b244c19d8945066929ee13e83b294ef) (ReplayFast.packedGroup 6 0x7c00d86c090830ee409c8443140520260cd8840890b0a7c242442588a210923bfc3bd1011051e0a3890c8d2f1dfc34b4529809e241c2944479851e11e25afc09b16bd2bd657a8b76926732544994bdd8fe228ca5e4c42b165221ca064c90b01aa0322330c0750cc1258e55b8ab51792258a53ac56b14e90a1e14387c4805f0ac4017463f80f218fa5edc67112452c0e09a8b0294a704dc09983ae8d93294c364402f826e00ba5ecc61d0d412f5e5c587da8c5b321c648447f8c5a11fa044c089121126fe39389bf0e3d29761178a5c97ab0e1c267891e8f8720645a142c1921619e43e182c0926b16dc39545ef91ca1c1440c85ee8f971a6c2bd87ca82cb059c49a81648897112c5a94b9d98ae2e72241ca8509052f4e11a813d16dd22162cd8ac88f57243459189d309211ab646c88850d5a1eaa47ac8f5090e288454540e5956e039455a447b905611ea1f9c3f312aa0fb25e8c79f18e12f3e126822a822b04cc08a4bcd806e113c1c58a4105a92f2e1e68af2979300142ef47f78bda1fda5e3c2b304412f1612a80c697870eac4ac423b830e08ea534c4ab1a0120966258c4d15ee20924d3cb11121a2c8c4e989a686332e7418c8a68978330fc5d744eb849613aa5dfc98704552ef6084844d09420faa5ddc49d08260fb25d9c909047a04240b38b9517662aa25dcc17316912ede5bb81f91715206e40d8a131459058601b816081db03b40744049857201225dac2030f652ece074838113712e8e41a85150da211a220dc909082e106c4dc4b3f889e295a54acba3162d296652c88f690ef20e45cc468188561a0443b405f80be2a524d9cb3f16a50fde1fb896881fb261c07e43f790720fdc4d984a907d125be48b882b12dd1f763ee86c89763113c44d4baf98aa2e724d3c6c50b6d254e01c80370e41074e40289a683a307444a981d2975b16dc5b14bab8eca2ce641d8872913f066c3e747698b6e1f522afcc4b189a227c3b4892284d3157c13447538af615d63a985748fff2ce43ff41b998aa2e7463d41b7836e06e40b3430998960c24626496d845206a44b64ba9845e04d449d4ba7934600144b947dd96da2a2c484890b15422d5c2ed8a530fba1d0c5ac4b7796c62dda52cc22f14b12e8600285ec96ef2db45488b7516ed2e7e45b88a896d72e7c23f4b57951624244858aa10bb61f5a4efc69b13bd26764ce8b9c934f13844d34b4b8a361c8a4dcc943121200c44dc80b8847708ec0b144038b220ec429284028ee708c43b94b438fe21c143f547f78fee12443ff8a9b8606307a53cc7e70ffd0b2e487838b059505ee48a8c870e8205ea51ec4690d11288e485881f0ad61722456c8ad153d240e48a881f1205281648a87d91479150e318854293b706a4319822f0441267661b8911121e308418189da8a8715a42a14821900a1b64390417b912a05ec2b988a08f970f443a988208f13220c37d887a8dbb208c3c444b18ee212c20bdcc35185605ec61f8b9b14d231fc36e46d18a921f2a2e3c6d109c509a613582690cf2171c4ce8a0493472e045a38b828f87268c2e346dd992a2e746548c7b0db903f607e87c2934f189c28d869092d30424361496191ca1c3c54d44d1922213444ce8750925b149447d48258eba0ed2410c5390aea269a36ecc910972329454283a71a0233c46878cff104a343429c86dd134e1de641085748d8712a445b83ea89671de45a58a22891f2d0c53c848e87ff1de453c8b4312c212cc4b483ff125a1b0c659446f8ef22d2c23748e9969623a2241cb4b09051ffe3bc87fe88fb2d0c53c896108f918b653c8b430c59224e3bc88928afb1de42be43c394f20f0a342c77914f22d0c4b086848fef29e45a187f68faf29e45a187d68bf329e45a185f88d9729e43654a5394f22d0c52943e194f20f822dbcb430b6d125e5a18a79092d20f65a1883c80172d0c0058b5716d514e65a585388aeb2d2c2ba4b9d8ef231aa5aacb4316a92d4e5a18b5297371de46364b998952172a5cac239030e059a258c70f096116b62d685c89727244440f8523128d2e46488881f1713149426f4b878be2146c29e4b85809e1d2a493c667124d1fce07f87c2805f00bc58344b18fe623b42c78a3289232d0c3bc8a7909221ffc5a684b093bf2d2c41289de96ff20e450148c9931223225bec1f916d92dde5c68b590fa916be2d787208fb71f6c23f4b6f806e2dba5b9c63b106e2baa5b8c04f08d52dbe07f8161889e0582080c10115f12da6441882b10e12d7e0da80f707652d7604c805d15292d3e5ad8b4e8593243c22782c896b7245c3bd8ac496a3042457c4b4f922e1dec2e684a90212073a5a6cc35063230da5a5cd5511aa355a3bccc611696318448a877918c52d2e489832318c51c565bd87149693242c3128a6b073a0e943e4494b8b06252c2cf4485921e121415589bf0e4d2d1e103820307652d1609d890c822b03fc08a4b43969206a45a5495787e6255c1f74b3d8c221d321ccc399121d2c9e02d83b28603243c4028b26859b00d418082cc967713642e74933995224ca388ca851a011c2e38587110761075e32281d696731f9c599c7dd0d91075e30883b30102075a598c90900fa0e4c05c4a31821208f4518498186ee26041ba4b2f8eea24521b9c3a106e50fee1d0837681b729e44858aa301b60fea37fc5d30f0a1dd437f837692e3)))) (q (q (ReplayFast.packedGroup 6 0x2ea055c07b01551b96027804d0b89183635b86e4834304b40d082f8811f242c069808e8c0b04b40d082ee8bcb044420b89788b8f07cc083860c8b6b01341d08aaf0eb60be22d7c82b14fd164e47389168aeb269c57a4501986a2444444886b1896313457b8c430eba235c4b984b397162c5a23dc67715e22d1a237c8050b5d10b66488afe8837239c41a88371791100e46b8be087fb182c30285e4811324242c580888783242c35b8402852b15ac32e428591ce29f20a1c295122e050c3ba8914828726440a1891711ce18cc486891512de118422f8ab3141228fc48884a9107220d441b810907e620ec5de8969082e1054227890f0df62eac5e4813b0a86242411e89d114b601ec0e681fd050a1f2214ac459121905ee28d85b4828705ec117890d08b21184488845f028604d448b8295121e1bec2a084511106042459c8b9500b205c40b984d9098e1d9441c883707de2d245b986fd14962e8a0bdc90d13a62c4447a870913662db452a843f16ce2de44d2800b107e2e5c54a849908b2118461a8911028604d448b8d41078232c44fe8295121e307c37d871311ae150443a8c4308a2220c62c8cfd162633bc4498c7108322ce40b88b23134e25f41b08af516d605ea14ac917165e0a521e0c917121a11642308911028604d4387854107822454228896913b6283206dc909151a036a1fbc019002e006c4e843b798b2224a1b0ca8b1212242c5508b570bb6072a12ec6fb08f5072e59987430d91050e48b81430eea24520a1c917121a04d41178461122224540e585c7116e25bc50484d90352050c28a82290dd20a4c23741cb922e243422c891511a21d0468b8461186a244412e822f1a82072c6588135172e274c5b68b1114aa10fc6778295121e307c20c8713083613646438501098e136412e8295121e243423089110df61c4c20c8c1f045e04d408481b719de245c22c891511a21d0468b8c3508be35045cb89d316da2c4452a843f035208440d28a090dd61a241fb8cfd1072215c5dd83f307fa10b420a8417098e243c37d8531021208bc4eb801700f6296c0e681fd16be24841c089b9017a201428e802b110e0ebc3ad83b706c20d743e2442d92122a2c40284870e1226cc2598c710f4a1c8429d851d174610b2280c22909ee2c8c0b8890b16562ce42b5881f1366114454b87a919fa12cc638899f0f36242429d8ba288df094c5498908885b19bc0c381891771106e14a890f121a118448887130832307c6778459122a1d0468b8c351a82245c6588135172e274c5b68b1114aa10fc4fe890b154215ac40f83e10e1226cc216841b0aea06a45048c87156233f45e884b2885b1184488813513fa242c40f856b122e201448486e903522ac43cb8a088837216c48b825d16b224344e98b11026a27f455083e10e1226cc5b084611222116448a890b103e15ac14a890f0df61c4c20c8c1f19de23443a08d17186a295421f8b651a8232c45cb800b0aea06a45048c87156215843cf879906f233f463889e308dd0d6628a83270d790a56084822f122e243409a844f175205c41148915035206945048a590d8509765598914839724345a181cb085a2fdc487870506b21364263891714ee1dec48a810908c223444888bdd052a2ffc48b88d104b6097428186390b261404375890b1072106c1f94bff88d2173c54b83f697f71b243eb8bfa97ef2fdc3b8891497ef08bc486813514ee245448b88e5089e042459c83f702e22fdc5064bfd8e2630825a1cb430ee224525fdc74316652d0e4868135122a11844888815122e23944688bfb121e2d0c4fe82951216276c2c984690d112fee53b891711ca0424117890d026a113c5d483f702e228345fbc1a90451050e1268142967308bc5fb455f967221ba003c55f000e0c325fcc911186a1c4c53c4bf78212059a5fac005124d2fce57983cb0c2d14ee48788050a3214ea0e9c90f0df6074a5f8c56b0f5126ae57989ab06192fbe4888c3706062f0250dc23d14352fb602880b69597261c56543f58886042425283f4892b25cc00189a288cf125423348738e0a23b443945bb8f5226ec2dd4beb849229725f4c9e30bd92f9e48d8c4297972f2c30b45f3956e17cc55a44af986e2444615892d187e307c1818bae891b123425747ff8b6e1f543ff46138a92184a548ca9116d5100e485856b103e0a0420140899212201428c8088940b26ec5024be5846a04d45e74be387c21b125f0cc4317bf31645a94bb7990e200a2bac22f0e8d0f466798cff1a221a6c1e8848d0aea12ba5d9c90b0bbe249c291848a974b094c11445c78e1a171a5cdc61d15f915ee6798cff1a221a6c1e8849508ce15d62ba857b083234325bbcc1f12592bfe6528d01074e12aa4efcb5916c21cac5db46978dc21a5a469cc9719511b7646986dc925b1b5c5d78b9d0e2630dc3f346c996b217e45998b7d0d91150e2c38542914f12ac68084191a1e229c4ef426984d2242a426c013001a2bfa37ec6fd0b0224b2298c3bf034614c224cc84d09312c5658a8498909f21344274539962a213a24ac5390929123629c848c91272e6c4494b55973632025a9cb9b18fd10fe21f8b54962f2e9458b4b4196822d4a259c00b09652dce2098bb290371be440d41d383a6243a4b0c77b12c10b36166890e9297163c4a54ad196e6245a483cad112150c5e12c83168d83) (q (ReplayFast.packedGroup 6 0x174c0a58b9101de0adc15e82bf085210cc157883300d2345c5c882af121e0adc48882250a2203bc0a584590f16145426a8775122627242e98091023a182c18f810b02ee1a342708acf079611ac029804f03de0f2c68b86af0a9e12a445c8ad683df24241c38ac709be345c0a584590d7e257a0bbcd1708b2052c5c880ef056e0abc4878091023a0894288860b02161e2c28a8775122627240bb83cb0cd22b3c2358053009e1d2c35f895e82ef089428880910c1604743c28d1717220abc15b8911079220cc219842901de052c22c878d08d21e2c28a84d50eea244c4e485d302ee345c22c814b172203bc15b82af121e024408e82250a22182c0858911079220cc3c684690f1614544e4804f08d6093456789ef1216249c40f84d110c621543e3890f0eea244c4e485d30fc20d7c50d83790722266c57481ee82ef1d3c3a583ab103e2b1c431885511fe242c1c88909049a1ca4094805305061afc5748b1d171601cc0658099066901a64c3817709f201a416c811d04c208bc11542d9922605dc27c8d17121e24440a584590a2a0b64001801b00a6093420e804f11b605f216cc91302ee345c4c3807908b211a428a82d9122601e44c38d1709aa0e1c51a823111ce1f8c125884a85b324241928d1709aa2bb40a584590a2a244c36083fd121e220c27c824b072204a419c824d159e242c16c881f0f8d0ce6117822a864b19541d9406982ee13e44888d1709aa0f2c045808d00d2242c210881f0a0e0c9412986b70ae10c96488890b103e243c68b8993152627dc2708b93076a21541af8a1b13361ca2125cadb0672102a106c913070e01dc19941ef866e01dc484410b922215ac2b187bf121613841268b710e9d024668b8b91055e0adc1128511079220cc2198429057e0af4077878d08d21e2c28a8775122627242e9809109f22272048c90f1a2e052c26a82610ea20c940488d170296116435f890f1222135408586030c0e142420a81ef10c6215457483eb0506092c48786b712161aa41d983cb011601cc27087b70e521c94106839113362ee40b3424b92962f8432d41ef9222092c35b890b0d520ecc1e5808b09c207bc3a5409189da0244464894b121624244738afc8ea3345c0a584d5164a1804432824a896f055c284424b9222087c4a580630cb61a343a584d103df1d440278bc28123093427686630236092c4c480910cda191c47384b703dd2f8632387909723345c26a88408253243c27086fb169604a24efc081039910ee4cd8724844b345c26a8b911a2e08941dd82bd0876277c4864b919a2e210448649df849a345c26a8987045e08aa3fdc70708561fea335c911121e345c34686650cd61d2c42a888b111a202c391495f9a2e10cc214886310c213ce3c8869509522c72112c3bb0466345c26a878d13921e2c485856b12be03bc15b82bd055e24445c8890f0a4a207c432890d0e9e1bf41e087591212277c112841d9216244440f8253049210744c984f29437283c1af872492bf345c26a884112190986129824909d9091e13c83ec81bb091c06e826080a705fc029846a82bf08f40848a1b12be057a5eec7b302f3257c0bc43fb870e0fea5e8cbd1122d2f6648b88eb0f0a2f4647a89cd147d16de6a085b684e30a3413847e389521e42322c19b045e19123efc7df0fc6248a342cbfb17d22cca1ffc685104e0ffc3a08c7295732ae41d944f1876609ec2784bc9994e0e9a047c255011d29c648683b311b6028c53841f7860a07da5e2c90d11b60ecc0888a70977324240c288db09ae1d8e03e80b88ec301dc05c4637921a04e422d89628b67042431b4397872e16c2236c7630ec211b2120c241046a16ca5d5c909072627c2541c91315060cd25bdcb6116f626925c5c06700da0cd2403c0ef0e0a167a1c6c80707192df6228816696e708cc1fe4b5781de0aa45b4890e840b12741024b43850614ea597c90b07422c02593c6b712cd15d62ba8b169613242c0488bc495ff01d45374af7874a0e745544af5808e0eba578c27d11b52b5e1dc8625132919c633880f4944b307c5fc439187222892562c91510322fc22e0c4f90b82031a55fc6a7094a02041208abe958718cc3be4a618cde298459345ef8ff21e142f74a35834a28ea4efc1a91475258e0c48045078d252e4c48b088b6311342d848fd898e132c490424b8496262447e40e1921618943e48041048e038423848a7856e252a3edc231033628d22dbccfd114d11fe2438829165626cc36285b713be2d642fc847f16fa1f6a22bc44308ad1a1e00b801900361a1a18bcb29062e0ec24a8ca4912c51d8e4a8876308d92ae6312828b081d29fe083841707d9171e37c8bdc8157171c0554a7d87360be2537c10914dd27ae26d80850f610c4e18989ea94ef0bc409782ec94b30d4c49347b384a61eca525c6b717b1282e40c82d693cb15f444a49b1948a2c624d4c28b05f60be216bca0b05ad2496308830b03ed12be09c88db03050f9e122892486132ebc257830907ce268c5994979879618924b9cca515ae1f12055c61101560eca277c4ef1352122a47ac9170c662b0a21ec14b09aa10f2435c9170c522b120c7c18f1241216e55c8916815302a40e64205840a07323e2ccfd083227923d9c11d08d508161028201076506ee0dd81c70f651e6e4e989b28ebb04440c146598cb226c432d472180f6) (ReplayFast.packedGroup 6 0x210415f82bd003a005c48a86950282198c34c86930d3e084c12689171216285435e858315d2047408583c48187245434a891309aa2104077844302820ee433186990d261a7c35485990b0615ac48482af056e0af415f8323046a0e1c47f890f122212bc32b82d10bc2197433681310186084c48b83c5142a01dc4ea84f2818724442b58993086219742f083b908b20824338804f01861b7c37a80e907951aa6485824d09aa21040a082bd057e19aa257c9c9122d082622c85e1095e006c01082088d2b1a5448a8775122d1a5648a822f0886050426a884107721a7c48b88f5147e25a450a812112162f3c15f89868d1b0afc151443d855e10f2338c9110cd21a343a7804f0a46169c1da800511b519ae1178bbe8cc713545814661873a0df44c043c5875e0f143f946579212285c2d2465589521e42322c9110eb226122e2c90b04a615ac2e2460d83521df2305c231130e08a21d3c3a7176e329a303c9150ac61f644688775140a2ac2301c91710561a522f5c8d10eea20ac5cf42818766189414045e1823a046c32b45df8a3a0b1c39340dd83fa03722e3c83508d2149428345c1888617fa2d4c90909ae1d8c1d9443b921e10ec394403b8076243a2d2c23d133d1656082818502c900f601e83ae8adf04e4501456d95f625d453f45578dd6245a2a7c43f16222952112c225121d042e08589088a8718cc566430986122442237c46f121d14f63b887c285a320541684507845a1fea1d6c3ad0ce113ee4b1890c811f023c48544ef856e2d5a268c7710b8d1316306890a89831adc5cd43979322223a153c9170f2227242e54271854e09c2121c243072d122e12985c0890713bc485447b857223c222dc67b08f5067e0cf866088af22d435644398d761b72219c7770a8507160e28c9c885f006c00b81968853008400e8196883b243409a8a2e880b33bc24143fd91b60592062c3f1018a059a15ac2b50572262415a898b0566046202ac2f700aa0bb21fac645154d0f8e084844f0de10f665bb890e879f1d046398802817f02fc48943c19586245a1bcc3cd0bd10d464588a068673129413c85b2864b103c4ae840a81cf039c1e5431f84f2130a178c7590a790b461d58980850309f41f941f383e604c2130c109094a25945a841f583ea277a104c3b90766189413e83f4838b327c49f892e818b0164062419985fa0bc20a3c91304fe2072029cd1709aa1e1468b8053121e1dd448985d3098102fe13a833280a708bc68b8785033202fc3ba89130ba613540a081c5121a0984126822b0502014c68b8785051e2434104878d0f1610ac41588e70f121cb4445888d0e7613542e984fb049a1dd44898a3703321ed43e087bd13921fec0a381ef05a21ac40d2831f1a2e1354441882b034a1e4441988b11156155c49185eb02510c7e3c8883311620d42168cd1709aa220c0cc831f0336069432e883305a20de218fc82b11ce1e24445888d1a2e1354441882b0332066c0d287910cba20cc45888ab0aae04a41e78bda850324241c38937057a285a130c78d0f1607142158d170ba61dd44898785146e050426a8199017e220c02987c10f7a242c35b831f04661c1c1e08595050224442e4832514ce242413083390bc22c9a18fc90b0d6e1e343c5842b11ce345c2e9877512261e1451b84d51056066402987c10f7a14440f783c904c224241c3893714ce03bc419891110f601dc36f873b063e02e21bcc55702510d46455855713950c7e2ef848a84c3242c4838acd0b52168c2b78678838b243468b84d50282210415e82bf15a5066626a814113b502fe0cc80bf00a61f043de89c9038a243468b814109aa23e20e2cd17028213544848443038a094c115890d0772280c15e82bf130d071668b814109aa13b44c9890d04c2050426a8443049a14b41dc806914062444077873b03890986115890d1a2e050426a84430772280c15e82bf130d082648882b7063d071608e8253051e0934485852d077201a422c8b9312f2102a0cccd170282345c221810900b1052e02284e881db243412686a8817f345c02987c10f7a1e143ba89130f1a27242e9878b070e052c4c080ed1226345c221828f056e10bc219843712221b7c0cc8d170866244c221843713b60e5c157842f056e03bc1c3839d074a098405f89131a2e10dc1cb84430f92071407f83e307be0d420e2c167030e243205fc5090816103c07f811d03d620cc4d6865b00ee094c51c890d038a2bdc33785a70072013c05f866b01710666130890b13b60e5c1c38d1706f20664473842b0d6e2e6c1e580e70412101408e80e90cc503b626a837081d3199c5d940e781d203b4073862487972c141e54199870e06642d282530cba264c4938bb3000627dc1e5c82d0c490de6205840f023a07ac4d68a7504a606621a8c20d10650986489810901061294284805904c228e21a7c90912260e1c2108231010612944ea8a3915f6026458e433984a619e4486824912cd0c961a783510e490c7e22d8aae85b3242c1d0804d14d509865af81cc844b162c47d85190ad907be3c6878b07fa14420a3c3c9028e0ec4526804f11f5069e0ac8157016505de26283d88297345c21c87af126d042e489838700ee083405c83370132069a048c0d31059014e029890c80d30ee426a82b708ad014e112851107921e343c585151a2e13543ba89131392))) (q (ReplayFast.packedGroup 6 0x2c8c2ee49c5922a15ac4e2421f849a087a526c5fd09e1252e4a5890c88ab117c22a4a35948e2432519c9351632269c512c1f914050286486804d049a028250dc3871039282e4858aa10bb61b2a408c9d313651fb640887ed0fd5281e4e98768940b04d45f5470b894a2b92116c22d12221c2c5c441f783ee0c3c3084925952a25020fbc1f71249271648a881f1389280e5b6876893ff2dd425943e187c22d045918be293ef27245958b4116222f8a41ecb110e111e4e41e879293bf1cac4b1883f05a6277a1e1c9c9078527c662d8b5293df316c5aa489398b6224a48dcc5916a9079648d81e493db246c62248d791ae07924dfc8d7188926be5c68b16934f2e345b5454f8a9e2d924cec54f16cd002e2a7800a887f10fc5b24963887e2d9a395c43f0015123e247872a8fab123c3ea4709891e2d8a243c4870e1120a6243882887c30f84384433595060cd2251c13509451f663ec89148d5304d435448f992c6245a08cc2b3023118d631a8b728f2b1e5448a48ad915a245a461c01d11f113d627a890e8d5f0e8435740918122242232bc7850cad171612685c486130c244ce40f9826603e22d6c5ad121518e64d7891685d7264417546318f0218e2306c5650c62230a283c8390c19096612c85068df31be451949a58896153c4d289bf134d267e523890c8aeb153c2258b67133e2db416989bf0aea12622a3c78d0a8d1e4e41f879293c7093430549df952a2c523c9c7931629272e472870510e100b6016814905622c1a4e4c3e11051051e48984cf028d26fe1f084871546130454649a596ce2d8c38a42d396da1d0c434427b84f60b4a4cfc00b16ce20fa4cdc511147d265e2a78b5900162d9441f46ed8eea24522fcc2b10dd903e608b80f88483201428c8240839717e40e54993944a243a376c387055a00dc261440599de225c2b9894d080918fe190863e873324243768399016d260648583a1130126164868253023a2f724c0c90b009a2c224b2ca49095d06c64df890e811b06ac1f5407380e6023419081b10f6d107e25a841e84ab007c00b82310c2201ec0cd874c82f32434230811b12ca095402681788f2b15ac40c87948ec31d8448446a38c3a1a8c416431997de0c645d74979835228223f3c08315f111d62e989168023004400684cf08e911765d78b9d169a1f9a1d4c3a908ba107a0a3c9130726051a4bbcb0b017d25d613b83ea92cb2434026846102c51b4648b878d17a118e631c86d08bc701dc51c4337922601e42f14335866e0cd41c882830e4d128e126866a847f0d1419f8aa882ef128c11f838502ed04664c48119075d16e626a85b892c7234428a877c92bf2344344495d922e1dd4435494b82f211aa4a0cc37122207944448a9b11ad0c1e18381f6925f04d44fe429591a20a52483c13908862dfa1b9c38b05520dca465c13509ed22b646588ac91ff20ac32747fb89aa27fa39ec91107421fea2d0c0d30b41111e4878037088e0e2c157873c8f272dec54a4773934a2de43b98b6c821f243409a810e8a6f12a432a85370f2523ee1178bc68a0b0e4448f42eb809e0bac28245df8506177a47cc017003e2a9a43ac6a50d56248a1bcc37903891dbe3b78c9c864b0a2c20a832490bb06140818bb48d8b0e1c1b841e590ba21d45a68c4283c7078c0f280c68bbb121c36243ad8ad6207c2e840f58eae1d541d685dd01e9233648789e3132e2332478c9110df6251a0f5c8d503d523362708b4b13d9058e486811b14d902c604a833311b602c40b147718ee22a62458cb2b136522764c583fa911f01dc3db40b5816a27c4530487b922e239c1e0486996f22e3a433c0e5174d0b3607782cc90ab244461a87131781212e0768bc4905b1ac435045bd8aaa16f23b1cb23121a2c443b144738d4611ca087c10f030a05fa410c0450312060a053c0a70182059a3fdc911051a2bba0f5c11d03d629d23e0c7c112191fce433886909811f7e47389168fb3242c35b856b141516be47385ae8f8f1adc2b589928f872434026890d022e1f06230846a8f7f1d044bb47bd91ce2da23c3c5190f0d1ed664e8343193d1ebe010801d0206236c5d4479183122ea23c4c4a901251e1e410890e8bb3242c2ec88130b911dde027899108d51206240890a87970f2c48b476f8fbe327a3b1c9d308fd1d46084805882c304240b044f5900a13d2012c90d031219bc01285a683230644490474f8c361bf22a6c54d054d1d2e3c685668deb20dc23485110acd1bc625482a68dd7243c1c9803711991b7e489849b06920cc20a5c90d0312052a36ec1850cdd0a1e1398286806b00d43c344738d6611ca357c90b07562a7448346ad92220ecc189828b0c3d1aa61d988db00620b3a34fc25100a11a562ff82090ce3007c2d446639216207c26246578eea299c489417f921a05fc4a081808bd318cc55243ef81fe0efc1f743cb90560f2a2ddc90901a62cc2279c5bb122912be2f480030389054626a876f02a206c4419896a879722e415343c5920a251a061c6951226245406183c507721a54489844307961a7c48a80c317a10f2e2ff869f122a030c0748209003e245c51f8a15136e242c1688908878b1a7c48b8a3f142a26dc4858909046a2c6a168c3870b51022e039808b0f6d08262ff828081d312a447a40c38186245434a891309aa21040a082bd057e0c8c257866b09aa) (q (ReplayFast.packedGroup 6 0x2644027886f09be1b8421541af903e160c2ac86290d4e2c9c468856b0d6e150c48283ad0f1620d4370870d076a1f441af86c6822b06bc1df8114891726dc2a3846888db1bec33a854c80131ae40044179921605e448583a11556093416c8b2f09f2118409a8693026a01342308629122a234432c848b08ae199c026824d08c204d442585a70f8200140c685e1076a02842368b868d27243c15486cf10950eb629185d507591a3e5b6874313fd1a2e353825901420a42334c4d510820afc46443ed85060fb2220c441087917c6542894d0807307c4878911186a1c4c2014489894e12221fecc2910a90f5e1eb83d507f916ee48d87b313dd0b4600f801d002e0b444844593956e17c455a42cb808e0602156c2ad059514ae22785bb0411010602085a6884b30d44888be70a550b3627d8991084a21bc3b282cc859700dc22782770595163e07786fb0dd500f64c5803c88c704d446d846310950c666158c3f0631162e2a98a7888c72df423144738c5211ca2c3cb830cee2e022bac021003e0c522a9c26304ca185a136c26b04da185a2a2c01700320c52295cbdf17fa2bb2071c9170c52038a294cc1f07b21b5c4f7452191ce23fa1e2c7c7078903de07b890a8593243c01b839304fe1bac4bd82c88a371ce43a288788a0b08fc1d9448b8c3a158c3348658872f13e42d642938f060e5a148c29305221a8222ec04f1322252a1e9c04f023a05f21cbc54507610dd63fc85048533117463d41ed96562042071c8e70795028634581ed09aa1a3c59180e313922cac408899d05320b4c5b689d3122a2acc6398913122e1adc3a181ed0b260f2c0508afb1a2e05ec6588d410e26321c129804f043a131c2d38185030e06245a481c5162215d45f18bad16ea12cc1ba876509fe20e4084850886eb10646778745186a22242be88950ae623a454284b9195232545148c1f089e09fc5894299922a2acc48986b703da164c0508afb0796094c027811b129626443b284ff1072087410784c70b4e00940c38b49021214220dac1b507e507b6347891503da2acc48941ed83da245a063c90b0742031c4c5426f8df61ef20f6c69303da04e41298841057a0afc33541ed9646038c4e48b2b102226744e98b1117c62eb438a891515f602840bd8cb10e26321c129804f1a2e1bec4738b69026a169c0c28189038a1adc13782990a3614840f6848b16da15d43a1854716ea12cc234864f0eca11443a28c3511120dd2137c04f04a6239c09a80a115f61bec2d38189122a06140e28b691a2e2c8c07189c9165620444ce89d316222f8c5d687150e2609bc5818b6d0aea1d0c4688b7509660f4c61a8889186a2454468817b19621c4c643839708a209fc5894397983e2cb41cb448b91ce04d412980a115f61bec48a811b0eee21bc2a3846887a7242c09a83a108c20b6437b884b17ea260a1cbc95d18e615f46a0895d080a31cc5ef437598e615f4589827f183e28a42028d4084df242c027825311ce04d40508afb0df6169c48a8b6902f6150443883a311161cbc3bb86f30d62151c23483bb04de133c1cb844d089e221c1ca880b06ea0f4c57b439796260bbe141827f08750a1640087550e45031e03180c682f7163c47588a88143245c48889150d6e242c1d080a104a6013c4ac82d9122211844a581170742087426384cb1566169c425891314ee08fc1b38357131601842a940a18d1e1adc48589150d72239c4888afb0142162c2c389b70a520a141d0852b1226224440388a70eca21c41bd839681432ba435b890b122a23444888afb04a61a9c02783a1155604d4245895914d62acc48984610f8602844258983000a0a2c53b892705de0ae44c58b5d099e018c0308be502f6154a574c91104a6013c5744afb922a2bec55989128ca7194c3004b0986460c8426780e911ee1222583c09504112bf604c855295f7243c48a891711ce0f2c227827f16252bce234899a8bcb179455c4a298e5e1d145144aed985225fa4b9cc9112e5064664e8c9f06f20d2c1a181908b872eb449a40e39546170c55040e19216189407180e095d3046c230894a92ff27b44bf41ed900a07b22f1c5e3075d05ee1ca817a9453313461a840282f70a640bd446d8d7211b237bc4f912b1138e37b84e291531e14541443590722d1421a886e884f20e421384510c9d13fe227845109fe243a376c6ed115127c65ef8a2913e107e60fc8b1895bb2d645194adb84fe0b52566c31907b12b1e48480d30e412b0e3a08c8919212abe30c8870954f118448649bf85a62d645bd45bd985226fa0f6c6a70b79079e0f381ed018d2a9609c8a8e953b0a0c1f94a9b9066210250dca1b12252a6648a881f13cd2a0e3fc86f8935330ac36b4985921620642cc80f78d6e2b72054c0f70151028623080a08d9f118402683a113510a261d784cf0511138e36784e2930719744c2865a904b245c2888bd08c2f185c412890f0606244218acaf3062a260a536c9170f1628fa449c3b70f66224a533cb11090d298613e8b1293ef2c844fb497f97be27c43d9cb4d187d1e063ea8b3285e70bcc4bf82ee8193242c1d080c88ea331c43d08c7285f708bc3a8427b921e0bec13d473d828208bc115461392261e0430946598cba1ecc32c473792220054009898b0e79147639b87310e51056646d815904fa06cc1f4403b8a3a00ea243c4871682) (ReplayFast.packedGroup 6 0x1162204c285081106464e988b0831f343c38884b9129e0644001818e893722145448ac88787274c1e1443d914a10f224bc93304951236125848c891f30d4488888917fa235a245c3530769063e64e8c9f038a0d2c1a1818e89071b844f34393921e307c1c942cf85d632442b982cf08bb228425c8459850a1c44204c4671a1e102222ac573097211164508711087b0a14687848d08131a6c12543ef96462f8a1e3c4ab11450f162558d0286bf2a14451435b950a340a183cc9719550bae64a8898859f325465542cd8e562122005c00b10910a26395883e850b350445e424b9a821de211dc637059905660ae815881fb136429b400f801e03f2119c3c709d108b64cd8916841f0a1448741f7888613fa0f1c30703ed077e119822c82ef0aa4367417384be18d2097c08f092d042e047848e816b11140bb408f890e1c22037c2a90475017e23d803100be08d41fb405f870e04cc11a84c2805b245c47389150a9a00b4124891500be046c48b88e70c52244c1c3877f011e11ec08a81191312133c03781df0881023e0a2821d0642247a02fc05f122e2454473854c80bf017c09a823507ed017e4888915011e245c02f890f016a15642e388e70d4e150c53640b580be1b1c4898387122a023c01689170c52092409a8235010e042c41c8a151222243c48a881f0d6e15ac05a8625025e046c09887670d7e078420482ea825f1294140410b922e239c48889130de208d42c78387103e04bc48889130b1e245c47386f1026a092440f88d1147e2bac3c6835f030a042c22988f6825f244448b81350492046c4738a3f14da1e34215835f0c9e21bc0c2845108ba0a0434a88bf090502d616888bf0b59021e08a83b909aa19a4009856e80bf023c02f8915122e156435388e70a8620d4536405f805a023c489827f089e00dc1c3811b122e239c3148915022a04d411a82cf016a2eac0438595099a17e420a8bcd00be04bc0b98839142a1bd41dd81e282e7245c3148915054e083c3fa83bd15d62a1c46a8173080d083e48b8629054e113c293420d846a275a0f3c913089e00bc13f895701b3244c41c88f70de20c8410640d792260b44312827f089e00bc1f784cf078a00bc48982d10c4a113c13f83ef099e0e1c29585ff093e126c2d481e300ee1d8412580d701b211520f1ca410511054621383e8811f242c01689151566244c08a8135046a023c48584cf0546011c1b3835b03c62f92047c08f0d1a0542047c02d122a2acc4898115121627a4107802d12161b1c48b862911ce24544688ab31226023c4f489110b1e08d409a8115070e079c1fb848b0d161bc44cd8619155e1d94228899102c6011c1d788f704f22c1a0f3c90b122627a41c381e712260e1c40e420f921e290437541e7846a04d413e82791772268408c408f921603244c0808f074201340f385e510720efc575889c805b2454016891711a218a42b586b70cba083c5598913122e2344473862906462bac21e88f5142a186c32085e8841f19b453a811d1566244c1c388e7041e247c10a821d04361106489877f08c20e1c48b847b0262208407c83af00ee223c51c806d076609f412584e510720a9a21ecab31226245c46888e70c520c8c57588f5142a192437a43c5907223dc378820c841f00b448a8ab31226245c48881af041e245448b8911005a207c46886290ad61adc32e88e70df60f1421e886110ca0a9c32080c3149510f648a8917005a24440d78a8d1052234431486b716462cac3cd896305a61d0c5b6872b109215ac32e866d164e246430b8ab318e6350465886c71622274c09885dd095e321c2f8420f921e2f4c11a85f90dd500b648a8ab3041e243c485802d0c8910161dc84590881083e48589151566244c1c3891711a218a41078461074201343bf8b0109f208d44c181790cda042450b8a2a841f321c3a18b6d154627243958849121624545598c731226350448b8cb10d8e2444389840509aa0874107821513a62c441fb83e10dbe258c16985f116462f8a202cc8715462c442028b2317c5101648a8ab31226242c1268135046a1b1c1fb86df1546272458883e112c61dcc4e989171222002438986fb186a1d0c5b6872b10920e1c63988d111ce18a46a08cb1175a1a3c24c88890afa1b5c1dc84590b82110c34680c3087a100c2028053147e23d4074886d10b222d445782810d2a1a8c287807d05de2c2419945f19a2e30d420c8cef175a1a3c24c88890afa22542b988e9148e17c236fc9110df6327464f893f038a0de41a381850eb22f142d3899117091b5e6a08d17080a291c20146458a62051a30ecd411a2e1014201827f089e2c4a1d6c6b70b060eb2245c61d091624522f2c4610bc915be22188330add0f5e13e83d68c2b185409841b5836a25122adc90b1226034c03e893d00da28e21a6c91300fa13cc1a68a388837244440f86fb0c8a0a0410483cd08a22a5c478855b083510261478408878b19141e2448b8d16122a1e1c3c3136508ee01b823a8d8f245407142e58afa225a16ac2e505be0dda11dc44f0b2a08ec16a46b9889e2b6a349c553175d120e485856b090516462c88a4a87fb243c60f83fc8ccf19144a3454d922e23444ae42ab85560a5c31344bf80721c8a1c9cc2910aa31ea16ac913072609fc16a84bf05fa01f436f44e982fa13a408e825313590d7e488841d0b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x244c11a813513a62eb45f1810914362a84371827913c5069e0d38ab31229069e48a8b110622245c0d3831f1072112c31183cb19de0ac41b3891306ae09f450d42b1863e069c48b8623122609fc15880d912290c7e48a831f18e6005c5cb8b1114aa243c225896305a62a5420180ef034e0c441a28cef06da32c41b389110e2630d460f874316da0b3429c88890afa04d411a83f70832244c21b8d1719fa321c175857311420a1408484a51436119c011828304961a6c68787110972253c49f83790c4a236c3ac89b515c61c921abc017172e29544b18b2306220db465883670996131c1ab8911121e1c4c20c8913086e345c67e81a701de08d40a98be31542232c0848531143606942318279075e00ac2d04345922e188c1e58914865f245c46885110c710c7e158864486230c4455989148623005c4be89110622035c48a431198e6005c5cb8a211542272458883e112c60b4c54a89df12fa094c48581a701de32c44cf890f0806123c639857d1226245c3118915190e23442b5896712321974168866d026212bc4a7831081af005c510890b122e188c11a813511a215ac0d78a0d01ae2b3c41a88370c920f7437a4311912a245c31183cb19de124c468861d097221840f380530c71079e67e8cef083211120d3ccfd002e245c26c88e512fa094c5108aa11392242c65888d911be03bc61a89110c46274c5cb8915190e2acc468856b120a259c6398acf0c2e199458883e112c6277c1698889152a15f40d3801709b2079a0d3c90f08060b4417588631116345c591876f17c6253c5d684b9152212ec1fe841918f6069a168c911103e199a149c39f0996107a0d7c91711a206ba106c60b130e0ebc129824d072e1f320f3c9e1147506be0d7891683bf16343b84195986a321c0ca891483bb09343e141db929e10bc21481c4836b327449f832f0c5506be47287850c71069e216843c832b30a42128c3f05d60b3c2b98c7b11422ebc14285450aa6119c1bc84968327284c29e418f8496119a0a9cc3518e6244c60f8c87122a2db43a1800b0a7222242be82d3152a100c17582cf0ae631ec45083fd050a2a442338bad02a6092a0bccb35166e06540cb81930121059645283d08067250c556803282ab345c34d41538d362cd40ca818e82771ad435d892282672a8452a896305a62a545768a9107de2eb208aca59159d03a6470888d0871035e40f85970a4a171205cc9730f9502c648d85bb0e260c42048c33f068a2482043c58b1005005e48a80171565017e2278a4c805b11844954023922609f40da4017922600b448a80910b32005c41c83b9131a0efc1de891711da1e1431485cb0c7202e445a88d50236008c23082c9080e1c142f787ed05160e1c23d80b100be0ecc46d80d9020a0f540b2813b086a11cc08a89ca80472454048802d002e245c1dc88ed107218a41df891312220e1c06b85ef026a03a40118991152e1654354827d0106287406c4023922600b40488017077224441c383bf122e1c3c2cc891511da18a406b85ef1072021c0748785017209243598235026a046c31c88d5131a2064203841d08d60a3c0c688db13f6139c13e85e701b2008c460411586f6142a06bc913121e1bac13f82b101b1021e38789170f0a18e446787ed08d9005e489801705920244016891511da245c31485ef070e1dfc23d80870236017c09a8249022a04644c480e9099e01dc3db844103ba1792058c913099e02c2043c02d11da024448a89170f0a166405c4017802e021c048802d122e23ac48a87850b3202e200bc02d122a02444898911122e005c0bd81af121e1bac15682b106da232200bc0d7002e006400d820c81af2454048802d0b32245c47587850172046c488870f1032244c1c386290d8e04d411a8249022a03a431280d709521bc4532840d0bf6264414784df03be013c37a84690b4e02142a581a702ba142206bc209089e035c48740e9922601f40588a1d099d035e48a80d701d102c6058891281d3046c140862502621afc0ed840c81af264420d40b98c52234435b856b147e23d432e8835106e192432085910c361bd2058c07d15fa02e2048c02d122a024441c891711ce1e1451f40918162242c04883a11216035455540918162245c0bc8913070e02c448b8629005a24543c288eb1216244c36380e90bca2354253809101ad03a600e867081af013423082810042093426640918d2a25540a9815501221c043128077048e294a058c9170d8e244c48880b108861704074801700361aa2058c02d122a24444898917070e18a4475890b0d8e035c00d803106c605ec09a890f0dd609fc22788c703ce0da41ef80b081af00b448a8917121624444758913070e18a4363831f0266256c06b89150d8e00b44898911070e04cc4c884a5121e08d409a86c7122600b447589150e1e0b4431283870d2a0a041f9845112aa07dc54b83cd030a0a0c0b486190c361a7441a803905261c92074c02d121623ac48a87850d8e244c1c3831f08862454074869486c7035411a8b04863f00b448a862911d6242c48986c702f6243c375836306d2079c2ad8624826723ac3c282d109ca1e144758133026e03a416886250d2a0fcc0a98155063d1396074828100422f12266c8db0eba0eca149c29309c1130e41c8a3e89572a74392449f990e0b3a22ec89711a6124c22e44599142) (q (ReplayFast.packedGroup 6 0x2f2216ac3a10b3d01762dd82eb08aa01743df894e84db2d64545890914f20b5413683cd14921fda16acb5914f215d42a2831513460b5216ecbdf13e215d42a289a316310b6e4bc84a905610b5e252859f109a1dfc15c898711f5069e545890912162a840d34153912e29442b9815285ab037c24842c99516282c48442b1834a261c47b897484d71294479426797961ffa131c3b711260c0c51342438c6228f2036cb59151617743b4806d1211017e049805e846b12cc51289ae841b15243a54209901e0c1c25c89150e82225c528820882a733c40a942098ae616da0ffca57130e226a0ecc59310cd02e6677841906be33f43888d0f190e02e2036c68504ce01b20dac46911f1069e2ed8490822f33cc1e28cfd022e15ea08accf3078a04520c1ca5114d2106421e416581ca164c1bc4153878a04ce1e3840880230e0c0088371063a23ea08bccfd1149045667e8164820b09ac131891511a214442b189291376145a07fc5ed0fa9021e1758c910ae60c1c25c835f050a119c125869b1a1e0d6c6788a511792021c1bc40f3845e144a073c91306420cda06cc2eb18e6017422a8c7b129e2ebc2a2837881af213447d407d9962115203bc0e5134501be2c3896480db2d6459988670395017664382eb19220c1c22a402d922e1e14586400b922e2344005401799fa0c6c22c400b8eea1732003c017000e04d45f54007800e2acc48a40079226001c03e80e7022a245423d877f004615ac48b88d10c46005c11a81350c16002c3368ace8047242c12682d8801704242ab898703b1001e48b862301ce245446881150796002c003883900de08d409a802305162742011c9170c46234400589130046011425282808047244c3bf847b070e118411a8135122e0bcc011818900620c2c187805d017a01dc1d7811701fe102c0c18a8f082611341f34023922618941d98281081606b425381170ba6178a005c461026a006401081310cda002c026890b0ad62b3c35f400b826a13344988982800f039c48989170c46045448a83cb0592106467788d1190e01bc61b8c7308c233f43a18b6d002e04d44e98b97035e0a9c31c8aeb196222bc45a8053070e195c26384cb0046007449f807d1472298c1a4806d0682307c5548b2f0ad62c8c119800b009a14e455089c91162258c1698a9511ae2cb42be88950ae62284142846704961a6c68787110972253c5ef8bf3000e259c1d18438804706bc48b80e7022a234431c8657098e11ec48983870c462bac1e586f108c208d409a83f701ae036414080230bca08240c28105022206ec22480f305ba00b2079c37707360b8c1f384cc81b3244c1fb80d70c2a0a0206bc91307ae0362037c91500de04cc079406f922e234408a8623122603cc3c284a7035e20e440a8a0d0796039c3878235026a035c26384cb06d60d9401183f700de054c1648461079a061408284170c2a19bc5be8609051e0b9c01c872505860bd20a9c3b3069a15ac2ad413386da035a079c0e7002e01a468b841912261dfc08a847b02a6307c1c38cb118e6118467e89170c461d0c5b68235026a274c5cb8915190e0f2c67781b516220fdc52a80f3059a0b4c29c8a9511ae15f40d38839089607fc2e982d507f618540e288950ae62284142846704961a6c6878711097204cc4a741ff922604d411a891711a211ec31184a703fe133c0d180f883ff244c1c3846105aa0fec0118615121627442b5834c834f06d448b891511a2244c1c3811501ce188c57581a705d20dda0dac9170c46045448a83cb11a2039c489877f08f6118411a813505be0b840d3883907ee18540848531130e262c2678a2b111e01ac2ab8880834f245c3118115122a0f2c67788d1190e039c00b80691a2e106423d8153121e1bec60f8cb118e6244c67e8235026a274c5cb8aeb16220fdc52a8b23089600b44b189df038a0b4c54a88d70afa22542b988a1050a119c125869b1a1e1c4425c894f15da2a445d682b10bba114454b8a1b151a1cc4177415392260e1c48b8623006e0aa448a83cb11a2113c13f86b901b20b6c39a86ff0911045648980e7122e005c09a84d911ca1ba423d81a317a9039e0738ab3122901060c4804081e729544b183e1063e2a82073c91101ce005c09a8915122e23943c28913034e1bac0d78837106a20e446886230796035c26384cb06d614c40418a1b147209e418f890b0bde2b14509834f0842114c1a5820d089203ca073c9111226069c37587131622295400b8b97148e039c1888d17083232c467e89170c4624541e588d119de045441c83bd15d61b1426384cb1646112c4b1815317c60c7c5504115922e188c48980e7122a0f2c67788d1190e31cc48881a70dd61c4c61a874316da2c4452a82cd002e2e5c5238c1f0a7222242be83111a2e04d411a83f708320e1c6588cfd0896258c1698a9508060bac2b988a1050a04242ab846704961a6c68787110972253c64e8c9f127e07140da834706860d2c062813106ee24dc224844d03f607fc49040e7834e1bac488858f070e005c48b8623046a04d426c8a2112fa090c49b859f143e24544858253049e174c19083ab12d623442b589e712ce246421882d7141223dc1e48b6f022a1b84168857f095222e414b885301ce12aa18fc135049a0a8c3054041849a010206bc01701ae25f2188c4d510810ac62258b231622) (ReplayFast.packedGroup 6 0x15cc450828508ce092c34d8d0f0e2212e44a78529164601b20ecc775102a140c0ef81b4839f24343fd890a8357245c48a81cf1a2e06ac26c8cfd18e62a2c4148b5903e2307c5cb8539121a242c5518419121e00a46778909190e274c09a82e709d606a45b681d9007e32c454a88d70afa2c440728c2915da0b3c63d83d9164601b20ecc8d10f0a22a43be858d0b1211a20e7c90d0ff6242a0d5c90d125e242a0c6c90f100a1bec0e984e116fa28040c686d30e3606ac1da414b8b06052a0d5c5d50215066615f8ad282a71354581414b8d6e09a2085c52305e103be22483eb07e206ac21183b281bb2a2c2ee8b59090e2d845ba81d880ef061c11c80dc80c304e4126866b057e167a01fcaa312162a2c4148b59087e24245bd886900ee0f0c2c38ba08053245c48a890d00520424227891105ea035c01f839b073e04d40848bb1175212742508aa8807f00fc3ba890d00520424227822f026a244417a80d700c20aa423080ef049e09145d88ba9093a12840b7819881df08a410e822a81af261c15882710952174c0774061845e290a01dc625076618141f94029922e2454486891101ae01840228461031204d40858029042a052a014c909121a2444117890f026a01840c4810916fa00fc337803b05d200a45888461008a035c08584d90bde32c45cb8a0502a62db410482e2821704d457088d10ad6276c2f0817c81af2434488806112160e84555805b00ae04240434061922e243409a8915121a035c4878061007e1dd4486891111ce18cc26188d10aae042c11781090336227c04981e10bc9042e085883514d9042e48486310a861a9435b856b11a218cc2c1877511ce201459386bd0cba28fc17188ad106e096428c84770a3e1544307845b0a7e1a0a030c22f02122444473853108c2242c5978023009a0e8412684cd14ee262c06384d300c218cc2ab81ce81af245401f810b121224345028b6d122201a468b89d30bb6035c545882916b207c460f8b970a72243c20c8c3719de10fc3ba8741041a23446588b11090e2d845bd8b75152a250459682d7154225c43ea8a33056a30a413185bb19fa117463e8b2304d9082661b8c1f151620a45ac843f090e2dec54a8b2d16c224344e9890912e228cc6148b750bb62a843ea82b50b7624440f885391282098c0348d170a6200fc67783bb164609b463e829304110b5e117824d02a625b41dd8ba2852731c4252877f109a0eba0a9c737130e0b9a085c90d0a62242c126891112160e840268a6b08c20b9c26680c714ed035e48684d911ca03340a98d17162224544868a0513a6242c6588b97122200fc3ba88d10ad6042c63884a50efe035c16b829312f1042e6778911151620a45ac81f1183e14e421f890d1542242448585db07862dec54a8941186e2cb45b089711466098c614810b16da1da415a85bb007e1d0444b857318f6234c25c80b885270eac3cf87a882a701a448840ef92f22452068c531007900fe4868911007e244c3bf84a50a620b84426803c810f08bc09a8168807f244c135803e80fb1364472807c807f245c1848913094a243448884610a621dfc01f8081021208bc4268b5103ea07341d781a9040e012c48a856b11a2260a01fc91312221dfc043890d0a62243c18484a508c2242431282e1109a262c1d789f900962454068824916060a4c263803e81a3244423086330ad6234435b8b270cb2178442e83b301de001433c86ae810f245c48a8913010e0204488877f121a14c418484a508c20424502822f109a2d440e683af035215ac46882070096260a043c90d0a62244c488877f18e62a2c4148b5903e2307c5cb8539087e242418485db01a22a841e18b7b152a25042be8c37165a2d8448784a5083233bc0348a0505c2213468b8b6d13160ebc5ba804b157a0b7448a8c870bde32c417984d916221f5415a8c7b1922021c1838b33097229240a942f391a215ac312846105ae276c57083ab13061784276852d10ba0f4c1d9815d14c1054e0e28152835b09e431740d1921a0934488804d122612941d081ad010204241178a5b039a01ac06841ad921a2444489804d0742093418140ef922624441d9828b14ee0bcc07782b913160c4c0d684cf00f20cd2184c90d12160934489890d1222242c1d0804d00460c0e29884a512221184170884d099a262c53b42f5826a0aa402589f485df1c5c4e1420d8b0a14f206cc5830c3610ac29a820c80bb017434980d8832f27f41d08807143101be60f890f186e24445ac8827193a327c49f83470fca065c5e5806f07fd09b65508c3712220d8413642e9921e1c0c27a42b5986e269c4ec830880ef20a45ac843f16f621a403b83c283b31da415a40ff96b22a8c1f08b6116da2dd45458829087e2dec4858909096626bc0ec87d481cb2d6455183e116c22dd44858a8b01fe2c644d38005134603943ea42e7845e232a07fc3e116c22a2c4848b751632269c2c380fe819b13644fe406794b60334035806703990ad6551890b151624245eb81d908fd087610e84a911e90876227821b043a226a0f8c43f0511075e0278a76807f08bc084819b094a1dfc170884d1186252415a811903e2078c01f81d70c4a0a2c13e83e9054a112404842e38eea18c40da42e1894a1dfc42682b281cf0e0c07342df99fa33bc63e8c91060e12e43888d0f0f961f146788a51079e))) (q (ReplayFast.packedGroup 6 0x268c1d98b75152a24fc58c88d715da15f444b8573122a321c40f877505b6253c67e89e7113608a403e84b9032a0a3c24e84a1049e05c40b7801705520bf453e405f807a09ac4894035806a00f4040826b1226239c41c86330d12234448a4035922a020401e83e312262434473890b0eea113c084802f045e04d416d803500be12a447a405f8212017a040c90b007a2434126844f045e04d4066802f0452261c0d481a3034a09dc04088f7122a25a40054081805e04242278135045e00d448984a5099e0e0c1f480950c4901b60d4895e80b302041d7403f807a00a4486890900b201b4084844f0172201406c874f122a1dd434b8535045e09ac01f82af062100fe01f88e30e3a0b1c58784a91732184c2e340d992122434014803d00b201b405c844f021208bc09a8915016a207c3ba82e30776160429282db01af171411440c589aa03fa05cc26b122502d648a881f0f16120a040c91304fe039a036c029121201642ed803d121a33bc545882916b210fc26c810913a6113c47388e5172e24bc658822f026a2a841e18b6116f61e4c54a8915190e234420c826b01fe2c8c4898c711a2e0b243a089c515ba33f40f2857d112a11544a7842505ea1cfc06b8ba51525016648a803d00b201b404087750986243401e805900da113c084863311a2155c1f582c7045e238a040c26b122501b6473805880c318f43c6877c80b3242c01e890d049a0424135844f045e04d4489802f0452033415881a90952002c48a403d807a245a01fc8e70e9e160c34b80d90a6a193c2e385490de900f601e890f005200fc4848059122a18c42e388e70eea28fa02cc91512122434014890f007e00f4489806d00b2239c3a786fb021212942c18633045e04d40fa8261010a1bd4040845100c22df2040caaf045901865788b1280b32454484803f007a2434487802911ce08bc31986b7122601b43a786fb0212002414a80591072130c33a8a6d045a0a9c3c685430c320e3c35286ab084e143c40580b51625016601f803d0d6e18cc14a856b121200a41d68b27103e2434487813511ce08bc489806d0e9e1bec08484a50102096c12f8837155e150c22889b500b210545a38abf00c102064688511020a122a036c03d121a00fc48983b90272110c36081530212244c25286b70c6608bc0628081039a081c14a8914807b00a401f890d00da00f448a890f0df624245028135045e0424402881f0eea1a5c46882e30b02149437e85190aa217140c6822912da06a44bc8857115a259c4598627041e1d5c09d403d922a00fc484890f005202e426a8d17121a244c252884d026a274c639806d151620a45ac81f1183e2e5c29c8531083233bc21f815119622c442438b6116f62a5446b857d190e33f4072877f007a069c64e8c9f127e1ed40e2834b00c204c40fd844911f9069e44a857311420a14233824b0d36343c38884b9129e2bb456e8b230bb903964148b5903e2307c29c843f090e2dec54a88d70afa2d84201849f18f60ff456e8b230bb902e648a8c73151620a45ac81f1183e2e5c29c843f121a242401f85db121e00a44978aa107862dec54a88d70afa2d8407f8d171226274c0368cef02a232c459182c9146630a45768b1101ca072c44b892d0ae631ec46984b9017106661c9849e81bb03742e985711532094c0c2c73f152505462c288a880db2454545882916b207c460f8b970a7210fc4868909007e176c487802909b224bc55083c316f62a5446b89d316c2281459186cb146630a44f6889311a201b43a08775103e03fc68b896119622db409a822f021210646778b1106c224b429488970ae6321c2b08cfd031a22842c381a705bd03fe09a8311057a0662036cc73151620a45ac81f1183e2e5c29c843f121a242401f85db00da2a841e18b7b152a235c2be8b611226129426c8531121e33bc4e98a05109a2db44728cb116460b245198c2915da2a6c68b8b1117f624b463d80e5112e234c2b984b90171039609a8c9d193e24fc3da834b00c2113422483e70ae10376487857106ea094c3918733152501b626c892f121900fe48b803f1229015e02b866e80c304d411788ef05f629ec589403f80c2243c014806d0d2e1dd44848805007e239c37d86330866002446884c308561a2445681b5141226dc45980dd08a221fc31083010eaa143c43a882c81bb243c37d82250a8102d62ef88dc80db01b4489803f121e00a4486890b094a0424298824d045e213409a821b012602d447386fb107226342618a6d08c61e3413e842b02a102d625281090126009414081ad0222061416583ae80db307c545882916b207c421f8b11090e2dec4278061007e239c487802919fa244c2528c73121205ec6588d17121610644868cef0a622c0c4268b6d01fe2b5446b84030afa2c8c0364061922e245401f89090052018422183b9121e1a5c3ba88e7086628fc0da88f510b22d0c4b44061922e2454489890d00c20c8429880dc80c32424486890b007e042448983390052243c09c8443172a0ee42528995016a05ec20884010cc2248426483a500c10376419831080db321c175819508aa076c06e403f922e2454014890f039e1bec68b81ab151620a45ac81f1183e2e5c29c8aa3121610644868cef12121d0434b89d3125e281426c8b6d03b200fc67e8cb1152a235c6438b1101ca30a44f68893112a) (q (ReplayFast.packedGroup 6 0x31cc0688911001223443a18a8b10522434591819112c60a240718629121e106467e86fb011233bc65884571a2e307c1538a6d0cea01844578b110be610ac4e980f9025e193c3b289a5096611444c8884f11ae100c2be849f18f60ff45eb87d7026a2db431f8b1302c609e457a40d1921e00b401e800501422422044c9170c52239c484891311761554044895d0eea0a9c2ae8469136e1eec48040a1921a245c31486a711ce022c48583a1009a030c48b890d0116242c468862911ce0a9c0308a6d085609344ac876509f226444a5811d03d2196c4d686470142096432886531335030e4db8837106a151c1d8842b04b20284350408b922e239c26085590c32186c5794005805200f40168917121e220c00289110a421864473882b01b2209448a4045883204ca002c915122e00b4319890d121e00f4014882b11ce220c06c890914da1b445e8822d01a20a9c340842b03de264413784ef000a0134126894b023a211c30040058c66239c46887e3121a242c35b822f026a00140618a75052a04740228b470115030e11d83f4800b242c35b8583000a19e416086af03ad00f626a803d0236243201ec02d018600f4484890b122e24542ac88e70fe629b407340d1921e245c48988050eea034436c88b70c260462061c4d50185046644188c510b618ec3dc8b290f0e0c5a061c90d005a030c08c405d9516121c2ee8bad16ea321c17589151212017422a8bd7129e05943eb411b849a1cf208cc11b023104a648b877511ce21aa08dc90d049a08bc56c4119921200b448a81191222242c3318525121615ac35b814b103e245c48784e311ce220c36888250a8610ac0b985330251046648682b71081040e4e685cc81db30dc4888c1f121e324404084b90976043c52880b9193a327c49f84650fc21f940bc849504cd034648988b70e9100fe45583510276288a016c02d028208bc26a8220805b00b44878917005200fc38288e5121a2da45a2822f121208a4126890b0bde2452045c94903a2040c5274079990e01be401806e807f00b41178029121200fc4868135140a08a4129824d122a01e426a822080f3242c48b890f1222138c54985251056220c11084d911f201cc327403f81da00fc173890c807f00b4117815112260b84114825302122be403c877f005210646398b97183e2a2c4148b5903e214e421f803f0e2a2a5446b857d1212243c44189171056345c48a8cfd1962243459189d308c2281407c80d1059224d45b683af1486046c6438add0096022c15a8aed125631ec03e81c50102324425c8a51023105460168029122a243448b8775045e290c4b741338972046625d810f94d210f426c813281db1354079408b8a362a4a039c78b06b21442016c91700e624544878909005a244404588e51151022e48a890900e60aec2c680e0805b01cc48a80ed005a022a070c91708d206ba016c90d049a245c46886230f0a04d4472802d16b617344e6891309520e8410f822905b2072426580e081db245c48485ef121d022e48b891500e6242448785ef121501ce4868073049204d452e4073972e2a2c414890d164606444b182d3152a01cc48a8ab318e6100c60f82890a7230d448789110e2622242be8917021e106467e882b19de273c6588b1113a604642ee84d5175a345c548819880e701cc486890b00462cbc27c804d122a245c0878461105620e44688ab31226243409a804102ae232a039c915122e043c41a8837121e24242ac857f08d2054c26384cb011624341248461026a13ec20e8229030e01cc0a8408b922e043c48689151566244c3bf856b11a224242ac8469077611844158839026a03e41d784cf02b6013407688cb0116055a0adc917121a043c48489151566274c5cb8c1f151620a4591819112c60a2429c82d3152a235c639857d16da054c26a8d17121e176c20c8cfd105633bc4e78cb1154220f45488c2915da127c63d892d16222fea0abc23302b6189425b4153921a24545598917021e244c3bf89090ab211a41dd813515a505464898555048101765968c7318522bb402e410f921a043c48b84d9122a188c1538151121a245c46886230ad604d4117864d159e08a20a8c2e7121503864868aab12160134126813508c2169c070884b02ae056c573411b921a274c5918a8b0ed22c442ee4119996233bc5cb8c1f151620a40c88963051214e41698a9511ae15f4201807d0ae6242409a821f12162a842ed883d15220ff463d80810972079c0628d16821f2434117874680e72434124810f02361dfc4068a2f0232062c03983b30c4a0a2c13e823f054a101c18284ac80bb30fc02e4105870a08dc2d840ff81da0eca020c1350081039e21584c081cb243c5c08b830ce6233433e880a81b3186c38388708173203c1d340818c5a0c1a03ecc8705d500d601a867880bf19dc4de4045921a0624022817c807f242448585db15422a2c5b083c3121900d648786d5141e1c7a014c917002f243401e805f002e239c48a87750212113c1178135167e0b6c5d884a911e9005e486803d00be005c41c83bd122a1dd4084844f045e04d459f81ff15a6234425484d90b9d005e545882916b207c401f8c21172e14e40148909006a017c486803d080a25846588d17083233bc21f8b110f5e04242278a0504d608bc09a84870dde1e4459f8ba916da31c45ca8b6116f6) (ReplayFast.packedGroup 6 0x23440298aeb00b71e1451b402d9226001448a891711a2180c1354027972e28145484005804e066c002402780b6001410d890f004e24443898c35183e00b43a18a8b10522db4166890d164606444b189bf109e222458885dd13a62eb43478b2d076e242448a805b122e05ec65888d1025231cc20180611a2e038c0458cef12162a8c67e841900b9018602d890d005a2454484884101160afc15e84a31215016e002819b121e009c4888713186a2e5c60f802d0e862a2c4148b6d059a14e4444891500b6242426c84d5156631cc2be8061196200140d483cb19de345c4868b230322258c4df8a95080601bc63d83fd15222a2c414819113a62eb458885dc80b7245c016805b1176001448a877512f1016e02d892f1219018648b878505762394070858d1505016e002819b18e6243c01389110e2630d45cb8c1f151620a455089091216176c02d8917005a245448683c312c60a2429c88890afa20f438a8a95080601f42f78cb11a2e2a441fe8c7b010212e425d841900ae264c05c8cfd021d016e062890c80af24344e98b2316222e5c50287dc804f009c0168ab31229009e002819b004d00f602d8056804f01840028917122a234426c802d03520f2c26384cb007a0e84486804d042e0844489804108c207743e085a70efe04740c38027122e23440168005035215ac35e89830b7e245c0d489870c9a192c1dd86f5054d009e5808023018e2d24031884b075e068411f828b054a0eec01380fd02b100f6002819b00f20014030890d121e012c48483bb121600b448b84d9042201a40d4891511a215642b58469065e0a9c01e802d000a06a42b5891711a20c9c326865a807b1d944c8894b1306047401e4079800a244c3bf898680df33f420c849e80c32424487806100d200b4050891480c324344978917122a2344486802d026a243c4848005121615ac03089130ae206a456783750c9a0c8c54f4061922a2434489802d121615ac48b88d1026a00140d481a3034a262c2b88acf0c9a2a7c2e98005034a068c01681a9121e242436683af0ae227e4567864b0c86143201ec6470c0100b60168914806b274c56e402d805200b45ec8909000a00a401680351222243448b890f09c6069410d81a311ce1b442158a9b04dd00d60cd81a50436068c0d4803d1316245c4858b270ad6245c468890f11ce20ac4418bd10da229b457585770a860dd41d586af0b4600d2029c91702061df201ec3a1034606944c5891705aa15dc0308912805b001448b88d1005206a40168785122e2394415877c805b00b448684d9125e00f4488890f005200b4002891711be236460f8b97151620a45ac843f121a2c8c0c88b7b152a30d459681f10a72235c38983b71962066c5b68b6116ea0b2450389a707fa02c403e8053121a031468b405393a6014c4858911121e1bec4418917000a06a448488ab108a10ec3ab80f50eaa04ec14a405392f21dd46398c7b010210645888361132602e467e8132807b001448b802900de2a2c4148b5903e2307c5cb8539087e2434591819116f62a5446b800503362db45b08b75034606944c58917005a136416a82c9140e269c61489ed112600f415a85bb00fa01a468b8cb100a61dd46398c7b083204142cf8c87073e33f4076406f92261dd4030c8b712f1014e545882916b207c460f8b970a7210fc4868b2303222dec54a88d7000a066c5b68b6116ea24240d181a51316245c01684d905aa242c2ed82c91542281c4d38c2913da224c01e82b50b7601f403489d31a2e32c40148979116e31cc63d8081097212ec588826d01720454643806e807b243c37d890d000a00b426c8909026a00a444181a3034a262c48b890f0efe00f44fc8986807b262c16a80dd121500b66588a8b10522d640f88c1f172e14e421f890d164606445bd8a9511ae00140cd8b6d16c22dd448b88d1005206a448789091056220c2f5877d18e6014c2be802d1222100c37d807d007a09741c48cfd111a03945888b1913a617741fe876918f62ccc04089930172011201ec0c5121900b6002891711a206a4014882b0bd6244c575890f110632c448681a5034624244c58069005a065c1d08217098e132c1bb839506fa24341268a8b10522d640f88c1f172e14e421f8b2303222dec54a88d7000a06a40cd8917005217ac639857d11a220ac3be805312262db45b08b751622274c2ee876915ba2bb403e803d122e20ac153890f11060974422851c807b0ad463d890d009a2d642d38187190e33f418d80ec805b2a2c4148b5903e2307c5cb8539087e2434591819116f62a5446b80050352066c48b80290bd631cc2be8b6d16c22dd4484890b0bb60b245508a07134e2bb403e8c2900d22344415877d00a632c44878b1113a60d844968c7b010212e425d803d183e2e5c545882916b210fc4868b2303222dec54a800503362db45b08b751212242c2ed82c91542281c4d38aed121e30a44e98b1106c224b463d808103e214e446b857d00fa00a4441891710561bec12e838919fa2234072802c807b09b405c8917033623440d4882b0efa014c2f58c73122632c45918b6d172e01e408b402d808a1eac05c4005921e2424016803d000a0184044891480c3018448a4089922e05ec050891080c3245c01680050c52242435388e7121e24340618909005a00f4002808b1546242c48b88e70a9a)))) (q (q (ReplayFast.packedGroup 6 0x112c48e40dd8a0212cc06e405b80b624bc550414993a624320a3c9150ad6136c558414591ca245a09ec007022a173c2548a6e826704543c485ce82531d3409481cc825f025c52d874d025312a40d485cc823712a44bc40f5821208bc4878b3f01ea005c4c3411981d2245a08bc16d02e2102a08ac917035203a434440c78462244c063814681e7136c485893909e60eac079410b8f0a245a073c0e70215044e31980e70b99043e11884f6821714542e640c78106031a066c0bf158e0e4425f4013934e2c6406687d4801b00340098aca810324543c2856b0101041648789151216207c37d890305560a6c14b810a820724542b58ac50f1e1ea2080cb1f122103f6319896681f7243c30389dc81f320141cc40f5921e001c1188bd302c22bfc09f8017075d03ce27c85630bea032a04fc0fb038e082c490409d922e03a41e040958462025202cc9170c6603a43bd88eb00a5012e48680070462020c07480c7020e12943f381cd014a02a404f81a9034a080c02581a5094a243441c8247130e051423080588097027400382310fce06a448680e9009605240c0824d159e242c2b58914813b261c13c824707d2027422880f502fe085c0a6896b13962394079890e81eb06a4074824d159e242c2b589148183001c1188083020e12943f381cd0352066c06040a383d6102a04fc0a3013e0732079c08314be261c575868912ed03b600380088183080c14a40a5814a0302074c8d11229039e46889148037007c010801b094a0a02072cb2d00f1038e638807881c3002425281350462236c4eb866f14fe00ac06840dd8806015a06cc0310312021a06bc0091626034600380d081a7001c4898a1b01a3169413c8986818303040e640cd8b0e2542063c1a30201030e243891d000e2d6205fc07b01a602da05ccc7100f902d65a283f7121902c612b83a880af279402b40a1942a1bd203cc9e517be01e204ac4510dc5001e003890c811f109401f40898fe20222045c403007d02263c28a810df100fe4f2803e810324a429740158ae6005203ec9e515da01e62b9894f097233f420c804080df2994037407396fa2b8c313406f82262ae2034cc3513b1018e4698ac3060d01861f3822280bb170c0fc8a03134d0166025817c80af253c02b403f8ae600fa00ac94f192212e4528801480af15cc25c8040808b26a414c40418e220d7c0208057031d00fe4a788a10972010438880570919005638889c71a1a229402c8045007e119a007c015027a003a02dc9f7139207b202ccd1102a9015e6878154808b345c3a940419a2e0a1201fcd17102d00d61db82ea805b12a442283ec8053090c48b402791ce0332002c46f000900962638104802f0ab44874011952a1e4c2474009922e00444738011002e00a448a89170012244c3ba8bd08013005c014800500222454004802512220aa41d089170dfe2f42012c025002e00a448b8011004e18cc48a85211056210c1534027802e00a400889150c32186c4124009802e00940148011122a242401389111216160c48b882b0c661b4435b856b14da002451182a70bb210ac2eb88ab10fa1482013c9091216005c0088583122e00a441580050706245448684610552245c468863317a22f6435b856b15d61bfc2f0891f07560854372894a804b001400b80290022245448b802d17a1005e48a8011122e239c00b800b1225005e00289150022038c1354011804a1364008892f1219004648b802509b224540088775002e00a4486822f116e25e43a34017922a2acc008cb97151620a455089091216176c53389631622023c38a8a95002231cc0138763084a001461a890d13a62c8c364831918f602041448499091e15f403e8917004a136448a8cfd11ca32c425c84bb002d009e5cb8a8b10522a84484890b0bb6299c4b18b11011e1c5454a801118e624340138425000a30d402b831918f602041448499091e15f403e8025122e239465884b90976136448a8cfd002f101468b844f026a32c43d782fb038a18b40c14011922a245c00880351566005a01ac011122a245c45b88d10eea2a7c0d48025121a08bc5214011804a245c002891311ca0aa426c8011121a0bd448b88e512260e0c15484d90346133c1b8402f9216061454c4025805e009448b8029122a1dd44b7400b922e22ec311800a805f24545598025804a00141358912804b245448b88d1004a001411789171056244c1c1890d008204d4465802f125e06a44c384c709962bac32a827506760ccc04a81c30f5e141449d4025804a2434488800505ea244c3bf853100b100b62e9805a804b245c016802910562454485881f12122434117813511a201844848915005a00a40028913122e20ac486805d140a00fc6588c73172e2a2c414890b14ce258c5ac8b7b152a1e4c5b08b23059200d40f2857d00ae30ac4bf807d016a234468b8135045e1ebc5888c8719fa174c0318253045206a43f18025140a2db45458aa11212242c2ed8a6716b22d845cb82c9006a30ac4e98913000a0e0c18c8acd186a11f417a8b81130e06fc05f402598f60204648804514a200940e240639212245448589171056207c4f985250a2a01cc15388430c9d018603080530a4a16040d480d6807f245c468882b1216207c3c2870f0b0a03a43f582ff07121fbc3fe803e80c3245c05a88f880bb135448b80f30352) (q (ReplayFast.packedGroup 6 0xca008c03f121a000402683a1009e002418e891302460494093812b08ea118420a817705f2255c487875b08a21dac37d8729021200b402e4001921a00fc0278009035e0c74489812308ea2444036800100222e042c38a4514920934118802f030a000c0de81c10c5d0046489800919de24543a08c71190e03b45ac87df10c60514591816319fa2e5c3ed8cb100b610645b68b7b123a004454a8b19011d00064868001007e2884004402f922a240c079400180da264418e89131222066461a890d009e0024677803f122a1d040d78c71190e048c092812b000211d427e88f5013a155c00b823d005e16cc1f9885f13822b4442887130c2a058c0e28089082a32c426b807f0146000c3ac80cd0c49028e60f80ed16b22a344dc8a67071a2dec348884f0b0e222403c8b2d096624745818b6c80ff10cc4028225076101b6091804f00da12a42d9807f00da12a4488804f001200fc0d7831d12262454091812b000211d443d87df14fe028c4868a470011028e48786fb047a04241f9855f1076105405a842b09ae0ecc2b4843300f62b1c27983990f32254a03fc90d0012288401f406d921a002448a847500da11d40d784fd153d01b64bc8a3a80bb06bc51084fd153d013e004831d12262b0448a8475121a06bc0d08a9f035228ea01fc31d1226245423a804f001201fc01f8ac112f228ec486403f80fe013c004831d12262454091812b08ea00fc227819112f228ec486403f8246013c23a8915001201fc051806d028a33bc18e89131962106467e8aa11392056c5ac843f051205245cb874118e2321c60f853916220f845bd8a9511ae00fc576805d16462f8a036c07f0012013c48a890b0ad606bc18e89130246049c095800108ea005c084885b177a243451d897d160606a44bc806d04a6093c12281830aae06440b883f31076113c0c987c9020a0402051c141023616ca03fc90d09b20c7448981af08ea013c26a885b19de0dac658800904622a844e4815b16b210fc5cb89150e8231c4643812300fe06a40cd82170aae2db458883e116f61e4c48e8a95148e0fdc0848c1f0c5e235c4d8807c80ff136418e8913035e11d402784d510b60dac65884c70996002448a874118e2048c0958012805f113c0c84013883233bc67e8231154227240ad8b59087e2e5c4858c871622291c0848135140a0f8460f8bbb04522db45bd879304a6091448e8a95061a235c03c807d00ae2cb40098403186e00bc546404f8012242c23a804f00ab06bc0c4404f89fa2454485856b035e0c74489847510f62a7c0b8804f0356198c2798adf0f3a1832027c04f12221184486404f863a244c27e81af02ae048c48a8ab308ea04ac54f84a914fe242c35b87df046205e443d8171115a15ac09281270002028c20a80f10756208c40f88130c3e0bb402a804f0c4a120403d80eb0176065c0a9861b0cba0284084807e817711d42d5832d006602ec1cc8923121e00e443f876d0362189c3d1860d165103c60d7887b02e213f454f87df12161adc48a856b0302131407b818706a615842e487d30f3a03c430681a715be0a4423c85ab065a1b9c25e85f68147028c207414182821ba20c4c18910f50716076899682c703b45ac854e82b7001c0044113800e0022074c917168a03b411e890b11ce186c0ad890b01da042430d88e7047a066c07483c10226058c38c415b81d20f0431986b70b9a023441c8a1510ae12a40ad83f90c1a1594084816107ee01fc1628329010a16b431284e1025200b4392829f08b5055e0ab8916827304e448b40fb81f6245a0a3c147122d05360a689168387044c48b40fd81fa245a073c0e7122d06d61778916835f03a448b40a18142245a044c089122d00be48b802f1229009e013891680db01b448b41ad852a245a0d5ca99122d069e37a8916834316bc48b41998c0e245a0cbc5e9122d065634b8916832325a448b418f9036245a0c6c6c3122d062e51689168313285448b41879562245a0c2ca43122d060e4b389168303279c48b417f8d7a245a0bec515122d05ee41a891682f322cc48b41738ef6245a0b8c837122d05be0048007034a2bfa0b6c2730c5d05962528880802b33f400a4163810a20d450a84690a6a159c48a415b8d6e159432e40358bf60fcc08f812d14a6274200ac915190e071401a801482b3296c390408791b6021a018c03102bd00ce1c580328097243c38287f100120f3420b804b14fe297c4da8283131e27aa0abc8b711ce20ac37641398c6603a448a8785122a242c2cc813882ab001c00440a98152242a0a9c00704aa189209cc90b0f8e1f6206ac535122d02a606a8a72811b2aec48b4067922e019c3c2891480cf019c00481410b72068c0d28833122e03a426a89db11ca1df4483890c80cf2434033891481032454033c91700ce16742cd88eb0f0a11a451f4067801204e448580810c6603a447580ed047a2f6408484430772155c552808d132a019c4758785047a05ec37c84d10db6244c2d480830151019e48883a1009a019c56b413982a618cc35b829501d223ac004855717b203b411e844302122a941dc808d168e073403d8ad68103054c31980e90272242c4c288190d6e020209cc90f00120e2c01b8447047a04e42d088db0f59054e4048008811b110c084808d1329054648b882b013905363ba891481c71f9c4d580e28297) (ReplayFast.packedGroup 6 0x10646778b8102622c6404785bd15da05b400a8987037211ec034401781da0424003814d001208f404185a5094a0e1c0d485070b9a006c07087a10f4a296c036802b12a6114406b4011801211444da80310c49002e0bd81710021001e004800b000e034a005c009047a244c041800700560e1c50d8a39017a09f404c813f001600f41d9400b82b612940848009047a020c0528168800f244c003800b001211d40ad823d0106169400b8109094a06a403284d90fbe09840e681a3070e0c7426789150566285c2b88253121a009c23d890b122206b40c181ab0df62a4c33d873b05a1005e2d281a90232014a008ca810005003e09b86dc80170024489815b0b4a020c03281a3070e0c7401284cf056600ac036800f09b21f7c2b88913122a00ac00582530462056c0848083094a073408685a5033606a4008827d082a2c4c1988449067e053c048809f04a2089c4858407023a05fa008c097046200f41d9400f8012244c0ad8083070e16940d184cf005601b418e8065056611d40d78231094a141c00780a50cdd003e0ad80090462042404184a5039a025c01e81648017094c118815b0212020c25281cd014a0804058816b1216112434f4007800e002411e8161121d001e09f800900fe243a002cbd702921da2001c009046200140018009001e042400580030012005c48888ed0192001c38589130a7a2452005c0110352002c51883b303e62432008c01712220024001801912260044230890c80330424252815515c9004600280030c22005c48888ed02e6044c0cd804f10ee00240558b3d095201ec037400f921e28d40044005801208c408988ed002e24440078aa7122a0a2c00180090022042400280188023244448782a9089e09ea007c003002e24445538324800b1c14488818b0a7a0eac4858005057219fa002c3bd122223dc0ce8075033e2bfc3a6836b06d2128402d81e305ed000e27e88ed001206bc010817304622a7c25486891072016400b81390092000c1c58037089e1a1c2d084f0800704e400480490042016427e81af02e62a7c25488ed02121a2441c800307e2105426b891501ea05c40bd8193002e24441d08aab1219000e0248915004223b40d784fd0d1205c40bd800902e621ac1188a9f095203d40c981090272005c48883a110720014141802d0da6050c20a84d7001e000c02180a908e213e4109898300be0042007c62507b601ec10981cd00d6032a002c4510092245401088ed035e13f4344817102f600240b9886b0462016454f84a901ea064c02e818b0fe2042409c801712220e840bc8839115a019c4a98005016a10ac486843308c2013401d823d02b100163f889530e520424488887306fe264426e86b10d4205bc002832b0146197432f84f9023a02a4007898b0d59012601088ed001213f40d7817310d608c402c8a9f095203d43f8810900ba245402486891072019c00b8911079a105c2b6802d136a012c150895309b61ec404280a5043205a2025c04b122d017648a88ed035e13f4344817102e62a7c3f48089093615a43ce8186809323b40d784fd004205cc54f87a7122a2a2404683bb11da06bc01080090106005c488877f09fa08c44c38b4e8043002400b89111226056c3bf85a5130e012409c40198e16244a00bc91509fa23b408580190e1e23b40048231102a042c3f586db09621344487801702c200dc05982b28033244c5e8870f11da0064004881502161fac36d826b121e1fe40418109046203b426184a513aa02dc52d8164803323b438780090462205408587eb0db6006400e8021020e017451a890d121e04c45a287f909a203a4053820114e206dc489844d08be020c5f6405d820e105c1e688ed0e1e0024118810b102a01740d788f50986155c016856d0bfa243c22881f710621cb416184e0816701d405940bf8e82245205dc14d02b604ca058c0c1122d00d601a800880e301c40974029835e00a2051c1591211023e11889d6811306bc0da407f82b6031a039c0bf121101b611880bc80bb1f7c0a8405b896a02c2027c15b113d00fe11886e28023056c3e74007800e0022005c0070011000618e8913122a000426c800b16b22c4452a843f09aa00442258b7a80230c744898915000213640058b591622295421f8289002224440d7847510b6002400b8713186a33bc1b58cb10e8231c46438123025624345238c1f109e222401f8009021208f426c81af09fa155c53f83f3082a086c04989d6807f2e5c54a80e4806713f42ab401180222432017cb7b0f262492008c00109b20c7448981af08ea216c004891506aa0d7401f8123024a049c095801109fa21ec2ab8a7f15de11845238017047a04241f986fb0b6a20ec20a86270072168409a80fe802300fc00084d9063a244c0d78475122a0d540918125024e04ac39b846110b600241188a4705ce005c0848135035225e437d85b5031a036403985570c5e05742d04001807e00244868a2102560004093890d009e002401f824d009a0e840d7831d12262454091812508ea13f43ef80110aae29fc5778461005e0be401981b307e500ce26b8aab16061f1a008c03f121a000402683a1024e0494027831d122611d423082f915de0664091812b035e1f7c48a84fd0aae29fc43d8009000600443af84d7076608c40198265121e1bec084883b03a60332019c3730962))) (q (q (ReplayFast.packedGroup 6 0x2bc0908a8d06ee030c1cd80dc802323dc00840059962001400687df01da001c084814d038612a40b7809d02e220e40d7800901b204d42988a47121e08f4009800d1606001c0a68055001204d457087df038612a40b7809d09fa14c4523891501fa15ac0108147030e1e5c3cc879d090a069c28f85d0802708ac0498a6f0c4a0044042802d07e6183400c8b29005602b44a983af0f2e04840814005801203b45238c1f16b22c4452a843f05122a8c1f08b7b109e00345818b6d123a242c5f285310fbe001c084814d038612a40b78a9b013a20e406c890f19de24546438741000a03b400389150e82321c0048a47183e2d645888a55087e0a2455183e116f6213c0068b0316da24744858be50a621f7c0a681c3095205bc54d8cfd121e08f420c8cef13a60e34402875101b601cc11a801511ae022a002c0130c4a00b400480ed148e307c5ac8b1114aa10fc14483e116f6213c48e800d0fbe001c084814d013a20e40e184a901b2243c6778625002a00441f989110a021bec4a982a11646021c5d38be304fa12cc00280b88027070c25481af01da08f40848023148a01ec0388911186a140425981290e262cb404d806b00f2033c6388387099e034419e400d8012291c11e8531026a001c00984d91332003400e81a9029a05140d78025153d004e00480ed148e307c5ac8b1114aa10fc1448b970a72001c08480d9026a08f40a6801312162a8c510810f07c22dec0d78a9511ae0314263801b003e01ec03b8017040a0e7457b88fd08922ce200dc4cb098e001c084814d035206bc2e684a9022a20e4004890b01b2291c60f890f047a33bc3128015005a244461a87130df62cb400d89870056003c151816506da02fc6388cb1190e01e2012c13512162b840cd81a9122a15ac0c18021028e061c14e82970f2e1e640d840218756207c488847b1316261c000836e803b136451d401b8212002406c862507e603bc523890f0022001c11e816d023e023c46d80870bf604440dd813112a601440df80f8802f03b403d8071025201ac49e40138012004c488847b140a06bc5b680c5000e042406c8a47183e243c11e8b11002e02ec00d817b02e2064c48a401b9962244461b800901da2d6452a843f05122e5c29c8cef003e24fc522807b040a21a454a8941165a006c4c3877f0e6e31c455083e1123a2c64643807c803703b449f801d1962244451d84c70996321c0714017800e06bc0048013122211ec00b84610212053406c8135047a189400a801b147608a4658836d06ca1e54147840b02ea0bb200dc0ed0012281448880150b4a31c45cb8b5916da2c441738aa107c2247461b8a47183e295421f8b7b152a2cb416e802f19fa0314003841919de02fc6438056802f0534004883911ee01d409e4015801211ec23081af000e053429881a50a0e261c4c58001051a0a1c30a808e802703b450281af16da03140048007021205345238c1f16b22c4452a843f05122e5c29c8135121e08f420c8cef0df6005c638801505ce08a4550825307c22dec48e8a9511ae004c49f80df148a02ec0498b1902f605c42548aed01ce33f40c782e50a4a32c42b9807d0082322425c8a9300c62a343c08044802700240768a47183e2d645888a55087e0a245cb8539002a0b9c55083e116f62a5446b8135047a08a451d81af121e1bec00b8c71018a001c084814d003612a42e68b3b105e20e40bd818f1962008401c802501da001c084814d035e002451d80c5026a08f41148b9716b22c4452a843f05ce2a841f08b7b152a291c60f82890a72235c00d84a9167620e406c862500260f94096811702cd004e0768007017e00240a681af1476031409a823d04522e5c5ac8b1114aa10fc1738aa107c22dec54a8a47183e0a2429c88d7003612a459d88390996131c0094025811e236c1e68b7d01f50086084800901b2189451d84cb098e04d411e822905ce0314003814d003202fc009401b8012291c4878713035e001c0a68135183e08f4677816f003620e447b877d077611ec508817d186a0db40ca8b2d017e32c46448078803705bc084800901b21894523890f0df6001c298801107e6006401c802b075e05b404783cd01f5006609a8009047a0424043866f025a045a00ac0ed140a06bc0048a47121e1bec00b8c710e262db406280070212053460f8b591622295421f8289172e14e406c84190352045428385cd02f605c4254818f1962005407680070012291c4878109029a28140d781a90b9a05e425488ad0a0e1bec00b8c71018a08f403d8a5b039a03e4103801901da002411e8109000e053450281af03521734254807b039a081c0fe80d9003e081452d8a45127e291c487811502f605c40c78cb102f222b409a8b9719de2d642288449089a006c1c088fd00c1006e60f8b1114aa10fc144853916da21a454a88d7121e1bec03680b70072083c313814b0eae2c6409d807d035a322200cc15f07d600e414187270eae1d5409d81ad122900560088625005a005429d8028802b2a3424380c316f62a5446b8019037e0054084800901b2291c48780110df6001c09a816d011e236c1e68ae301f500564c38a1d002a0e3458c82a1174d00560048a47183e31c457685bd047a33bc23d802b001e30d44ec81b90029006600480ed148e307c5ac8b1114aa10fc1448b970a72235c08480d9018a) (ReplayFast.packedGroup 3 0x27400784a911e9003e0768009047a04240ea8a6f010a0eec0038009148e243c23d8911032a0354084803f089204d411e802b0cde003c41c80a1006a242c0e38051008e2bdc2bc401381da0424004823d035e021c2ab8092800324540068005043603b408487df001214c411e83af000224540038109029a00343ef800901b2007c0b684a911e900060d780010066024a000c0ed0212002406c89a3001a001410d81af122a33f40038741190e169463884cb098e135465887df026a291c60f823d083233bc5ac8b1114aa10fc144808f010e23bc0f98131040207ec2248b6d124213f400088690702155c4278a6f0c5e)) (q (ReplayFast.packedGroup 2 0x532000c00d0fbe03b40038009148e243c11e8109029a000404080030e0a002c34c869d10e204545cc809502de024c0084001800e053400687df122a00040b784a911e9000648a80ed000e002400680050436132c2638109029a1f7c06c8a47121e08f400083bb08f600ac01f891107b6065406a8013003e) (ReplayFast.packedGroup 1 0x121a001c0d78003000a2a7c5608000800b002427e81a9000a13f4003800309b225bc006890c800b28ec4864003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000080500000000000000400a0084000000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000080500000000000000400a0084000000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000080500000000000000400a0084000000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 86, 91, 101, 103, 114, 172, 174, 183, 230, 235] 0x840000000000080500000000000000400a0084000000820200004000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
