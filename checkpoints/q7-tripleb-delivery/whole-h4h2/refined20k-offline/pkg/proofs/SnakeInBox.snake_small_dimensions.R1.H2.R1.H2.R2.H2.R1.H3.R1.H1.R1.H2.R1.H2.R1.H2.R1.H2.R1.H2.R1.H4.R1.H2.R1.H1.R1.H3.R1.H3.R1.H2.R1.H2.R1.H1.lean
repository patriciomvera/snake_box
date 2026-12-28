import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21742d855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45282d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61d439833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c45782f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x10f19b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45b839)) (.fork (leaf 0xe61ac33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16e2cc53837)) (.fork (leaf 0xbe15c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1111d3)) (.fork (leaf 0x10c16f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12781e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d436865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc39857) (leaf 0x107607262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb5d64234)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d4598a5)) (.fork (leaf 0xfa1742d855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x6704e)) (.fork (leaf 0x1c22844e891) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1a433863) (leaf 0x12589a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21a433849) (leaf 0x1288a0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a22c448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43a85d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19431845) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac738af)) (.fork (leaf 0x13225c4a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x11a804)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xc217c2d81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x14224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1a433827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842e821) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4d897) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x2022043f841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc568ab)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb7d68236)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62dc59893)) (.fork (leaf 0xc21742d81d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b43282d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5702e)) (.fork (leaf 0x1422744c821) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2d45683d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1722dc5a899)) (.fork (leaf 0xce19431823) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c32829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4781f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x16228448889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1ca1d432863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23bc738af)) (.fork (leaf 0x111197) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15626c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xc217c2d857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x11318f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234466851)) (.fork (leaf 0xfe1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842f85d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c437869) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de39c578a7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1121ef)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x132834))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239464869)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x10216d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x72064)) (.fork (leaf 0x1822844e821) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d81b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xe619431843) (leaf 0x121892))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d22a453889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da3ac668cb)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12e25449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c69853)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x20230440841)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb4d62234)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde19c31847) (leaf 0x12681c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc5382f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043e841) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3284d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb8d6a236)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5602c)) (.fork (leaf 0x1c22844e899) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2c45682d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431843) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219c32849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfe17c2d857) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xee19c31827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc758af)) (.fork (leaf 0x110197) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b435863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb255d2b8)) (leaf 0x1e22c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1111e9)) (.fork (leaf 0x11218f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234466891)) (.fork (leaf 0xe21bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x610a212422843084)) (.fork (leaf 0x15629451883) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822e45a899)) (.fork (leaf 0xd619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xda19416825)) (.fork (leaf 0x1d22a452889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d239c53867)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1d239c728e3)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c43786d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12789e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3785f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17e2dc578a7)) (.fork (leaf 0x15e29c4782f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822f45d89d)) (.fork (leaf 0xda19422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6565234)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xba16c2a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6d05a)) (.fork (leaf 0x14227448821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c31847) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc79873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd219c32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b839)) (.fork (leaf 0xd619431823) (leaf 0x121812))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21a433829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19222424809)) (.fork (leaf 0x16a2b452825) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xda1a432825) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d63346584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb4561234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc217c2b84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16224447889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2744d88d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x112a23)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13623445883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63cc758e3)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x10218428821) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca31452865)) (.fork (leaf 0x2022043e879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac568ab)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8569236)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e62ec59893)) (.fork (leaf 0xba16c2a84d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1822844e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1a433863) (leaf 0x12581a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac32863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61ec39863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba354668c5)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a228448889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635469853)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x102a03) (leaf 0x110619430))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xca18c22825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x114197) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb355f2bc)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea2d452895)) (.fork (leaf 0xc217c2d84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3b4758ab)) (.fork (leaf 0x12223c46889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x640a813024043084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5582f) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432829) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x1e22c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1021842e859) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437831) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x114a27)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b435865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11b806)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722d452895)) (.fork (leaf 0xba16c2681d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239454869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x73066)) (.fork (leaf 0x1c22844e821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1822fc5b89f)) (.fork (leaf 0xee1bc34867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde1ac33863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619431823) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1422741081d)) (.fork (leaf 0x1622a452889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc53837)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x108a0f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1b432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a23346588d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f4768bd)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb5563234)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc217c2781f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224446889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde19c31827) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xda19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb155b2b4)) (leaf 0x1822c456891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c32863) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a433865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043c871) (leaf 0x114621440))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f63ac5d8ab)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb956b236)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c22268c29104ed133e45d8902899b2c0c2fe8a570f0d02b6586847d090a02b426182b089972b44419449785721fe438f8716891b1fe455b8a9e89170ae438f87670e2d12261e483c50561121e0f08b0488f32adc55c83a088ef1fe45e182af13522a9a23ac4410aa111c6087811105610de61bd8379055511b61b4836505550d1e1a28347056111a67d28fb486c70d8c700446586c637fa230c3631bf911461b18dfa888f0d8c6fc42e985d2345221dc2e91a2510e61748d10886f0ba4687443585d23432177c2ef1a0d10ae1778d04884f0bbc681442385de340220ec2ef19fd0bce1798ce8882f0bcc673441585e63392209c2f319c510361798ce08807002c66c43f1862e320a1f6c31719010fa618b8c7e87cb0c5c63e43e383ae3182181c30318a10f761818c4e86270c4c621432386263102178cc3306460bc461243db86463082053cafd014d0ec658080a3075710c4080439f924e2c2c21283f2872b0dd4155438d85c60cda1c0c7cb0e4a1e321b7c10516010db67098e1505cb0b9458443639bea00046fb433599d61cac67643319082210c42288470566244c48b8b1a865307745824327960204040158106863729a4582805916110c564d689af055d0bf662c8c5b05f3193458342f399ba0ae466f42ef99f633f40b1c743160a058a176cceb16aa33b2175cd171a32062e0c5819716061d9458242e99a120afc68540f99992331c5a78c9c81ef32c407b8cb28017002c6618cb11966076400582f5062e330c07c8c7319063254005831703ae330c07c8cc5195232ac64e8c9119020c9c63841d9990e2d2c64440f9996632c46348b3f18d5002e19480f9062e321417a8c77062a319c1818c5703b20bac17682ef05e60ba40058fb31f622f9a005c00b17e90ba61748c0285e70be460642ef85e6306a176c2ef18550bae1758c3a83b30bf462440f9862e0bd40eb83030626326464d8c871912320c6398c7518d231ac6318c51188603e417882ed1846309460f8c1303b2304207ccc33185a30bc07c831a86530c5c17a81d7195a32bc64e8325192a320c63a832798c2316459c8c5a864b32746438b4719110c8e1918c0f056a3042191c2ed18250c6e3658b00862f31e415d8c7a85eb075c18a8c6483af0c5c18d82f505e20bb461a8c37185e308c6128c1f1826075c608431b8626311218bc30318a50c5618a831305fa311a18ac30318a90c4e61e8003187d0c0e62582b718990bf617582f518710bae17782eb18510bbe17982ef18310bce17c82f318150be617c82fd1f623ebc5f242fd80162fca17cc2e918010bd617582f1184d0bae17782eb182d0bbe17982ef18110bce17982f51f5e3eb45f142f580162fc2179c2e917fd0bc617582ed18290bae17782eb180d0bbe17782f11f5a3eac5f042f180162fba177c2e917f90bb61758c0505da0bbc7d48fa717b90bbe0058bea85db0ba45fc42eb85d60bb47d58fa917bd0bb60058bec85d72fec174cafd17ed002e57c8be8801300245cc800a85cf00245cb800a85bf00245ca800a858f00245c9800a858700245c4800a800f00245b6800a800b00145958006857f00145948006857700145938006800700145928006800300045918002857300045908002856f000458f8002856b000458e800285672bfc57d8b1685632bf457c8b14855f2bec57f8b1285572be457e8b108553236400342a79162000a152c8ad00050a8e3ab800685431d54003429f8ea6001a14ec751000d0a6e3a78006850f1d2c00342678e92001a12dc747000d09363888002848f19d400342418ce6001a11fc671000d08ee3358006847319a400342378c6e000a116c635000508a63188002844f18a400342258c4e001a10ec623000d086e31080068407187c00341fd8bc2000a0edc5df000507662ed800283af176400141c9800e175c00241c7800e175400241af800e174c00241a7800e17440024199800e173c002418d800e173400241858006172c00041758006171c00041738006171400041718006170c000416f80061704000416d801216fc005416b801216f40054169801216e400541678b6a00220b2c5b1001105462d68008829316ac004413f8b52002209ec537001104ee2998008827310ec00441378872002209ac437001104ce17a800482630bcc002412785e20012092c2ef0009046e176800482330bac002411785d20012086c2e7000903b615c800081cb0acc00040e1855e000206fc2ab001103761548008816b0a9400440b385460022058c175000902be0b98004815b05c400240ab82de001204bc16d0009023e0b58004811b05a4002408182ce001203fc165000901f609f800080f704f400040798276000203bc139000101d609a800080e304cc000406f82620002036c0b5000901ae059800480d302c40024067815e0012032c0ad0009018e03f800080c301f4000405f80f20002029c075000101260388004808f01bc002404580da001201bc06b000900d603480048067019c002402f80ca0012016c063000900ae03080048053017c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xadc0414031856a00c20f1c1e316090bde00282f6890b1214586447b88f62c32332c481161911fe23f8b0c8907120c5864663857e05da330c2c70a71077e0ef8b04837b06f458141b7836e2c0a039c00300e506ce0d98b02837306e458141bb83762c0a32fc2b90e2d0ab600382ac86730ce458446538f162c0a327c785160519363c68b028c931e1c581463b85ce2bc21a0c34116110cde19b8b088c5b002457b460190362c1a081c103160104060808b008b6f0adc31d44158dd62c021f4c0090b6d0c4e42184f883b32c0c3b18a570f15010e0218601160502fe20a80bf19a203e46638cc919a61bdc5808cb3196e32841898c8701aa322205fc62d07d232cc65881d907d232c431680bf0626328c64583e50bc20bf41ee83230c1e0f6c60e8b2f183d076664e8ca103b20c4a05fcc87017e32222d8ceb50b623ada0dac1b516050c4618483110555191e56788010ba518f62c0816105dd034606880cd055518e643b864b0d6118de6a687d31a9d18d622582aa820f041c580433b96120cdc19d82d5008e0ac2319ca690c63290c5e68a3a8c1f183c61843e987d232ea29ac5351ef118be29a8f768c5b0fa465e42fd85fa31722f0c5e118d918ae5308a428c532c1c3248627960e211440f46259eaa3d5c29246238a3e144458c43499cca0d2473346219b3e21246d0461f8fb208441598005056118766ed82971bb1186e6d68d9f16d636821f9c0a5014220ca038cb0b07e62d141fe406f80e201bc19441e583ca2c1230cc2971122224c5828b010a460164194461782ba2244582461595622ab458d461386b60fe2308c3f916f20fca2f5c65d0995100e28e817f09e90fb647485f512050f8e3b3876b055d0a5e14b88a116010cf613e826e864b088410f82aa862f2c143a085be85eb0cf458442f38ef21dec15742ef8a461732176c2b50bd50ba63ba876f055d03b603e80ed0555075e39c8843106d042e580836f167a042a07bc3c707862c6207ace6506b2399a005c2ed0c220ba4177830319f20bcc1f683e30016075c17a831719b2331c66d8c87064a03d46448cc90d26316a07acc6118ea03dc6448c871992331c6348c6b01ea1ae458040f7990631c46408c97195203dc65f43e387c6324420180f919490fb620180f907da32a4660800b19b518461758d2285db34dc69a86111a4a0bb46934611860633d4215843b082f0bac6904303882e18441f48cc106060fb4655461199ae0fa465d8cb1196633546648b51198d0fa61818ca7194a0c94189c2f119190c0e17883e319250bc61f486110c260c0c189860f05e1184e17e8c5e8c231784637460f961218443078b01185e182c6164611960a30bc02e8c2c8c1f30b402d8c2e8c1b379c0038de88c1338840028e228c0b2c247178b0b061e38c22f7cee708663ba22f4cf4b14b23d3229ac5351619179e7ca82e71f2d0fc67ce80091f3d0fb61f18c9707e2178417a8c7287c70fb42f382fd07c5179e2f08c708bcb055c0f581e48bc72c140f7804d090d178663480a518d513666638cc90e161c1415941e18e82224426c41dd960a077404081e08bbf0b6c18482bc8bbb22fc48545db92fa25e458d45d98cfe17c42f545d78cfa19fc15745d581360ac22e9ca9d179e2a921cac3710729174651e8bbd1489173e56689a31539173617184b08b971e2458145c98de20aca2e3c4c3098a0ac222ec0c1018a0aaa22dc45d08b60aaa2e2c91112360aca2e1c97312ee0aca2e0c14b09d116fe3de8b048b7b2c34262814b090116ee3c181b916be06ca2dcc2e3161116d616c84c30b6712ec5ac84b480b7016c58445918e1a1c3c58d44d58c821ab2013c7e10fce2c6a012c037004e00942c884d48b6325bc4b482b28b5b239c4d68a3c8b23164458445ab96ae078a120c9f113ee2c6a11cc24109f208e411d86aa8b53140454e459f934e2694157459b86762c222cacd531ad104260848b00854f0a9415389028a37226432b88050a61091e562851a8483091c12086aa8b272c140f38b59090d0a861508b028b231084585458f9606096c150883a8afb24342be45899ebe0b1c7b0458796ce09ba2c2ceb507963ada2bec6f5131915e60858b008aef226444e836e8ae71104586410596022cec08243f796160fdc5c083f28adf1d8c52040a5814a197c580456d9d123a722b3cef305863bd22a7cf7f0a9d158e580829102091566585837307e5155649684f085bf0b7c7c4454f85be3e1a219c4331611152e3ae873d092d152658187990f4e1e22167c2cf16190a6e581878905361e1a14fc29f16050a86150829d0f09096e12d8b028a8f108458442a38cfa18ea14fc2a3053e1e121fac3f5161514be56b852e8a870e945b783a68a8329045ed8a3e8a7f1f343e88b1a8a6f3cbc2638f308a6b3dcc2b08f7485bf3e0c16f8f848a672264298452b92560c52133c52b1601096e12d82670f0914c6567852f8e8220ca280c92b0a0114b65728af68a571b845d686e28a372b2c58d4515900a200c157450f95d6268c52244e389c62c2a281c73b055d140649482ae83cf079c58244f9907a2f1441a44f7848e0a7415944f187e62c2a277c6ad175a1aaa275cb030f0e2ee43c244e989022dbc24144e3930a137e1ad83fa89bb12dc5ba84b889b70a9c15744d990022b3c41944d596120cfc5b9833a867f0cfc58444d38852) (ReplayFast.packedGroup 6 0x21043ca473990861ce23ccc2e10b651e5e580829102011e564238b1a8f273ab47604085810a199a38bc291032a09b2326c0570e2d086e324821b0c991e3e1f18a3c8f1b058c41941d983b21e2e5d785ca8f131bb478387851e2a3c9c79b478787c20ac23c2c6a10bde0b7c31784170a9e10ea3c1c4bf16311dfe42282b28ee30a4c58c476d861a0c1c19243f596160fe45bd83f48ecb35fc6c9475f94ae24123adca570eb324145e389068eaf211441c4755908a195441c40c78bf22414063822517461aca3a9c63f0b6d1d4658580c908160fe2139c26d16be09ca3a7c5fb120a089c2e5474d8e6a210c41d474b8bf21bc4359474989fe100a32cc6590b6d1d1e4bf85fd0c96220435647458e82197456b88328e872c04069828d0201031e112821d0d5d030e06180c705551cf62ba858315391ce639c883a89f312c41da8163014a13e239bca4b14891cce43a875f10e106f658181b716a606f2398c2cb078a0ea2397c5f305d91cb63b8876d055d1ca6222844305551c9e0ae866a8e4721d4390c76910e11c7632888450e3720f45db8838890715842ad8aa283f702c424141f583ea07ec2444141842a05022d5cb050b56121a31ac4490c691c6638387030116150a38bc039018e05f4018471585c20af2389c14b03751c4616282bc8e0f07ac0f7848888b3056c335445788b2115c155470383d607bc15846ff889e15462ad85508ac3158458646fd8d1216da353c7ef160d1a7e2c28ec08d3b13042b484ba8d3716040af84b08c3f3a44755461d9cd63a021b6c36d1ca9183e7208e548c1b390472d46058c1a1812304cda51b7117a66d28dbe886b10d46c745e79af6363a2f0cd7b1b29107620e8d6885870b0c6a245dd9a563512223c2c31a7d108e6958d3e87bb0f7430e8e6c87bb0db43048e5686db0db41ee8423088e382a1b6c36d1c850f762d383dd0d3e37422d3c5a70d3a36ea2d3c57d0d36369a2bec4350c1e364221ac4350bd235f221ac41d0bce35aa20ec2eb086a3552175c2c3083a3502161c40d05d634b2060c97b058615f2041c2b70182022410b80828b131f54104861e854724ac31f82b70ff6196415142e791060b9c4be8a5f157a2bc2286c5a70a190bc617886a686470bc465b83230bc2333a206c2f1081a177465c45358b1214d2351c5890d451a8635086a28df73cb479e46f99e5a3cea376cf2b1e751bae7848f1a8dd33c2478c46e79dae1182372ceb31d8d1b8e7598ec48dc33ac476246dd9d123a7a369ce611ced1b467318e768d9f398c73c46cb887239321b1cdc506c51b1e6e383628d8b36746d846c19b3636c235ecd9d1b651ae66b88d868d6f35cc6c4400b80163582354c00b1abd1a9e65b840c85e31a9c1788c8e8d4f322c65143f19f1a0fc221dcf8b07e110ae7c68f90882f3e2c7c840bf817e35221edc0bf1a8d002e05f800b1a950c0e1ed8d2e817f1a9c20b843b085602fc1818cf68d4f0f6c69946a587b634c21f8cf8f07e10b7e7c082de8a6b3dc429a46a39ede14d2317cf6b0c5d16267a485888d433d1c2c444659e8a11922f7cf4308c91186772846088a33b8c22845679dc2159c2f78eec8acf159c77c461d9ca618261b68e3e8873384421c44379c1e10da213ce0d084d1816704842286db111c30286091c0e0db470b46098c123892302c6051c650d8e6eb83628827375420943e59ba60f92306cdcf07b9111e34f84470c1a373430e8ddc8c1b18346f5469f9b6e1a766d1869b9b1a183e6bc85e99ace179e6a884359a7a10761758d28881b333419142eb8bc20bac21a841d19de332c20642eb85d6346a2f0ccb50bbb322c64f42fd983e0bf2234cc1d05f90fc623483f10bce3e6a1f8c3f11f4511a623485dd0bce3e622eec3f11f4116262c48f5d0bd23d4a2c4c5891ecd11962328f5b0bd23d42232c5891ec9118623085ef1de111862b38efc88a311442f78eee88a3159c77d4439887211441b68e1e88a3182471644398c0a38ea21bc43708720db470e44398c1238aa21bc6051c71109e213843706da386a21bc6091c51109e3028e368847108c213836d1c31109e3048e268847181471a436386c6108c30e8de4884718346f9441388ca104c30e8de2882718346f843e588c20f9430e8de087cb18346f743dd88a20f7430e8dde87bb18346f643db87b610e405f8cf3084d0f6e1758d1e86470c8c21b8423082633c2191c2eb1a390bf61f285e105fa0f7419183db0c1d176e4208845108e210c15985db0bb9134e47584d309e1050615c819102b6050234cca430a4a2c222efc0010bbd1a5e15c8445028e05022ecc2b50bb116e65348a6f0b7212ea34ac2b70142020a2e0cb0d098a1702349c2b701120d84041452d8572063c0ae81408013002429644d58d0a135229cc2b705450e061c08b028993332437b8cc6858f144416384c9069a14e2348c3bb16ea0ef21dcc3bf167a0ee2347c6af174a1ad233ec26f16c209ca240cb0d023604c42404177857e13140ab81eb029605da082c105021113a62748b0c8a9726ac2a5467b8f822c1233cc81f160d19de40e8b068ceb208c5834007800e22a2339c7c5160919c63c78b028cdf000445a45af85ce16ba1fec3fd16150fee1fd8b0a87f30fe4585466d857619ea053c0a5014d0af600082bc88fb11f4586466b8572050221ec2c3087919a615f875a8ccf))) (q (ReplayFast.packedGroup 6 0x231a18ece651cce03d418e834f0562122404a86908bcb179458241bf807a07bc0df48a39146002230cc65b100a132a30bc6170c31186e6d7861b1b16364a4a5c2db06ba1c424a4c0cf0061251e155845d00611d863b085d8928b032c4a1472b960609f40db420f8416083c58c414d829a1cac5814943813e199a4a0c8ed1e2924c617183b88e4f0b2c498419183221c9a49ecad1155124ee17283b892630ea459b83a2919f0b2c15847df919e1f7a497c893106524b643b864b0d59249e3fb8ab7155124760ae84b092372adc30041e1814a028c0f0466f919e19ba48bcb0503c62cc40f249138416083c07b4901852e20ea05ac0b501ed23fe14c832880cb0dbc0328100829b053458648fd9616102c1b583f491f72b3c54e48f99602043c04c810691ef26141ad83fc91070d6c0648421110508266a68d4f0412084415848f5886223ce05183b48b931bbc2e44097836a025c0db48f182c61d0425a41138226045458c48ad82660ac2399c8950e6522ae050869280bb017458447859e3e1bb435082df0f0a3c9c79b85ef0c5e153c57588aa8f13061c0da40dd81ba02cc2434625960a055c0f581e288d325ec4c18b1a866b11a445686251cea3a1c737878886070cd469d8b051606349c0f983031a86355a3c2c4690f091b9e45686e68acf22b42b346a5866a1a92302c7a90c09109e3d48426886f1ea421b46cb8f521b2a1edc33507b50bf619a830285870bf419a82c2817f0cd405f436d85fa0cd43d4836c886b0cd417e84348afb0cd417e857c87bb0bf419a87a907ba3a02223c2fd066a111a2d3c33505fa169a20ec33505fa1072175c33505fa0baa206c33505fa103207cc33505fa03e235cc00b0d711ade00586b68d4311a4350453588d214d2351c4690d45119623484648bdf11a42f746eb8c4a1baa374c6250dd11146456845088c322b476c846091df189478248ed8c4a3c1a475c6850d0e0aba31dc9830c75239634286870629238e0af866a89cf139c52c854091c30aac1ca82e10769235e43b88d691bf06d401a81ba91bb063c0c982aa8cff09d45a68276833b19fc3ba872e8337066c0ce82aa91b7108427848d9960210c4083836f013e015415548d7912a1dcc43848d59246249415743d5960202f408343cf86b612242a14305879e0f5458c430186020c1415548d390022b4454e46139616102c30948d1959e1d0441d48cd8816150a308c6111615232e66486f7198d23266438683191120967468585104917c658185f1118f2204324460385fa0cd41758595083a18dc69d45ed8c0617b417648c5960a0a2c0b081e4918739445848e731cea23061a488bd9cb222e671e8e4489bf2c2c20584de916b18944568f0d161a39445848e471cb239d47438e991d5a3b0476984511e0e3c5437d8f111e0a159c7678ebf1d523a5474288b39cde39c41a48e3d0c1d1bee2348f2910961bec35185ef11630b7c317854f115520d641a8bc110651fc63f88b068f1f295c3c748a98b4a16742e946a988420d6c1da400b866a1aa44588d39115e22a400548b187b6002a457c1f31a49189677f89b11e010cd65868ceb19da189419a8b068c4b053458144698c4a2c2217ec2fd0bfe11a2456cedd130a3b6a455cf9307e122a618180be914f02ec14887b0914b1d8c58148a18176061c43d41898312145c27a48758c6e349a025c18710e900960258025006122767288e58913706540cb8a3c8e2707ac389489790361cc4158488d959e268c55445278a4e1464522488b85b20f141dc4885916e232c337488388160ffa43ec2e308420efa0eccb030f9e1d8c0ec459f855e167c39f848a90f7015443a421b96060abc1f1871f043521d601c803090e72b443d3486b95a2160c1df474b8de217e43a5886997461aba3abc6510ead1bce37986f51635219e17c864b0a8521962108b0890c7146427a4149961a11fc23e81490f0514e632b853890c322042fe84ee90bf28dc5188a9c90bb2c0c2fe8a5707c60a6a42dc2c510a90aa648282a9120521665828057160a148c0b0819306510e0658187630701215e444888104e205ec581429d8c020a7433c485585ba0af2112c225043a1aaa133cb010cba099a429c5c709b9021604a808490a32c2c1858071884201c23c4ce851d363ab43c4484f959e1ce2338c34f056115ae2b58b18813b0274041438196061f2c3928381173e19c240acb0b019220541fa8b08909b1f2c159484b9e6e14da418cf231e6520be6a682011a9d20ae0ab84c509b916be2af85ae904b3a54411cea91d7d0c8e5838677175e19e2178c657106503e617880f9064520867228e58903f35343ee8d4e903b2c0c0bd88189037022c1e4854283e735340f98d4e87af3ad41eb8eb690332c0c1588703007a06f240ac40b16151e2e15a82aa897312d45b984b88ca71e2c32948098bd62c023f9c5830aea1e9a3f3cd771afd1f8e73280f5063e171c25d47df85ca0efa3edc9ad0f8d170e75a85c31d6d1f5e52b8a3c8f930b8425847c7917619ba3e2c285052a1e0a3e1c569098212d23e0c30d060e0aaa3dfc215042e0aaa3dec28504e11ec613e817b04e11eb66a687d51a9d1e1678f85370dda3c9c79b87848f53380c1678e048f0713043c1428795a219742f5828710711e9e5518bdb15411e26372869f0dce3b4c37484510f111e8e05283b48f2b) (q (ReplayFast.packedGroup 6 0x3da31ac6b1173a1ad227bcb0b061e18d427884211611080e40786390d5a080c27b4a4f8eee06045824a4d8c0213dc33c4459828e1162524cd630fe23592488ce651222399a484c97f1211291e2d2859d154d29064a08f268adf295c2b74a398ee618ca51bc6090c09020e0508361010528d61de8b41077d28ce06a8637160608244b0841c94632c2c1fd8b7d07f128be5858429145b02f41fd48c981aa2c0465888cb05d5103620680d5990e322446480d5160128ae43d8e5c945302f41fc4a2791ce23a41574a25855602841da4a23870e0efa206c40d01f2232c65943ff90b610841ff49098be62422510cb0b07fa2d341fd491d88ae0b8c48e474591321d123c4cb0300721e2250ecab70fde1fca193cb01051a0c9a056cb0d05620b2c05648f38b0223ca467c8cf0912287415848f585c6160447a4a1f879202643484a1d8b8e0bda50dc0a3142928661f28da91b79285e05782b0942b0ed45bf83b69413282454e4a13904a159a508c48911160eec04c82b0941f09ec0de49bd961a052c262847a8c4f189c4de4a0d828e11f2035c3a100d60ea23d4c15f0d2d0f963d483e48c0b1ea430244138f52104a363c7a90d8d0d8e3d4836286db1ea41b643dd8f520f72193cb01084a0d6c0518691064e1222505cb0d0ab6110424249478f82251a504cbc3154d281e58682ab028e281658687290b8e13a233dc773112a19ea03fc08100fe06ea4cacb070c962652501c28b04d91cae01e82110e5512f60b084bc9403016c303832893ff0efc03383b493fb15d42c18aa487ff101c1ad83fe93f7296427f82a913f317f458149f78bfa1ab24facab7123e2a824f9ce5f118527c658080590f2d27be340887710e11f9e6d6861b0c421f9a4f6cb0100b2042a4f5ca59136211f23f2cd4d0fca353a07ace651cce03d4338414d829a2c1a399c7f70e65023e04784ba93d3145c34c49e79496298c52349e38ff21fec15749e19cca171473347cb8e4a210c3e5866893bf2c2429189dd80b20cda446c7ef1119138629284e11485276e4be8a9c93b315842ad8aa48e131c242fc86aa8f53372c3468dc8817f1ea405f89d51a8502fe05f8d5a93ab35346a78d3b16ca34e24e9ce7d12fa39ea4e5cf2f098e3cc2397c6870e5d1a2e58387f7156e192c0a688770c0114ee44c89ca874f0b2c23d41338ac214ec5524119821a04641d34125826604941d342d385a60af2344c6890d160aba4e8cb0900b210a419b49cf83e207b458c49cd8c8216da4e5c0d3160127265228bbb14750c8e5838ab70fde0c8a4e3cb01084a0c9a4e2c2ef0a460b8c4e1cb8b096526565838ab711021fe44ca494b96160d6c210894a9383349c2ee8b031aae35640f98d390845161e2c38270937f2c2c21487c107ed252e58582fb129526f614e82b28b7f2c1417485be93770a5c14588388e432ba444986810e4126e657482f311260176340887080b7017402d8b0093270c6c194497d86ee2c2a2ecc1730bb1252e20383fc862f2c1444c831688ab034c0ce8b0088a7114c22a885a83ff07dc0ff84888bb30f8c2ec46c587da235235ec6c50d7a367c6d08d9716d6362a11fc6af047e1ab248cc011002e0e5416d8421076923b654f8bc5154d235e344868b0629228e5808cb1119203e2375cb0b06e2236a374ce651232399a01acb0d0cca06ec0da80350b8d118623086ea884f118437443e587ca109a1edc3db1ab51ea605f8d5c8dd723b4375443991da3c5a21bc4370f5210e47274889886e392a43dc4371c91114676a845090b7035c4be468381aa1a0c58045258a4a2c22346c889160d18d606a868d16010c4618882ab0c6a252a42bc68111ad0d96183836510b51fd653688a28e271c4c58140b9817221ea3edca6916120b8c29284b081cb2c2c21082fb07f5038607280e1070a0efa37ec87710ad190e47387da83f71fd432186fc828b2c340a281fa8e23110c170871086130c244c9419d91d206722cfc1850b3d1d863038760889311241ae82c50bbd064622a8190809703140254695842e035c1ba86948bbb1a942ee49b786b6108417183bc936b0d6c43e49b3852e0a3441a49ab959a2a9a4d4cb0102122d2408149a794ae0aa24d2c0d307f1268658580d307e9267e110898b160d267658185fd14ae13aa4cdcad1154526663fb8a9e932f015c19b49958e3e18024c9c45310a926467698450891b26bc246403180ae00c24c7cb0d0a0a12fc242498d94ae17f4481498b923e2adc439c7ef10e525c648f897092fb03641554979819203ca4bbc9a311510676303819c92eb0a5c1394971862a25c2324c47f090a053452c864892e32adc49ec7ef127925b62cf82ae8dff154437f844d055525ae06b86668b3f05d40b887eb0b3d1b9e06580cf0555041e580810716620422305c6e70dd10d4e1a9895f16311076175841d0b2a07cc69c405d80ba182c58245799602041c599857891df3afc2b3c8ef1d9e159a37bcd4d004e353a08ec11d0dee2c024b4cb0100b2158a4b3c6b117361aca426c7cf1099259644988708ffb1ffc3fe82ae92c33324663811d11962c024afce6506ae399a1a9ce671cca0d4c584435786ae2c224aec839176620da4abc4c502b212e24aac7ed0cb61d4a4a8c183030e0aaa187c30f161104ae3c1812b025e171a4a7c127056125366c586211b2636a2463cb030bfa) (ReplayFast.packedGroup 6 0x2941f58950820b2c1c38a803f161616945868b030f5204121f5c8e105c20fac15e4a0f8b020b8c2108a0f15b1041655b8b1d11da26c457e8104941f0c1c512498f88420b8c2c0898f0b020d6c186842107f60e2c43e498f95b2110c512488795f623b240acb051a7607cc1ee47c595d60efa30dcb0b06b6101c1fd403f96160d6c584898f1c7a1c543e2803f161a14dc7868b07161628746ba82e310fa2c2c2108b1d1ed236d479f861b081a205464e463b95c62954443863a8c37394476489ff1a4e0bf405f861b14e2360c35e83630c42362c6cb8dad1b82104c21b8f1f138229bc6bf838b154e1f8c510498f807e252c58448b3960609f40bd85b510310f966a68d4f041208341e683d10c450c665868509081e010417d85bd068e0c6201fcb0b06b600fa180c2d9077100fe58387150fde2c2c58685371e1a16342d28b2302ca1f1469382fd017e186c5388d751b061af46da83630c42362c6cb8dad1b82104c21b8b1d1e3e28747b48b031e7e2c2472882e30a46108443e89ff160a34e457e8b0119662b0c07c89c1084629bc6bf894d1b7a0f944448e5d0d9e230c44a86dd11662c0c180803e916738f47228e591d922a5c53988b31cde18141a78a490c1100fe5818b0d0a1216f41e18391078e12244c78b19041600fc50747c596160d6c58387ef13622c2c5918a1d16122c2c210887d161a110c222885b07160fe238acb0b16121f142ce83730aea2cbc3b6821f0e2a2c82597c5511619154e2a9847e8f8b110458641239992048c6634135826a1f121bdc43106f52cae5868f0d0a6e2a5a242c38b07f111fe586848516a611fa594c1130aed11660bc8458964f195c0fd47c78ef20bcc51387c6964b2ba44cc471d8e3a1ce41594b238b4a167455b8a9e8a8f0c3c2a34b2188421db42ac4b1f974e075a58ecab713a52c5e15f80f495bb1bcc31a429985322c02516c95104dd28a62128a2c92331094514441d993a349c56e8595000a107219ec0c9067904162c08b0912ae01b658080a3084a160458482e3123228940688055061a01b40824b158b020c3c584842115b119064bf8641127e2e1c4da4b13861e01c458447cf8f9e2c02588c03905552b0e2128ac2961f0d6c07b86908e2b1c5442d48a386b603dc1df40b99146103405c8c9c95ff04b409548a1861a228257ec19d15f726b428a853906292be618a8af785d218c257ac20516312bce248848f098a22b2180c18703060e54180895095e3370420945478a8e1562577c18703062892576c71505552bae4ff8ae18092253a56fcd5714dd0c06180871495bb32746938b030b2a03543d684d895b7060c3d44a25872a28921bdc37b15852b66171839510aa28922c4c5891a9d2b567378a7295a72adc3fd8a9e85330a641d84ac988461652563cb0b06e601c60388b0a861f0c3c5854345868a0bda561c09f07692b060688942957f16546c049eb8c6227ac51f447d948a296423e47138e260ac255ec5950bcd2aee1ad8ab98912175255ace651cce1ba448a8b1a9567216c3e08a8a955f179c51b4aab9cde29cc74a413d827604f40dd434f9cca0d3c73343b7916629ca036c33f00da0eda3eacd4d1a9e082415d87d4954f3a846cb87e71b82104c43d8d931b521b4472e8dbd1ce60f9444a8e450dba396419a4aa1800a136254bcea11d361b922eac3bf07760b542ea4a939b7a0f92548c5951b02364a456c3bf13fe22b2458cc9d160232c446584348dcb3ab4372869f0c16264437689411e4e3cdc2f788b095170b6c15e45a78b4e1812543c0cd013e0402542c5f912092a0e74b8ea90b0a3afa540c099020d0de61bc82aa911b2adc4464a7f88e215e21b6c36d07ba187453ec3491c7929ee4d18ae9159a249a53cc60f0c39266655b8998816709b4059826e94ef0c542e9473395d21cca390c8010e4129d640187ff8e76197a14dcb030bfa295c14d471781a61c5a32dc7ff0cb51f3e089810a8bef2c0c3e785f70b95273669c8a751609196e32d89cc94eb111c53a43d387ae0ac475a83d31d6d29d62ca887501a922ce7288b091c8e396445945398c8214e2524c5e7041216523ecc1630b7d1f563ea87d9056528ce15d82b291b725f446d49d38fde2b3c3d347ed8a2e2c2213ac27b050209d23dec27b050609d23c2c7ed0a7118be13d828304e1177e13d87bc86f30de42ef454f8c5e153a2abc27b0cfd154e2a98557163119ae335885a883b292451940d59492035420e46398c721e1237dc6390df50cd64e98639066922d631c89d31169180e52480d50c0518764e9861c8dbb274c36e456d93a615b2161c0d505850db606a8a4906d910d606a8a49086915f606a8a490af9111e06a84468b4f035452485a685d7035417540f981aa03e22caca490b291ae652486b8801729240058d711b110b7e31c82de8a9f18e42a74a7393a63a12538ca491add29be5248d6c912b274c74345bf960a225430385be94d710a406984f08eff210c3bf4a65828e19aa1eeca4913a6035472883dc916318e435188b094bf26c44314a5d86be276a529c9a30c6517a62f483e494a3051c01a46479346191a35bc02b008a164a036c06d008e253a217c42f07d11ac62fd82b28287054c0a1866a8c733dec2c18f7c8c3729246b786b6885b366430d44199602171c0328419085a1e0a0ffcae913462a920fac1f503fe)))) (q (q (ReplayFast.packedGroup 6 0x10946598f0d0a6e3a847648b071aea18846bf894d1526222472e86cf118619dc372843b0f46107418c8569091e059c0898665145e051c1838333016e0aaa0b3cb030b2a107410684050c4504ee0018b0b124625f44928b050276035c22a82af05722acc584413b8fda3cfc0018925160a248c1748b0b12fa1494584842111b61844187830d060e0ccc18f8e3d0a8239447328a59160614dc001891f1d422c2c4be8f69160a059c249813b0cca0a5c44c81470c0a0aaa0b3cdb51b16349c17e80bf00162c1c31086c108561b4c6ba8d831b2e36b4578887b1cba39cc33b8f0d1d922c2c69c8d431e3e0cd472c8e45152625346bf8641084603e42068cb1193a10943a8413b90ca12b2001c52500061fb42a88a59160a04ec3b98ae909c216b44d7865b0aa504ee1be8b030aa227045868b530ae62c2c0018b050276034c06b80d90a762c0458485eb0da2058c19289510cd504ee5818551138215cc36e813b00062c2c29281670d962c220b3c27302ce2c0c5828b090da2067c5818b0d1612141c059827506ce10041fa437d8fde2c1a0cfc273052e067c0c1877709ce25441be88e711d20adc2698809055d2706001898b160d202639d88088aa3000c2a8857313162c1a2a8c9c116161b7458486d106ce154410f876d10b615624e0c00313162c1a368c3070da1263e52285410eea0c52411c425017a28c2001c7ed00051e8e6c58822895b12b429884ab0f4525ce04f869087e3194441e42df85be0fc22a8cb0d0882282c2478550925f0264084445b91221fa422d492d840a0ac248ec8891cb923de58b89e088b71cd442188f686f3116c1bc4919975620f23c2ccc90b22331a21dce511612391c38a8e591c7a0d2456a40b7960202dc3c24417882e10ea47bc83d17561d3245fc94d152522764bf85f31259225607c842286ff39cc321437d86fa0dfc42d8a2c90c70a5c33f482d8fd227ba411cb071aea188455747d99c7a1c521ddc35f01ee0eea3c2c09f02111b9632486e484eb09d4586473f9d5e3b02395c04d0b8d1c8644e8ad4841b35341068d4e8e2b183423e87119ca2183a32dc6850cb51b762ce8b0a8b1316246a64559961610842ac46d186fa2152007c013001e24722a3c54716151b2e5858b6916411b1e43c87208cf723dc58544378d8e10da1b1c363086d19e636386ca88570d8c36542df85be10aa20bc2df082d19de44a86dc8c93225474d4643912a3a621edc3db14e102fe05f8a708827370c20946419ab229ba1ffc2fb07fd189e23f864885db0bb4585460992322c2a302ca87160113f627e89fa8bb305bc2ec45e9879216041ad842101360b8c1e045bf887e05fc27f88628b7718fc3c244e194b213821b2c44306c9161e491864286bb0d74388455385e6289c51f43d59602044c1ea44918e7e0b42176c36708160fd2168c65d125d0af616882bc842305f40bc82aa840722440fdc7e910e101c66d485e88087102c23683f4807f2b5c32e88990e8220d2001cb0b06b6000c2918b088007000c1718b0880072c24583803f09221fdc55b87f31616000c58685530a4a2c143b98ae9162628fc0218b01084a27fc5618a59164a26c45818b0d04fa01c43e0818314a1010e5898b09160e2c143fb8b2511ae2c0c4d68a590ee62adc3d389a313621fcc292842113fe0ed405281fb062a16fc303820305da19ec2e38043042216ec0a6882d0c9619da2a9c55305c62c222a9cb09007e12445838b2513621494582877315d22c2c00185530fee2adc3f98b01084a27fc2c38a3f14b22b0c302445190461142302cb0d160609f413488a1006a051c3e08aec8b0f2c0421280bd061e137a2a9c03f09222c1c0018b0b04d22ba458287f7164a26b44d78773156e2c344d887f3160614945938a27062a28fc2df860714b223c433d8b090e56108457944918922148c5844491807e000c5858525160a1674586855b06e62ba43b98b130d1627aa0dcc1bb165a06e2181c30314dd0f964e08a6e86330b8c210887d13fe0c641f280f51c7a16543688e450bce27cc30488950c0a1b74595860d15a911f67388a728407149429187d90971000e585803f160e192c43b897f04062c1c01f87f716160dcc2ba8b07007e2c34082897f10ee192c581852508fa2c042128ab70006156c23f4203964a2adc3fb87f311ca180433c86ad040617cc45f83150c822c22001c49115e60ee40018627117e25cc49f447d92fe2c1c43b864b09de2c9c2f9855b15d21a2c4dc8afb11ce11f2246c471020d0fae18a8b2484eb1e0c2a9410593621104592403f807e2c0c5858275042e08540828187161a1ca45078b08820b2c2c08284211611041601f8b0b020a2c0c2c083eb007e09d410a8217161603645868729141e2c221f5c58704fe09ec584851f07d509d6585827508422c2213acb03007e041413a8b0b1612060c0c3858105c6283c5778443161909d6585858104ea123458587150f522c3238ac0d901ae2c343948a0f16111236139858702ce09fc2468421161112361ad8b0d07f20e64200838b0f060efc24e847e87d70b8c28888a2820b04145828523161104160828b0b161a098401f8215042e2c243e0898e820b2c1c325803f0b021c54581852516162d342d2848d020a293c0c181870c6226c458a84e70b7a0c9c4d689b10306061c1ca819d0bae0c544f185b7056e) (q (ReplayFast.packedGroup 6 0x159c2c28ebe93e72c342208555961a0ac42e3855493d7058c0b0883293bb2ba418a87d692171604512425184a2242a4e6cb03029607ac0dc499991aa26623c3c5010b9d1a6e171869a8c0710343c340d58c06035458149b98d1a21dc13743db87b6353405f82fd1a4e34945b18d4e8a17296428546018c022c1243cc8011371004600888788e9f1d3c58146af8fee1aba1d0c185074106960b781a4925f24bc58546dd8dba2c1225ec523097920b6449882c938f247c53d4921954a2f4454f4919923220ea36cc2970db11936186864c8c772ac431d465b9242196a28cc5191d6916a60b98185159a16a24e0c01d003208224cdc023003e082239bcb0502f62312196cb05065e0cb416a870303c51986530873686af0d5c33049778e0606e24b1c4891469243e183830d0f7e0c1c3e089510f51241e52b87630a8100be1a0802f066d240e58080a3138d1e1e4e6890e8e5f07944a68a168183258c4c380c08d5f2ba442b45f189762d6c25b43a196060f8c52b83a08bc7102420089ce8b7f102420087828aab0b2c23f45199d6e0f5c3c34453855e289c2eb85f305521724357440780a2121a095cb050522178a094c12b15fe04a42e343a18e3e231a0c8cb0b0b420642032cb01085201640324189887e1684185818883230c2c48b412596163cfc0c8830b161104660928119096d0d76205808907410c260d084e883232c2c0c8850105720c2442d835d16190c265858f3f0b420fdc5858421161109465ce890683232c2c79f85a112fa06441288f3f16160c2c5844251922e2c22100c1ef0401069647482f30e5d02b65528561015906465858f3f03220c2c584419196163cfc2d0897d12ee28842aa8985080e2c244748b0b1e7e17cc2298b01033a2c1428c84f514b2240c16781950612216c0ae85bf00b607f450081e304a206440a681a50be22c1a2dfcf3f1602067458288e90b42176458185bf161925de5848421161525c615985c5150915c658584290ae118062d581e500a218024a6c1e5005a0ca21b8c371128b2d740ef493f87920e92497c40b145d246e044894480d701ac57083a88fd31e543f4871a8faf1da43eb468f8d1e1ad435782f9130a0e8248bca6b1615243e69c8b051606349431b8ac8811f023c258490d9616032417645998b322c2a338c671056123ee11f884c91e7246c58348db9116178c461cb050e060ac40ab8916915b2834586489d9602043c49746d1961210c44ee43318da2243419847ff8d1a09f435647eb8fd61ffa43cc8dd00611f9e6bf8d990fcd0e0e1c18a2283f31f4c0fc8b0490df0c3c1fb486d8d0613c2432c64b12fe24fa418c581078120be1ca88f290332c0415580d100aa0192404ca5914ae06ea3f6cb0905c610844ef809f0f811ec621082e313fd1ebe2e38b0c8f4727f45614771960210a406989f08ea32c2c4da842106b60e2c1fe472d9602043c54041b983722c0a388c16303c915ce1aa8660841335346a78209160618dc582882f0ae51b6605286d902011b9640088fa840308042e546dd83de01442d545af8a0e16ba1b3c58d0b2e2c62144c36713b5047e58085c70f060134144811f06dd062627f81888da31e5448783308ce3171c16b84ba8cd725fc2fe86aa8ccb10840288057072a22b230ec5fd0b950d661ac86708af32c0423882b1012215e2308c59b022e0cda2a8c1630bd50dc614b855083f7224c0fd40e786e2039a303c56d0dc118060aa82b08b7b207c3f282b28aff0a0c3b8442f8afe10ba25ec58105c612f202ec87900b91656400899a89eb06542d084f48ae707e4158457181a20fea1a3c2b1068e01441a145539e3e14dc418455182c61ebc194453b89ae1982281c15703d1139e388861c80e704bc039411b8ae210ba007c575001d0436086811b068513860ab84c5097112b62fe8a57144e240a209cda9082512764d88a3a89232b5c248449396020a44302448f90da21bc51d44558d0e227212cc40d04b11016492892305e6101221dc65d1071107657489708007000c2918b08881f2a6454a8a3a880b2a6454a863086fb006c00c801d10310cd67398676863322c415dca370c422c1a13acb07086a188451b426b81921ec212cc5dd15bd093e346864b0c0104ee13186ca81df1b2c13940e7860e2a2a01ac2050cc5000e58480351612000c5858517124a14944918b0502762ba457c845511b60ccc0b8855314b22004448872d049e181c0ed88710d1a09ac4be83f51616108407380ef0d160dbc12c81b484d72274583424f8a2e24942928923160a2ba457c88e90e5a1cba0b3c0f50576278201acb050276000c49289230e5a145c574826b0a4a2be40b8855314b22bdc4d88b0b084209a412e824f11d20674397868b00b6019401a413b82761fbc58340e5881e039209dcb050006149409d87ed02cd067e14b853b04e5059e492892315322a5457b413b961a000c29287ed0276127424d84431616111442d89b1124a2c1449182e9123e25f43188a890b4a2c2421088db076a1f04052809f160222640ce85031065059656789768277000c585813b0b4a16340b287ed1e7e2494582892305d2247c4be8f691b6a149469382fd1a72350c3188af913460ad40ce88e91e3e32cc2a080f914b2108c3208b091ca214446c58d2705fa02fc6c28d970fce002c35e8af1086e2c0c2de8b0b1602) (ReplayFast.packedGroup 6 0x1e42170c8d51645093e2d28b0a849b2c2417d838c82fb24ac4aa417192fa03920a7c8d70e6504fe5788362826b03e435240ef82c22712068cd8b0c421f2a03dc50111a501de57489a30dc901be0b8806f14f62c22037c13502e22c0419b8b0900de2c2c2ce80d301dd01be5848135123e2c2c0b88b01084a0cdc5478a9915362a54492892312fa0bcc2028525027e0c6c3198927160a034415c807700f601bc0a788d5144e2a4c51e8a5902fa0ac43968455160d04fe58484250aea23d417183b5014a04fc58288911066058c12685cc82fb2c2416a8481067103465828b01084a181458487c10da20b6c40c80d102fa0dba09fcb09001e1fb209acb0902e22c041488b05123e2c2c2ce897d084a034c1fc8a99152a24944918a7b0d962bdc586857510fa110423a85b9027e04d2126c441161905c65838925152a05c449182f3105905c648f817116122c2c2ba859d0ea105c65838b0b0ffe0ae40b880d70f822c220b8c337161616740b8817b15362f3c12783370ffe0ae45478a9b12fa0934585859d16121db43e083f504e60a5c1f9839b0ccd093e12786cb1611093e127826e82e305c43ff82b9161616744be8b090842287418580d701b228841cb837882e32c143ff8b0b066e2a3c54d8a95123e2494491897d05d215d42078575160a0ae40b88b0b0b3a0c3c57c85470a4a035c06c885b1612115c17084210f6224bc2dc440f881e2c2421087b105c60ed45868b0905c6108429285750572167422085b90e76171c01783070eda1f0442d897507e524be01787ae8fff247c46a8b0b066e248c584892f0eda0c1c2ce85d712fe17cc0ce8b05161a05ec583864b0ffe09bc313885a925f2c2c58485750b3a1d42313c15d0d2d15f6499893707d90aee2be82ba866f2c0c4918925152a2a64584862714f60cdc0628b068c4f1e3c4ca8a2689db14942768540875311fc4fc8626822f1c0c165811707b20f9c1d449278636149458281df16ba1bc21b8cb05052e058c1b8490d8b3a2432428c30f125e2c222ccc8d5124d03960728b0a866f2c2c1b9859910a105f6584833706760b6c0ee817d0555162e585858b08120fe2455c16314c91c9e1e2872685332c0402c829881272c2c21084df11561f02043c08701260da410b896a800f21fc0034b2f9d4220922e6c5750b9911d61b9847489b708a426d475f8bfa08fa307c1f31609147e513875e88fb11f4728860e87d3147c1f448ff960a016429188fe965b0b8c1da4ac18a460e32402c8990e7617aa29cca3d061e0e321f2c8050a7102e658180b907c90f7e04488cc87b30f7c1ec89ce802700540098ac0896b056426284b496571efc3d482aa90d3168444146b390d21aca2d1c4170b460b7a396cb01084a032439644978e76125a53ec30f07f5297e2b48b1893bf25fc4d34945928a0ca24a7ce5116121b3c3698a7d10f50d06017894f068115c63e0857091f71f04017438d961210841c6459b807a03ca21dcad1087505fe0bf8a5f09fe2c3208bc9d1022e166a47cc17b09a11cae584842913bd0ee61de83b9014a160c4194603960a34e431b8b1682ab2c140bd81548a57158450b852b0f4d130e47d85ca836f26141fa402d9602130c2628471084a042c47c872a805300a401681b68a53180c2f3411b8a52046a593c155160913961878a5909ca1742592c2d7098617c2367c6cf1ca23972211c40d08452c860b08ae091ff2c140b088fe963b18fc2774b179a862b7a58ac0890ccd0b26011801d05912bfe1858afd95d2208e4d18a38851f0a041478b188fa7208c585421384261f4c5814afb960e1fbc4d18a96934f17f44d3400f8a46003a579c8990cba20d23e5cd971b59187652b861c8e6b1cd43e54a338bca1b1c58149638256230a251c49b09460ca2496c3c5122624b220dc41b078628d23f2c7e5146520061ad8962894f016c18782e30842148c19b44a186162a021a2c4a1094d0b2624482c9068906ee40089fc82ab05540f58a6e815f01440f781e8815702ac05781ba93bf2c2416e89de95c32b845824aef809e0ce2576cb0500b22bae582815d15c3148c1944ad98c7e289a564ca2714792aee2928a6912992ace0b18a6e950f2c2472880f50da5264e3478b0c8de314944c9468f8d1e035c585468f950e2c2c06c87288bf31bc42fc868e955f108455d41338b0604ca553c14b08f501763b4805c899f25fc2674aa18ab611d2543ca871602034c5854a9f92c2207c5508208950f2a1c5844659935e0c542808658952f15842ad8920950f2a1c5834a8b83ea1802543cb0b15161abc5828263150e1b1c5814a93960a07bc2034a8b950a216a543c1470a592a1616280e69503108433d42c186b61cc215ec2c1057929ee580897d032124fe045893e91c316044704a73960a1c1c53744758aea11d2538c0c901b61d1a358c15d09b903163a388810c962eb4335403b96061ac43294011818a00ec0084a6f960a079459a81e69467207c519820892cb20044b24a6b8ec629864d18a691485194e5818763109a194a397c72f02ae0ac252ac40b079d294610f8a64915b22b41554a49814a20d2048c0870122199a51fc5c10aa928c6026810a945b120c511c2d910d52876585830b0ab1285e2b0853d1549283e1b989da941b2c2421882e313bd129e253832893572b344d58bc31539282e36c883693f7))) (q (ReplayFast.packedGroup 6 0x1832237c297112609b20adc52302b510be29c8abd12c21622206c2070a750b4e155846d05a50dc641c895d06e220da1f2cb011962132416a43b19d422a0a07ac0f516110e9649488d28747066c3194159898a056219dc2430c06349a0acc159096507960f28b0a865f0b8c2c0843114350c6e69c860e85eb190c0cdce511cb1050617a8b7b0671004600882aa81b7036c5854055960201541d840db81b62c0c0c440db960e11242d084210616036c225885b07ed036e52b85a11296005c0a08145160a152c20288810b420c2c54085fd0336034c06d8b010d661ab431f8763144e0aa419b85c883371684210830b07ed0516185851d09e905062d0830b09fe2e3427d8b030636034c06c80c901ae2c04540844906b60c440cd87bf160e29c443082f902822c0c440899d029a238a0a0cb050a3a0a2c0a0842f028a11bc23983a285770aec53c431b8842168418583f6802f0b8c28b831b087e17c400b85c716161084017431b86162c2a16acabf10ea13b200bc5e9161500565848017002a1f0439541a39602044451841318e06068c165813108f50a6618787d68487103456f864113aa108a11bc0d3052209b2039c70300e60ac2116c945160908a62d08006828b05145824007800e2c1a0adcb0500b20a440ee40eb960232c4465844681532b7c45780f8800f1fbc00340938a0226aa034c421003a0b544004007959e295c2d28a6b160a0cec5a68069161216743b3876b0f0e0a6421089a305c20a2c440858d0b2e062c5048a17154a2ac455681e5161a001c1ad84db0de1001e4e486610a4a299c00382f904520abc15280eb06b62c1416083a507922a2a003c35b160a2d3414c8421014e288418683070f7e2c145a68299014e0b041ad842114420a2c2c685970316001c58280931036056c0548600800f2184379897b08d21e5444780070efa19d20fbc30f144105161e483c5151503ae4c284ac81530ca40fa832f1469029e20586d080d3220419d87690b3a3da45a6858d0b2e36d43b3876b0316295c2d28a6b1612268c56787ef02ca282450b89db154a1e1c5868ab1155a3a8421080a704860514114823700d234ec0058d8b0c421b0458481e51c7a10ac21085851e1a2c347468ec9160a394479f86f1139219842928a6715ba102c393827d103608246ba8d2507b60bf40688d4315e22b7c4a78a2b1afe15b46c986e11432182c45a8a37157a2254658805901d602a42434069960201a431541458676029c1218a570b4a29ac5848b4d0ed616743f781650ece07944d18acf154a2ab45588b0d142e28240c58a27055e272433082a50a4a299c0a28068815307d41d240698a4a2c242108b4d160a2c043b8896900b2027c24381dd063601141f38068814f0cec3b4859d0b4a1d9c3b587ef0f0e268c5678aa5155a2ac450b816511022d340c58a5714d62c1458480a7144e27240fb89a30b4a0cec3b38a5714d6062c3b48881159e1fbc3b5859d02ca285c3c38aa515622ab40538a271392299c2928a09055e0a943308b09169a079471e8f0d161a3b244ed8f691a762c147288f3f0de612b41288145130a25ec2348331052e094c37b800701521df41e488670ce907de580877109a2027c2c841e588420bec30d41458de6289c52b84ad04a211a4198888f000e20ec3f08710815336d40058d8b0c421b0421585851d423a3413b84d1052e32c43ab813511ee350c3698adf0ada16e437080d10c162bc4515837f1d5a3b044c889410df63c442b38b2f15aa39647228a191b2635d46bf40a7961210842d2859d13b628245a6858d0b2e0adc1168229046e1cb437889c90cc2299c56e80e50816137c18687c10e5e2c3440d87270a4a2c1412980ed00f207941948abb07ca07d438c832f112e0ef40fb8145014e142c28680a88e5f09dc14b883513ad1cb611b8229056e2c242108b0514ae2c0426885910c551bc61878a7d09be1b464c288608c57291453e8851130a27da2c8cb0516020a44584852506360f9403c87c08a2b2af4457853886771454583431b961210845828b010ee225a44e8831b0522026416d833b11ba077228acacf0b4a295c4d18a3d11d216b428a835b161210845218a67061e18ac5358b0512da167c2ce8b4d1442282455284df130a08dc26d8ab1155a21844b3859112d11b3e0f781eb155d1a961ad88968be3145c2f843018e060c0434cc703079a0f444e7437b8aea0b8c1bd4677895e07a21d5c059075501a61ad83cf0e6201a415846679b26104a07cc0f915be19044ea88948c1f04d46a186410c06349c44a42599606349431b82588a7b13b455f8d270c6e183c692413f8a8e16e435e80d1027d14ae29e852a858704d416146439cea190a324ce750c9118ce73a86768c4f39cc32445e791121b3a2f0c8891cbd177643d86ce87b70f6c6c145cd87b63612005c3db001502fe05f8d828b7302fc6c24547817e002a06ac0d50bc114e606a85e689db03546c0440d881a177224bc40d0d4903e607c85dc866f06bc19b43b9946a0ee2240c6990a71115e3978b04889f2d64584838d02ba1f02220c951165505a60b4892c881f1d7424b4405861621a21f2ca690de10e861af8aa085ff113c528401185fe00421cdc361123505e60bc862686f30c3c276401386ea004a164c92507c9069616a82c882e705cc0d2436382ea0e8219bc84d0e4a) (q (ReplayFast.packedGroup 6 0x38f458181050d5e0c0c2dc80d10cf207cc69d87f708420d6c44980991962225455f8d930826177457489ef0ef205cc0bd85851d92148c79f8ea10a6e04f42c185750e7a04cc2cc8f691d1a3c342b686e10c1618e44a089911d823ab417a8071116209f42058727127e23f440e825d146504f61b28ae90fee224c4f787790d0218ec17188770d522714052816302ba27ac20a883d062600345628acb0b921bcc1988879144e22dc525825081330b8c291805905220262082cb0d16021dc404f835b0842287c02c84db05c6148c5748365020a1dcc2408a0d067229641868047140d0416580829100b2040a05ac7730405026611685f702c60ee202ecac30e5100b61b9837711d9003e3fb8ae900b6003c00a88770d5e27bc340805d1606065c5858b090842129c29181b9016a01bc567802d1346283c0ff856115622c34330862d020a2c0c13e840b0131041631a881303021c6a05ac00f0fee2ba400a89ef020a161475086af1a76002c02e83030b9a1af40688e3d0cf2349c05a8c9d08462c0c0f98d8b157e364c34785dd1612016c585872d027a3a342b686e11ca228ac17184210a460ce41ad8621032e189479f8b0d1e1a14dc0cc85830aea1d5c7b48ec90c1618e44a089911d823ab4289837f00e223dc50f88b083730a2c590419986b60b8c2108b03136a1f1424485f7006e09140de41819076029425087070d2102d60078b0b0fee2ba400a89ef06b62c241718523032e017458186af00b609f4326840b0e5a04f458680b510360df404485c7089e1ca425b413d90ee1fdc574801503b627bc3bc8b0b156e235409e88870eda1cc2082c05b020a2c2a09ecab715d216744434139860a1a62090cb030e3206f2082cb090a46093205ac37d08160d6c58183cf0a8607ac0a589cd0c4a05dc2c9813d0a0e148405a409996060df440d8727112e1c0c0a586251012149a007c05b0fee2ba4585800f0ed2005439188e514ae1202007c00f12fa2c045858425143e0264581805b0fee2ba400a8877052205ec06988710f2e239405286310a4a1eec397812b118617dc51189ea81332c345858b0101a6003c4be8425143e1dcc581818100b602641488b008133042c2c986b70e0e07ac38185c714220b6416582f70af615a42518139139e157c2aa400f801e2c2c4d18ae90dca00b62ce86c2801f016c3fb8ae9001e1da400a87231616239452b8480801f2c0402d8b03001e2c2c21280d30f2e099458681790fd9003e58687f7160600540bd8b011616109443b8ae906b6287c0168b0116161094007835b143e1fdc581817b00b62ba4069877305220dbc2c986b703d61c0c50881cb0af615a42f1402d90e20a4447284f7091e1cf429287bb11b5003e581817b001e04143fb8ab70fe616d4581868b002a2c0457488771616034c212805b113a00b438181b914b21bd404c8b0300b600b408287f7156e1fcc2da8b01084a034c44e87030ee60a442c9409990e2239451e400f8fee00545808ae910ee2c2c0ed800f0fee2adc3f9801516022ba443b80d3084a076c581805b0ee6026434288e507d61f1c1b9848512750266325887716021fdc2f885b70c6a0a442b1809907d5003e4388685001e0faa04cc09902410086011802101e906360c6819913c108460e381c913c1073e00c801b01e9072e1ad847c805b2c0405e87f7156e04143f985b5091a08443cc802d039e072c3e4448d9602109405e809f0c0a12340e7882a88fb0f1451682c087e338f43ec860d0c91075e37b86d903ad0ec61d8856686f7258447b400f96120dec00741fd908a0fc20edc1fd03b621c21a7cad508fa24441a787e504e91cc61d08b0c8e5f016c29287bb04591cb65608b088d871b0c58646f5894e2c22361c3a102762c2235dce5905d918b637a86bb0d861fa45738a670c591ab621086ac8e571b7440046ad86160fda250c05b02c61ecc0f1403189422c2a006c421056e0aac00687c10c9a00c431f85ff09c61ab2388c47d1d2902a66a180a88def2b5c39c46f18f2a2462368ca5b0b951aae15c87c08d1f18842094403895e12ac11641018616100a066cb0108521f04066810085db2b54324410180c20402061c0c305d917ee56a83b7122217ea08bcb09085209a42d0858d0b2e18c42928117090d19d6414865e8c8f0c5403d44e189c219c2320c6d90ea518ae48e851285eb391417a461b957e2a7c2764329895612bc194460f8fca2afa2adc0f711990486586855b0b261adc0f589f281df1604077411f9602171c090811e80df01bc3234015912600522fdc4d904e90056585805b052e2c0421286050f6e17ec00a88dc8c031a3c278444d960210940518742823b113454241039602109430285fb002a0842007cb09001d01be574806f1119003e506800f0f8102665808099023a040a17ac5e105e90f7e1ef82aa8bf72c242278ae08bef2c140bd87070b2517c6052879689e726c452784f31475111e52c84ff0ba10b5669c8b050636111c16a45918636145a29dc5d300de2aa228bcd39160a32c464e88cb088e0f92289c37f1182190a286c5fb03b10dae1b58b0a8a1712241ad83c089f7100420485e31632144c24344f581a235dc3f344db932625a2264cb0314ae17da262cb01052227b211dc6ab04762572256c7050c8a1aaa246cb01084a123202fc2f900be26e427744739c8e) (ReplayFast.packedGroup 6 0x7d4203848887ff0ffc121445f8f82220a22ccf3f0bdd107e447889f1635087651b87d8822b2c0405d841f022a25a20f5c21d03d507460e681d10961113652b86528777182c1dd412182422c0a039c2b100a201ca21cc5230c4910563818503056110362c283698dc61cfc2138368866f07fc19b44038dc61cfc189437b86f60b7a1ffc8af162d0fce07c88af04990bfe78882c304f2212c0ff82fe85a3290416843bb8f260da21d5c1c907550ede29a81c9082d0eae20b837b8a6a0a2429b418186fe144c108818086d31bb44c881ff14820cde16f82d19e6e0b42196c6e1064b1e4c189c60b13220c163768a4103fe3cdc17fc41705a317bc0e442c388721be214cc4391e510a264a086f884f3250479442758a8e1b02005c00b0d81097635c86c084ab151c35e424580161af20ffcf690d4107ee7b486a283933da42a741ad930a16941fc4131835a04c20d1c24f0a5505ae2d5824482d3072419b40c381862c2a0adc0f90c3501a63568b0a8047008c034411982b62c1208bc16b02d1043e2c88b00820f145c58040d58a0a103205ec06701a902363158b0880cf090c276401d961a003408787f715d202f42e780670032006c00e8b09020e2c0c13e881c80cf2c2c087800d017a271c2058ae90fee173c4d18b0d152e019c584808d13260a2c47e85a1147205543524107961608a44c988fc811b2c24585810f001a02f457487f70b9e268c5868b03132623f42d08299011902f60338b0d01de2c2204ec61d160501de1b4809c80cf043c57487f7001a2b4403b88930cba20e403381ff1346173c2d48491101a24ac17981fa80cf0034585810f00ee2b443fb865d112620e40338ad115d21fdc1b58289017a165446b877b101a2592033c84905a2058c4c5840b15d22c34584899307ea0974134826500ce01dc3638b0280cf0d94291840b0c9a05dc05781790556022458a88cd00ce0ac4165811908f226c449040bd95a22ba43fb836b0512165446b88130cb101de585800d021e262c2058ad115d21fdc5868b01017a01dc4d185cf0b522bec4ed892b05e62c24214805911fa28bc083822915fe2c0c148811680ef2c345858b01001a043c4c5840b06b6206c30484250fa601dc584805904ea2c0402c8425017a2ba4586800d05320a443cb89b10346095213acb0304ca124c0bc87c084ab0ecc128c52309c1075e56b81d682430b2c090410f961224345854107960202f4087808b020e019c466424d85862b7a0fdc68903f509160f1848702c60a5c41a4227869e3a520f5c2270c9d078610a844508b1076e6c586210ccd072e04480f2838b2c2c2d089930d59003600681c516122c2c4c9830b08420d6c27841c5801a168458541b9813e0eaa0d7cd751afd066e1a582b08333082421a41818c1e22fa08dcea1023504f60f7813c82db171c25e407386a201ca09ec6990ba90486233845f12ed046e34f81031d59041675085850dc1040e0cd864881c7362c1db8ad50bf609d40d7837a818710944d24099855a03da026c04d0b250036586809916062ba45858b09001a030c4d18299011b0d6c210808c818703bc586409982f62c2c584800d0fee2ba404c885701850266006828b16162c24593809881872c0402c844c8133108429182e30e5501de5148b0a801b003403b8b0d001a1da458487f715d22c0402c843116160d94249899313e2237452b848111ca1c8c30b87ec811b08a430040778ed21fdc574889313dd01be21084de80bf05cc4ee400f888a1ac2006cb0d1a4e0bf40078cb101f216e406886211b16151c3608b0303e62c043578d3b112a2afc6c98413086e1fdc0068ae911962c244c98b0b00de16144d18acf14ba3a3479f8ea113b20264028805f00ee2c2404c8057001a2b3c57489a30fee2764585811d0b3a0c9423a40779ed201dc7868ec903ca38f42ee856d0dc2182c0468c9d116201c417a8e451d5a3b044c889410df63c442b388250fb235d42d3408d960605ec13e840b0e4e23f444b87190242165c2c689cd14de038c0748505011a0ab42ad405f9612026402880570fee00340078b011126213c3408b0302f6264c585842115d2268c5678a5d048a097412a81c503a6040c0de82ff023a17fc15580c307fe13c40db86b300be0c3c2e4896b000a0aa404a8a590e2502660078b010d5e003458180990206100c04c81031612003c58086af16062c2c2fb89b482072ba40078b01001a01dc7648f0d00de16147508e8d1a4e0bf465880f90b7203443108d8b0a8e1b0458181f30d5e34ec44a8abf1b26104c21b8b091326079471e85dd0ada1b843058f6911963cfc12e88fd193a22c403882f51c8a3ab4760899112821bec7888567104a1f646ba85a6813300345678ae913461fdc4ec800f16021abc4498b0302f62c244c98b0b084229742ce858b09e20fe418680990b3a095423a40998d96046c13c827b09f605b42b283bb11461bfc04a83f302c60cb2007cb0913262c2c210800d0fee2ba402c800f10ae07843cb400f96122c0c585842115d21fdc00689a3159e297400788930131003e5818b0916160a4402c8102801b21dc5818b09001e2ba429182e316160d6c08289b111ca2c3405a8365132605ec0b98315001a05e40ae825504ca271425b8a6f07ea15ec0f685be820b2c343108d8b1a4e0bf42a386c1001e2c24585899303ca))))) (q (q (q (ReplayFast.packedGroup 6 0xa4445380590b1a1f3c4e7808b8a0a0b1a00fc24f16122c2c06484210c2500665868121003e022c00c8a55161504865868121161506be2918293050615fc3c1857282432c24008827d019204841ad842106ca193420582e30a46160c43589c5078a05740ab82ab0562022401e8051064603ca090c0c916121084309858d09be0044205835b03ee062432682ef0a461fbc0bd831d13621ca44ec81af01120d7439380510642233409086a501aa0f1c1e18a5702ee15fc2e88456835f2c2429182e302820bbc008840b08420d6c0fb81890c9a03243f7827d02f627643938703037e06bc3528729007a011c0e54323808e050218ec523105606ba0dfc14b087220242e841af85c606bc0df832100a2233a182cb01052201920dfcb0d06ca1934205852304fa05ec0a0830503de00f41a88355008e25e404482ab02ba051c25b81e9037e1304283857e860b2c342e382b10aaa12dc093848302ba25f41ef43039e7e010a177cb09049e2c2c064840b06b60fd2026c1ef052201320fdca57147a28243b383ba81f3349c18180f919660674164831483bb349c18180f91966074615181a7833a0c52021cea10b0a010a0d2cad10a02282207ac4630d4902ee78f8b0d1e1a14dc182406f956e1fbc567853a802300445818b09006f2c2c1ad8b0b0192102c11483f480232c340788011156e00dc21f8b0901ea26c458187ef11da14ec49289230b0627140b1878f0916289a008cb0b00220c3c01b8445088611740378b0880232c240778e51006e1114221845d087e2c2407a89b11a4a2c0c3f78011006e03d458180f103f5004617184210022069c71e8a571e1a174444d840b090e0d6c04488cd078a082469d83c3078e10847508e8d0a463b2430984df01761634732895f063a0c842bf81dc80230d6c20584871612108417180371716110c222852301ea26c417d8011034a07441a3835d02ae04cc4e241fb93622b445868a09087e24ac494878e834f111429187290f82265a07ac24f16160324584840b06b60fd201bcb0d006e2c2a05dc5371e3e161417e86211b1609d400e8db508561b4c2b686e10c161bb40788b170b7203445788a2b06fe1e4c4c88a411e6e07ec16f81c908ca154c78888ef1d523a5456a8e591c8a22fc6ba8d7e810b2c0405d8471098900ee7888f370aa607ec23281c90b4500de581848f01ea00dc353803a806f12442c6859701e203d4584898b0fde148c41582e308422adc06484df061e0fbc01b8283010a2c0c2478a5701ea2c243f784910192108426f830f08be26bc25040858fe60bbc2da84bb13fe074c158878306a20ce201dc0f10452268c55b8a5713a62b3c2cf837711aa174c58985f507da2b94571875906620c8a01bc4910b4216342cb80f101ea2c2431e898b0fde148c41582e308422adc581848f14ae032401b845f135e12843f987a705de16d425d84a71596058c0ae80850cca131c09489070aee1cd4227833914c607f401d83750b8a069c2ed84f8894f148c171842105de12ec0ae8665089e0ce42c983750f8912865818493859a235222fc5a50b422c8c22f8a3c8923032458484210c25117e3b5876711a90fb652b857c859b295c49a893907d903d600e80c9006e2c0c58480f50c7a020c11482cd08bd0b4e2538b02835f148c41582e30842102c243802f0e5a171c1588a5500ae003c165808905a503d620584870922268c584852310563c3478f8bdb091e38f400e8db51a4a0bf46c5862104ea10ac202835b084207dc74680c9006e2c0c76483f509be165c2c68e51150e15b407a8763120e1e9425340f58816121c07a85230a6e00742028f3f0b0a3a3417e80f11b6a124c65880f90b7206bc06888bf15e2391417a84a0894f220404e44a19cb20b463718ad50c160b42248c48f1c7a00746da8d2505fa362c3108275085603c458484051e7e102c1ad842103ee121c2c28e8d1606295c06480371d920fd426f85a50b2e163411484910ba23c7c2928537105603d47288a870ada124c65880f90b7206bc06888bf15e2391417a8e590dc62b5425044938522016424944a38c42362c71e8d7f117e391417a86e3157a28dc3ec84a19d2a1cfc4c884610dda07fc16f81c90bde3cdc5208f0c89270d6c20581f515d6150c04487c0892316842d289c885a31bb474a81ff0e7e0b4216cc2d9119d123e58480c903c91236477837b9e220a6442585ef03920dea243c35b1035121604382b088fb0eac3da87b914921dc223cc29115d911d652b8a270ba10eee4958929144e1e3a196c37f06590eae3da8af2859b0854501424b9c8a041408d831283a30b3458641cd9e220a6442585ef07550216580847113d9010e37083ba806f2c2c0648037061e2c2421084de806f2c345818a57032e06542a08525031e064c585839501922c2421080e50086165c2c682290b4a097c125882b11360b8c4d787ef006e2adc0e882b7010a0c542fa875906b20ce402881cd10a507461718b0b0842063c0c9839511ba1f04073872d07f60b3c0e889810d8a1fca01bc2e3105610840c78193072a0324205836511ba1a4c04488cd14aa0eb402885b302520ce401b897880872c2c064818f0326010c58442d185be2644168437383920b7a021c043161503c6078859d161503c6584801d16162b1c06483730eda19f407883f4880f034458b85b883eb) (q (ReplayFast.packedGroup 6 0x12cc1a5856a89b328dc6ba851489ab0d9422044cf861a0c1c21082e30f52242a263c7ef0cae16ec2618a890f1a1a5a261cb0b056e0f82253c2f50576019c45f42119c7a39147288e591d42362c64e84970c4209d421585dd0bc20e8c3708cb104960c4c56a81230f2600841088d270fca129a1b0c36112e50a3e147855685a30dfc16844c184ba391435d804285531fbc32286ef0ca221143ab866d079621aa063c2a9018d0d6658185fd10ee25fc22a84d506b112f65818a5711021d3c22744b78d2a02841c48830847f2c0c421865d106e295c12d40c7847e031c15941158c8a0452227c5fd1102269c227448d82f21232204c40904fe16ba253cb011b16190c1f88e8d06320314693441d88aa196c20e44a1930a0482249c655108a2572248c761055d123e3f78acf163e213a026c17b00991236373829104e51146750858508a10d6658185fd06c6295c1ac82ae82472b541088c9d01c62b5401087d4800b048c26c80050829121e64e807305aa2afc6648cc712c21c142c4444d960617f44d3844c88e31b6c299423b8c8a211411d4469910217f43b18a5710c2130c31f8a27134d11960ce81d10a0224f45868811101a062445284cc88bf22043a584fd0ebe0aca22ec2f310590e86585859d161a0e8222bcb0500b20a442fb8930844b0894159444f85661914277444991321fbc31d82a303a20674402843b144e18c428088471082279c536893d08d21e54406881301821c243bf443f96060d8c52b8ac888730d940bc885a885f1b2431a441f8c3e27ea0f7c5850e7d078e2c286e280a32c140f7805103c510461878a811611101658088cb196232746bf83f3021d0db66928b031c7a0db453c899b103e059a201cc9d196203ac28a43ef9d5203c2149c6e11e1a2c3429b89e105250fb629b80f087cf201c4958a9c87c30d9421087c110b60fda078cf0d01e22c32019c03303790f7e580842501a60a443b882e300ca25a41d9811f0b650f5e58080cb07a31f0429182e313a10f36224885b00d109462c18250817b349464e88cb017a2c0c50c86c71b6907e615787fd0e7624620abc15703f10efe2fe875a86fb0d2c4e7437796122c043f6877086eb0c2c2d083f680af2c242918057061a0e32135ce3d1ca22c2475a8eb707ae0f844b7826a86b3239c267431196161f0421083f701b20c421aacb0b06b6245a0fcc1f903bd06e63e086ea81972c0414880cb0371033e067805486a302fc12a40f99992331c26c870d01f10d2629289c30fb50d1e15b898e867b040c021433b96160c2c19b42398f3608e219bc0d308520fda192c53f0da22c6a191c42905c620ba18eca690a360bfe513890685df200c402409d8ec621fc3e6809c839732740e542d99a722c1464e8b031a4e108c0df41c1993a2c0465881c082bb1b8c477860b02b903ae64e80ea858f0b8c50f835915de233a15dccc9198e258438288f685270dfc1924283960a1d8c4838a2714ea1cec3c0867284d7082447b82ba84bb0cd41d18349117109461648a7684832c2c21083f7061e15ba0e9c19d0b0e0aba0dfcabd10ea06fa0e5cb011962232c294415d9e2205720e3cb01051a034c481403b961a3c3429b803a837f32740df8abc8383232c1ee41bf8f5a14e421781c709b1057614c82c3066d0486585835b01850456377863481f31c3c12040f18dc623bc30582fe81cb161420140859c8a3cfc7868b0d0f0e3a84082811b1d921614754860b13221232039c497067500de16c82b0803b2b4401b401995a227d2008cb09003a0064145801104fa05ec58580c90cfe102c3268215042e11b43e0842107f5014e1748a52806f247c5514019961a2c2c07880191346014c0378b09080a1fbc56789db154a1584393801108161c6440d8a090192108453e827d02f600dc47e84df103a052c4e6880909ca143c29281770bca275c424890080a72c241278b0b01921084309401f9cca399c0c682110dd2245420f871c80332c3458480f10032262c04289c502ae05741718523003a004413e8b0b0c9a10841ca89ff076a007c4d8869d04a216d42d9803d097e01cc02984110afe09ac1f3802e80a72c2c06483f507f616342cb87c10252014c4bc401f961203c400c898b010a27140ae8011161619341ca801d05c610841da89ff077e06240ab801f156e09f40bd88ed124a248c072872900c20cf433f858d0382074c07c881d07a20f34045857e81cb00640788ab7003e23b4042898b16122c2c21082e3138a0574008864d072a27fc06480e502ae058c29187ef04fa05ec12888b30916045207cca5707c61202042c537003e03c400c898b1d422adc58485231e3e1fbc3108d8b003a00440f98db50ad215ec4fe87f3136226bc4be88d51e1a2c2c764882b019210840c480e51e7e38f4042812107ae35d412e842b0926349c07c82fd1afe16e421688bf15e2179c72285e107461b8430586ed03fe0b7c0e485ef1e6e29044c8879307e228dc50f8abd196222540ce8d3a812b0d941e482ab012a26da090c01d00222c240788019131615a42bd801f0fde160c5858523156e27f44d8882b010a1fcc4be80c901ca10844d788d505c609f40bd88fd059a137c2c6837d103a12243d788cf136e12dc1a58321014a27ac4e7889902d504564928a2711aa0df40288a570bea05041ac8758810b03245808115010a) (ReplayFast.packedGroup 6 0x3c7c0aa8d27081e0c720aacb0d003e2c2c1d087ef00ae3c7c0bd8237160214cc05281891e7e05e42618db51c7a327424b88cb19620fcc2dc82550856034457885dd05c618846c5819d0f7a10847868ec905d6019c45f8e450bc20e8c082860b012a1f6451b8d75037d026e04d816c812b1d0429b87ef1d423c347648b0b0236264414481ff082e07242f78f3704f23c445098ab713a625f449188d50d220ed4174865f094a12542bd814d09d2102428280f680af2c3400f83a11616062479f81790a6e36d471e8c9d092e05ec11b8b01119632c41f985b904aa10ac0688af10bba0b8c0cf84211d423c3476481551a4e031472880571d1a28ac23680950b0a0aa42b688f706590556586801f07422c2c0c48f3f02f608dc58085371b6a38f464e8497119632c41f985b904aa10ac0688af10bba18846c58f0d1d920bac03388bf1c8a17841d1824b0fb228dc6ba81be827b3cfc64e84970b72034457880eb157e22fc2c28210810f103c23a401f803e2c22013c41f06f5007e58580270b420e84127813d032a2c2c0138b05161a05ec00f828b0cfe2c14585827b051605540bd85970b1a0584291885900a229bc0f881a10352135404385c705620b5c16583d908f60bdc2ae834b06cd007e5828b0b004e165c5a6858d0742093c09e8b0d0fde2b4400c8921142e064c7468aad15a235d47648f0d1b6a38f464e8497160a34ec1ff85b904aa10ac0688af10bba15b46bf88bf05ea078c3058e4511960e843f786211b162c2c2d0863b1e7e2d341278b0d0a6e063c51b87151d2a07bc20689911e3e0a2400f81ff05be07242f78f3704f23c4420f8e5114f1064e580830511f210a40c9419596060d8c1dd8ad11411064e582896916020164148817b0a46164c08f8963034206a41d3418f960a07cc0bd8d3b193a100c55e829111f2016421185930356349a013cb09004e04962358b0c804f2c241d0813d15a21fbc31d8b0503c22c0c1b188810bfa295c0c78b010546197451381931e7e04940ca823f10e6217c5048aad118e0b4c25e8ae5102225ec4dd8837004e2aca0c9cb0b08420e843f7813d00320d6c0f08363031e2c041518a271606295c4408d3b160a3c34586853706ca09b478f848f04361a0c06c80d710b60454394852d029a231c3b583e30a0219bc4428873059e0acc2b085f8831f2c0c52b85fd11020e8409e8ad1160a2c2c0698717046e10a443781fb032e064c0c7829b08da06b427089a70e9e25a425682b284db327469284231b6a38f424b83ff0b72095421580d115e21774746856d0c42362c76483a1054a2c0465888cb0a7a22fc72282f501ca3a5426c87d883c32c145858b0d03c23cfc185874908960f320f0cdb5193a125c5828d3b07fe16e40688af11c7a0e843f7813d00323a34585817b046e2c0446580eb196214f445f82f51c8a197412a842b0bba15b456886211b163b2458685370a4610e4136846f13760a1c3aa89eb1aea21244f080510a2a05dc51b85190e2a3a540f7899101e2187c7288a78827b2c24582830116160fbc2cb858d161a03bc1148b03160a0a2c0aa817b084205840f0858110b229bc1ca87b102790c065848b0b07de168479f8597169a16341d0824f160a3c34586842107ae0fbc5828f0d161a0e8464e81f306322c140f98db51c7a125c69d83ff0b72095421580d115e217743f786211b162c2c2d08f3f049e3a847648d751afe22fc72285e107460c04746858505ea1e4c27689910452349c2118abd146e13da1ebcb03000e3c7c29184fb098a0c1408f800f07ad13ee29b8db51c7a327424b8b051a760ffc2dc82550856034457885dd1d920314746856d00860bd445f8d751afd0c6618c8b0086032c1402c829106b605ec2cb858d1152160c2c987b106010c664658db51c7a327424b8b051a760ffc2dc82550856034457885dd1b162c2c2d08f3f049e3a847648cb101d614f445f8e450bc20e8c2728e8d0b0a0bd43c9899109da08a4693831909ef1c5474a8ea902ba14da276cf1f0a6e010a272c7ef1b162c2c2d08f3f049e3b246da80c502ca349c78f83190a6e0fc402143ef96120fbc586846a89c32c0c440829b10de06dc25e446b960a0a2c58581610a4612dc2f48445031e25340b643ef82022c221d8ce9507dd04065828b0b161a0e8421083b1160a2c2c586846b1e7e13fc080844b079911ae6da8b05161605ec11b83a11e1a3b245868d7503990ec65818363054a2c0410e8f3f06161474018835b079a21b4430844b0c7e0514513845f091e003c235852c854b2c0c4408b0b01a60d6c269823706aa06dc0cb818f05361f0425e80ca843b34945818db51c7a327424b8b051a760ffc2dc82550856034457885dd0c42362c5808cb1119603140338e8d117e15b417a8e451d921614750879313222c044658d3b160a36d429b80f11d5235d474a84030439086e5818a570bfa2204585886f07ea06dc25e8905014e2634227876b0c7e086c0f582a5102e274a0e6cc9d092e2c1469d83ff0b72034457881f301d62afc45f8e3d04aa10ac2ee8e450bc20e8c082860b1602232c65886211b16100c51b8715023626440e688cb0c42362c7508e3d193a284c1d880c51a4e205225bcb0b06ca216c1ad842105c60f8425b83f489b72c14145815502c20d9442c88c5088207c404382b10b8e0b5c16583d905ee))) (q (ReplayFast.packedGroup 6 0x327424b80730b7203445788e3d1b16188413a842b0bba2c2c2d08f3f049e3b2407e8b0b06ca0d6c17187ef0842093c55b88a9013a27f443582b511d22b0c1c8838f0e52111c45640fd9d1a15b427682f5117e0b5415d80d881f3048c74a40d99b6a125c2dc80d115e238f41bf8e5114550276585835b0fde10841278ab711520b844fe886b05722b0c1c58570810b007c58580090b4206746da8e3d1b16327424b862104ea10ac1d087ef049e3c345868cb1010a007c44c8b0b0012168417187ef0b1a093c586817b013a29a428d853311a22bdc052884911ce26dc3548177088e148c38383c7078612bc24481af015d02764658c9d07e636d404e88bf1aea35fa04ec3a1161a3c340048db51c7a362c64e84970c4209d421588cb07e616e40688af10bba2c2c2d08f3f049e3b2472285e1074613b417a83f11d1a28dc0628d271aea14e2042cd3900e6043c2dc88bf085a391457885e10bba09740098a5300de1dbc74680319aea04f474a808480273b2471e8db51b16327424b862104ea10ac2ee8e450bc2097444c8b0b0b420b8c3f784211e7e093c1ad84ed05520bd47468ab709ca27f43d8858880132c2406c8b031102004c00f83630ec60e04004833b16020a8c51380310979002606c8b03003e0e843b1801314ae00245858b0d013a2c040698429066e21bc1bc890714d2036e580842905c616040e380a302b2142a04ecb030ec60b4c3e8888107020d8c04e82a3033a289c23a8501097a2b944bd861510e5030653480c081b32c340048adb096d03062a582fe8013004c00f80c116162c340c4800881832c0c20785fd0fde2b442498b0b0c761d8c52b82d30ca61f4400c833b1602226421d80c108ca2b943ca401996061d8c16987d10c761fbc568849300321fbc5688493160617f452b86530ec6027431d8881113210ec22480c1108e2b9419240199602034c214886f089a241c4bd8a6d0f3e1e6c3784009803e0e8417187ef002600642c28b0b08423cfc31d8ad1033e1d3458684091b6a38f46c58c9d092e188413a842b1d1a3c34764853706ca03645808cb301a6048424682731aea100469c8073050a0a5405f8d7f0fce22fc5788e4505ea177409e856d1d2a03940f78f1f132214bc534874101e202944ac895b0482187c00489e51a4e03e41ee8d4d1a9e27044cd821314be142a06ccb0d0a6e0e843f78ad109261d344f08db51c7a362c64e84970c4209d421580191d1a1d1478f8d75017e034457885dd0ada3944515837f01ca3a5456a8e591c8a22fc6bf8405091a01ca009c01f161a004c06c8b0306c6036c585835b0bfa22042c088f5096e2c04222815f0fb6241c5138411163903666da8e3d193a125c00f801304b216e412a842b01a22bc42ee8ea10742035e585835b1606103c44084210ec60e0406c830b006206441fe8b0101ae029a06ccb030ec60b4c2fe888107022c2c1ad82e3081e10847648e3d1ca228ac06c8f3f0b0a031444c831d1d1a0aa478f856d0525036658080d30942134c12080b30899035e56c84bc81671e7c11c4013961a004c02bcadb096d004e58584210026061c0c183950166004c0c1801f0eee2c341d08b0b03123cfc171819f0fde015c21088cb033a130c06b8f1f0a6629a418b80a505061b5c6938d7501fd035e1d08b0d0026060c00f8b0b030e0e5402b8421013609cc27883f90f82035c07e894307121a4206bcb0b161a0e840c48f3f0a6e36d471e8c9d092e015c03985b904aa10ac0688af10bba18846c58f0d1d9232c408388bf1c8a17841d1824b1aea04f2059cb0101a6268448b87c11286027c1c48690812b22042fe83bf13be08ec112401387422c3400f8b0b03123cfc29b8db51c7a327424b805700e616e412a842b01a22bc42ee819f0fde18846c584211d423c34764815507422c3400f8b0b03123cfc171819f0fde015c21088cb033a035c78f851b0a6629a405282831a4e004c0698d7501fd004e1d0801f01ae3c7c28d8b0d1616062402b87ef0a6602940ce8f3f05c610844dc80b31aea025436686bf0c6a0be400986a901b20f820aacb011966034c6ba8d7f117e39142f083a3020a182c09e811b0496264478f82890a6207fc0528417039217bc79b82791e22284c55b89d312fa1a441c583f8827b32743ec8a370a520aec39040ff9b6a38f464e849700e616e412a842b01a22bc42ee8107117e39142f083a3196214dc3108d8b1a723a8476480950396083451b83dd0e2a0fc474b811b1d5226442c280f081b312bc34b40959d923c346da8c9d092e01cc2dc80d115e235fc45f8e3d04aa10ac2ee8e450bc20e8c082860b0c42362c0e58a370e2a025206bcb0d003e0e8458581891e7e067c02b8d390842327404d827304de02cc06b827f084603ac69380fd052a03fc2fe876314ae06c40d5840f0902131c19b84a102422c3c28f83790b7e0d5a06bcb0d0a6e36d471e8c9d092e01cc2dc82550856034457885dd0c42362c00f8f0d1d922c2c1d0827304de02cc13f8d751afe22fc72285e10746092c3ec8a3703962af407e82951a9a353c1098b0e81372c2c0c48f3f0a6e36d464e849700e616e40688af11a723c3476480d3020e04f445f89c113360f4c108405796162c340bd80570516280c06c80d70842148c0bc816111c21ca4057809a80af2c2c0bd82371602007c586818900ae) (q (ReplayFast.packedGroup 6 0x2884185890681bb1fbc0ce83150b76195c5468832817322fc15d82d481231fbc7328e670dd2278448a8701048e08ea045cdb5003e00c46598b0d001226c41d089a300a234e46938c9d0846121c45f8e3d1c8a125c03985b901a22bc42f08ec91e1a3c7c29b8b0b03123cfc5ed8d8b0c4209d421585dd0746041430586ed03fe0b7c0e485ef1e6e29044c8811b1aea04f2028cb0b1602034c17184210a4605ec0bc8305098a016447c80cb06b620ac34e82370f82037c13f859707f60d0c09b8047139e2c6404582b080632c2c1d0800913462c340c48f3f1b6a38f46c58c9d092e188413a842b0fde10847868bdb003e3b240ce8899062a0adc31f82c90b76195c7468a8d10660d940b189510d2e216c3e082ab09c6218405c85b901a22bc42ee856d09da0bd445f8d751afd007e584803116162c1400f8009161a268c4d880510b1a165c1ef4051960a2c34585801f006200244d885231602034c02c8771014a0c1456882a5160a05ec026805111f1016e0d483088063007c5828009161a2c2c4d18523135a26bc4d882a3062a289c2f980310b1a165c048828b02c22c9402d8b050a4605ec36e873703da136a02dcb031102295c1f185d90b96016c500836502ae077c46e82010909024658580310b423cfc1d08b0d160a002400f82a3062a26bc51389ad0bae268c29b8f1f1e1a2f6c6da8e3d193a125c69d83ff0b7209542158ec901a2262c5788e8d0bba15b406e8009161a2c14585801f06ca19745688031169a0a8c18a82b50a4626c40bd8179055611b407e8059025623e4048805081fb0e845868b051616002400f89a3131636d471e8c9d092e34ec1ff85b904aa10ac0688af10bba3a342b686211b1600c42d08f3f169a232c29b8f1f1e1a2f6c7648cb101d614f445f8e4505ea103474a8715146e35d40c740dd960622041f18e51022a21742f68a2b13c216c41688e591c8a22fc6ba8d7e80a305ac0d485c7061100c60928b0d160a2c2c004801f05460c5415a89ad13620d940188db51c7a327424b8b051a760ffc2dc82550856034457885dd07422c34585801f13163a342b6800913460d9432e8ad10fde148c29b8f1f17b63b240c4817b03e610e42468f3f08de03ac21d89eb1aea212402884a302ee1462018cb0314ae0f8c463814d0a5a216c236842109c1007e5828009161a2c2c4d185231362108431e82e31056040434e858d169a165c00f8b0b00120e845868b05134626c431e81010b423cfc78f8f0d17b600c44658db51c7a327424b8b051a760ffc2dc825508560e840048b0d1616268c4d8863d01a22bc42ee81010b423cfc5a686211b163c345ed8ec91aea35fc0c788bf146e39143ec85e10746040c276403189f62c0a00fcb0112d20c14065805906b6047c00787c114420d0c09b804705620af41a688dd16320374268400996122c2c00485a10742093c00f803101260e845868f0d003e00241278b0b0b4200c407e80fe8127294c3b787750125041e195803681ff01b45858ad1141224a44958af70a4a036a07ec3a1003e00241278031033a03e63f78ad10cba22640d289210ede1cec3f58811107d01b631d8f3f1d922c2c6da8e3d193a125c6c586210fde2b444c5827512422824746853708562ab4494892b00a6021c1748af71e3e2c0c693844914da298c23e824319661e147288d390b720bac24380d1117e2bc472282f50bba28ac1d18e5901f21032018cb0b001216845a6824f003e2c34210803100da00c458580090b42093c00f8b0d013a294c5278b0b06b610845a6858d05c62b6c2c089b506ca133c20d83c7144a00945108aaf07060e144de8505051e0d9a036cb0306c622042fe80070ec6295c23a86310ba227a431f82e30b020d24187815902be138c277806c81b32b6c191409d86b610845a6858d05c62b6c2c089b506ca106c1e38a25061a061c0128aaf02b214441478622810b06742108ab7013a160406c87f913c6235445d8085136903662c082e30842168412782e1164605d40c2897d15ee21f43d883b50a4a02840ac890f068102762d0824f14a61dbc0ce8ab705c2235452387fb13c6160c0e988bb06b61f7c042c3cb10c900c658583a10012168479f824f003e3b245868db51c7a327424b8d8b0c421fbc13a842b01fe36d471e8d8b193a125c310827508560e843f78b0b00121684127801f161a00c46da8e3d1b16327424b862104ea10ac58580090b42007c1d082e30fde108431d8f3f049e3c347648b0d033a2264042809d010a007c44c83a10fde2c2c0048b4d049e23e434680d90a662b3c46886cd0d7e2a94409863481b336d471e8d8b193a125c310827508562c2c00480851aea02fc0688af10bba0d6c00f88990b420e8417184211e7e093c7868ec9161a05e450f82a911ee03643f7824f156e27f43f68a1481b33a342b684ed06fe3944515409d80e616e40688af10bba0d941ad8a1f055223dc04e8e8d0ada03642768a690a3614cc56788d108e22bdc3668aa5108e1fd4473880d1026198456e4031960232cc0188b0116161dc458581790fd900c669c80730b72034457885dd01fa08a4529806f1a4e1dbc3ba8e8d084615b424388bf1c8a178401840ff9606349412c83630c6e001c3b180870b723c7c169863102de034429b87a505c22bc42c28d391d1a1774211856d1aea128a07ecf0d1b6a) (ReplayFast.packedGroup 6 0x187c1f081c10572349c513844e81b721bc29b80f10c3e0704693844f031a139a00bce8d1c7a32747868b0d00763cfc58380db0a6e2c2c5828db5092e34ec1ff85b904aa10ac27a8af10bba15b475085850dc20d6c00b8d751afe22fc17a80691d920c4a06dcdb51e1a2c1c586803b1e7e35d476481cc81b30d9404e4017802e3c7a05ec069062500ee01d8b0d0012087c1108b690621029e52b8b07110217f4277863f08a501f605289b2807700ec58540699d4216143c9403b80762c3400485a100d201f410a83cc80fb1684185833716022c1c00487f115a2197444c8af312ba06244238841160617f44408a5709d61524407826710c2029c2198989130e260c510832506d6217a034c5a1161a00240348215079901a62d0807d0d0601a203ecb070b420c2c19b8b01160a00ec56882a300121fc405e8b0d0b420c2c004874900fa0f3205ecb0306c617f44408a57144e08fc54080c6807710841ad8b0d0616168419b83cd0cf621b458082b900762c1c0c48469160500ee7648f0d0b0a3a8474681c51b6a38f464e849700122c342d083cd1aea0d442158b07042a188405f8d8b0f962bc42ee856d0dc2182c18584210cf60d6c4368337160201f415c8cb1160a017c0a28749146e2c0c05e88611c8a0bd429b863f0fb21e4c5138a131322117c78882c3091e0a6401d40b9846608c459640a3852e0a1407b83b8813b2d9c42c87be811732745808cb1119614e202fcd3b160a2c0446584028087160411883b4801338f4583800900be0034582808b07422ba443b8b0b016a23947288c9d092e01cc2dc87730d0a10fc3578cb31a72021c6938423090e10b441187f7160222440698b0d161202740ed8a2b04aa19e42ee8d8b1b260b8c3188a6d14c614dc7868621084a3c7c764863b1e7e0d6c50f80a30a6e3c7c64e8ab7155a3a343c2856d008603f417a8021033201c2051caa503762b141a48a1511161e140b180a5041220f421a884100e22ad4260409d96020a3402a80d880bf2c241d0800901162c1c5868b0b0fee21dc574805f10461dcc3578891016a1a1434388e5034a24841d286310fd6204429280db03f101ee2fe8a5709161c7c3cd879080bf0e84004808b160e2c2c00acb050fee21dc574809d160210a402c80a3160a0274580805f15a21fdc574892107ce0e94179829113261e5c31880a50a4a08b40b1823d106e20d4408801502e6209c33a807a814723944d789ad02fa0abc1798173002a21c204ecae9105a0a8c3bc877b0c8d017e3fb8ae916060d8c3b48a570b5a264c475805f0e4624ac320405f8fee2ba458183630e46289c00a805e81172c24585809d08520c2c045409d874200245838b0b160202743578b04813b1a042d0830b001a1b1c0be8b0315d205fc1d2845c81172c2c2d080d307ed00260048b0680af23a42ec405191de09ac20f40319cb22aac072401f9d1a38f46c58c9d092e188413a842b048616e40688af10bba28ac2b680fd094e13b200bcb0500b20a44218817b023201341948a1080132c245868b0b001226c44d1801f002e07440188b0108520b8c2c081c7014612d428540319616002400f83a1002e0744580842901a62c344d185371e3e3c345ed8ec91b6a38f464e84971b1618843f78ad1131609d42498e8d08560dd479f80310012007c1d0801703a2262c71e8c9d1d1a1fbc5688493161a268c5ed89b100ae22042fe876314ae05a472889e11b6a362c24b862104ea10ac369856d16162c0421480d306ea3cfc29b8f1f1e1a3b242c2805100e616e40688af114560b4472c8e45117e35d46bf40578742005c4c58e8d1b6a38f46c58c9d092e188413a842b001207742dc80d115e217742b68d271616007c0e88b010852034c1ba8f3f13462c3465985371e3e3c345ed89b11d9216140288d390846121c45f8e4505ea0da474a8d75027900c6581825911021d8c2dc83810992394406889e10b621b4c578856d14560b4472c8e45117e35d46bf4017874200244d18f0d17b6007c4d88ec916162c346da8e3d193a125c171803101de005c2c084b51a7201cc79f85b904aa10ac04589a31616027402b408b96063494440863708460e0455f8e5102ce10b43698af114560cd407e8a71018a0c9a018cb0b08422c341d08009134614dc78f8f0d17b6007c7648db51c7a327424b8d8b0c4209d421580ff1b6a38f46c58c9d092e188413a842b074200244d18f0d17b626c47648b0b161a062479f80311966014403985b901a22bc42ee8e51145602e471e8c9d161a00244d883a1134600c40288b0b003e022c72888810ec617f452b816917b618ec764864b12fe19ac0488db5092e01cc2dc80d115e228ac6c5862104ea10ac2ee833503123cfc78684ed0c4e2b5472c8e45117e35d46bf40b99d1a15b427682f501720dfa07fcb031a4a096444085fd0c6e1d8c52b85b90702172c0688af10bba03fc5818881003e1d8c266814d14ae17f42e5800913622c2c3d0879d0a5a03741bb40ff9a72108c55f88bf1c8a17841d180df1602034c04a8e8d06ea0bd418140fd9d1a0dfc27640959c7a39142f085fd1102268c7868bdb0c763b24585864b12fe19ac04880950b423cfc7288e5915aa040c276409592fe192c58580d30fde0b8c210835b024221bc1c5886b0129037e5858421033a226406e83150f3618fc1ad80a703ee)))) (q (q (ReplayFast.packedGroup 6 0xfc44c8ec91e3e14dc1438f0d13c235d472880bf0da603442b68af114560dfc0728e9515aa396472288bf1afe090c0398d270756241a018c051002e2c1c01d80090fe22b442498db51c7a362c64e84970c4209d42158b0d1e7e3a34580803f113239447648f1f0a6e0a1c78689e10da635d42b680bf080a034445f81db1c8a0bd401840519b6a38f46c58c9d092e2c1c31082750856005c01d8ea101162c2c2c28ea11b6a38f46c58c9d092e2c1c310827508562c3401d8f3f1d1a00240288ec9066e35d405f80d115e217742b680b30b0a3a847468db51c7a362c64e8497160e188413a842b00a200246ba80bf01a22bc42ee856d0dc20d6c0618ec90076108400b8f3f0fe2226402f801700a235d4764835b01a6134c2508db5160e05ec14886fd0b0a3a847468e3d1b16327424b8b070c4209d421580bf01a22bc42ee856d0dc23c343058059113210841ad803b1e7e00243f882e30552148c02d8d27048635fc45f82f500d2264405d87410a660ee405287070cee0ed202fc0731afe22fc17a80691322118405d87410a660b8c05283b9076a0e1c1c284a500bd02ce659806500e635fc45f8e4505ea04f40348e9513223aa41f6408b960609642fe88810ec616e427a8b0b05a62bc41ad85dd01162c1c581876305a6037c06b408b9602128406984d3089a02cc4834067993a090c46483e480cb0c34069817b05220164065806504e2033403a807900c7148c0f480af0352281202fc49508fd016e2fe8a570ec6269c0a0816912e101461ad85851d4236d471e8d8b193a125c583862104ea10ac00b8b0d00763cfc7468b011d92014454081b7060e216c15c8d75017e101406888bf03b6391417a85dd00d215b44c886e108c202ec18e8d27011628dc3ec89cb0761014676480171602232c65885851d4236d471e8d8b193a125c583862104ea10ac586803b1e7e3a340288d270486232403385b909ea22fc0ed8e4505ea1774034856d1322272c0788ea91d2a1c5451b8d75037d014646585851d4238f46c58c9d092e2c1c310827508563cfc2fe888114ae18dc3b188611ca209340b486450c7e16e427a89e101822bc43698f1f145615b4786853706fe1b8405e40179616002400b8b0d01b1005e02d84a10076005c02f8ec9160e3a346da8e3d193a125c5828d3b07fe16e412a842b09ea2bc42ee856d0c42362c692842316062c3479f8b011962232c0ad8e51117e391417a8e5903c60d3c74a81ef132211846ba808b146e0db430f8b01119632c46928c9d00a23c347888299109614dc2f782c3076d016e00b805f160e2c2c5688e8d1b6a38f464e8497160a34ec1ff85b904aa10ac27a8af10bba15b45818a57110217f400487f100c6016421480d301b636d45828c9d092e34ec1ff85b909ea2bc471e8e8d00be2c2c00b8255085617742b68063066e0c1c004842901a621bc02c8291018e016a06dc25b0542282c2c740c7960e2c0c4408a570bfa031c48280090fe2218422786d503d6203c21d4063960e00ec5688c9d1a4a108c5818a57110217f41b18f3f1d1a00243f88e3d160232c4151886102b63b247868a270a3e394432288bf134e391417a85bd1cb2078c071860b1d2a07bc4c880bb091e113c05381eb054e205c3d3405f96162c1401d8b0d002e017c02c82911d1a36d471e8c9d092e34ec1ff85b904aa10ac27a8af10bba15b475085850dc22c0c52b8b07110217f47648d751afe22fc17a806913221184031825b05360a8414f8725031619a43ee859280c72c1401d801706b6034c19b83070012108402c829100b63cfc583821b0175017e79f8b070439016e06580cd11ba2bb200bcb050012005c5858215042e1f040bd8b6706b61084278885b05b608bc118823314e60f0200bcb0502f62c1c00487f1002e2b4402f829100b22c2c21480d300b6210c2918ae106e2058c36c891880b7017c58584a100c62c1400b805f1d9201641488e8d1b6a38f464e84971a760ffc2dc8255085613d457885dd0ada2c1c3108d8b1e1a07cc0bd803b1e7e2c2c19b80d3061e09c437e8d751afe22fc72282f503c6182c02d8b0700121fc42fe8a570356031c0f386d50aa1016e6938423157a28dc3ec8e9503de264405d8ae10b260d1424c805a80c72c1402f829102f60024069877100c226fc576405f9d1a36d471e8c9d092e2c1469d83ff0b72095421584f515e217742b68b070c42362c78681f3161a00ec79f8b01196203ac4658b0b0a7a3b2445f8e4505ea078c30580db00c635d402f8a370fb23a540f789910a6e0a240ff8417039217bc79b82791e22107c0e08d2711022c1c71e835b036e1a0c08a89e109cd036e6da8b05193a125c69d83ff0b7213d45788e3d1d1a2c1c58088cb01d632c429e88bf05ea39145868ec904aa10ac2ee856d0c42362c786803b1e7e123c29b8f1f01ca3a5438a8a371aea017a031cb0d160e2c047648e8d1b6a38f464e8497160a34ec1ff85b904aa10ac27a8af10bba15b446580eb196214f445f82f500763cfc72286211b1635d402f8a370fb23a540f78991161607cc2c2842101b6161400b8b0d160e2c047648e8d1b6a38f464e8497160a34ec1ff85b904aa10ac27a8af10bba15b446580eb196214f445f82f500763cfc72286211b1635d402f8a370fb23a540f7899105462c2c0f980090d06018c3a5853701e2) (q (ReplayFast.packedGroup 6 0x28ac1688e591c8a22fc6ba8d7e804336d471e8c9d092e007c03985b904aa10ac69c801500122da4127802700763cfc7468b07004200240228b0b06b6108405c40219606349452b86370ec6108c5868f0d1ca2298455f8b0b1d9210b41ad842105c62bc42ee8a2b0ada03f427680210086060201ac2e30b02085c10a825f04c216341ad84210bd213543e089b50d52106c01283c70456088c40085c70966052c01a8622808b007c69c8c9d004e00ec00a800916d2093c0228a530ec6349c2118b07159e3c345868b0b0b2e16344d187f1142e3b243b78e8d1b6a38f424b80730b72095421584f515e217742b686211b161614750825f0492094c79f853700ae2c344d182e3113214cc28d88d1014a289c42489b70d52111c1e183c9078e129424a84ab147e083c01985730131015e6598487117e391417a8069132205747548e951aea04f2022ce8d1b6a38f464e8497003e01cc2dc8255085613d457885dd0ada00540048b69049e00ec79f8b07161a3c3476484ed05ea22fc6ba8d7e803f00540048b69049e009c01d8b07008a013400f80ef161901364d18092808b002400f8b0b06b6108405c401f802a00245b4824f1b6a009c01d8f3f160e007c00a800916d2093c013803b160e0114585858d0b2e2c34786805100da26c44d183de808b0054004824f04be094c013803b160e1fc4022874114a6268c5678b0b0f560b8c52e88350842234458680a5109226dc1da852302ee122425780ae808b2c2c29180150012098401d8e8d0b1a165c1ad8421161a3c340228a1f00ae0d6c2108e8d0076005401382e3161a3c340228a1f00b200245b4824f1b6a3cfc5838e3d193a125c44c82a911ee3b24026856d09da019444c824f14ae1d8c3968481061e03743da890680cb349c12185b909ea2bc417a88bf1aea35fa02bc9f112d2047c00787ec803f2c0c692836314ae1d8c5868f0d1d92394453082d30f421e943ce89070c62289c06e86191966007a028c19d03a203e2026cd8b092e188413a842b1ca21b4a022cdb51c7a362c64e8497160e188413a842b00122da41278f3f160232c446583f30b7213d457885dd0ada01146588c9d1602232c1f98d751afd011645f82f51d9213b2013c015001209940138009009a005412f88fe80670114019404d96162c140138059002a00245b4824f04be0984129803b160e1fc42c685970852015c0138015160a0024127825f04c2094c586805100ca2bec02680150012094c12f802716d20144568824f0fe201944d189210cba01c2026c3050099015e58183630232148c23c8ae102c602cc05d8ad1054617ac36f8a2700ae022a05dc30512d2033435b8611056102ce5828523085207d41b083d081170c540fd404d960a016408c804d068a1552038cb0500b22c1c00487f10a462b841b889eb1026203436a842e80cb00540048b6900a22b44127803b0fe216342cb8b0d1d92009c2148b0500b2097c13082531b6a3cfc7468f1f02320134291847915c2164c29b83650a32058c0f6806515a22c140f98c9d092e34ec1ff85b904aa38f421584f515e217742b68b0700121fc4151865d0bd60dc436a86df0d9235d425184231a4e17f444080570d6a0c54409892080cb27c418280cd083201844b182ab021a0f6416b82f7056a25240d1813080a30054004858d0b2e2c34013842904be094c1ad803f960a016408c804d0a46115c50f82e30b2615a44b1837d119d009e5858009004e036458640279d1a327424b8b051a760ffc2dc82551c7a36d42158b01119632c4075853d085a2bc42ee856d002a00245b4824f00763cfc5838d8b117e391417a8027160634945858ec9000e2c347868e51002e39641134027961635d46da8c9d092e2c1469d83ff0b722c044658cb101d614f42168af11c7a3a3458388bf05ea39143108d8b080628dc3ec8e9503de00540f98255085617742b681e300122da4127803b1e7e3b24586899108c23c3400b82291a4e0f7401340179e3e14dc2064015802a0144004803f16150056028801700120054585899308522c341fb8365061a1efa00ac0150076005c57488231e3e2c1c3578cb30ee621dc79f8e8d00121fc471e8c9d092e362c310820304ea2c2c764868511ca2c3478680870c6214dc7288d271aea090c05f84f51afe19e40ed8d930bba28ac2b68065001a2b4423e406585b201c472282f51cb213b422d8ad10b0a124c02fc9e105a1014600b8015160e1abc580403f8eda0cda00ac017002a04ec0044015802e00ec5838b05001a005458540178012005c10f822116160f8458640318a9a15141af821f16161b2c3b6842110b6288407080e6802f002400b8215096e2c3200cc40908420d6c10a82170f822d9c1b284d50b0217a4171885b12a2009450a887d15720fa420d85c70456088c1e3814b0cc6081c57a4017960e18846da803b00a22c2c0188b0d002e0cdc0048d751b1600fc659801900ca034c7648c9d092e02fc0688af11c7a3a340398d7f117e0bd4722813d1d2a07bc4c88f3f04ea10ac2ee856d03c611843f884290176268c534824105b228dc6938d390b0a2b44249853701e2187c02f82bf0f5a075c1ee804f0642258401b405f9c7a27847288a78807f2c1c01d8051161600c421480d310de005c00487f115a2124c6da8e3d1b16327424b862104ea10ac5868f3f1d1a) (ReplayFast.packedGroup 6 0x341278015160e2adc00487f1003a2c2c006800904a600545838005160603145808013042a0062009c00d000a2c0c2fe8015160e0314004825304be168452b800700263944440838103b2170c58685371e1a3b2478f8f3f1d42327424b8d25048616e412a8e3d1b6a10ac12782e70c9619ac4bf84f515e217740488a2b066a1b8430586ed03fe0b7c0e485ef1e6e29044c887930c4e2b5472c8e45117e35d46bf401396022c1457687ed0ee10036006800500122c1c00a8b030e8e1a0c365400d800a2c1c00a8b03018a00343a38009042e08545b3868300261efc0dc8b0a801b38f464e8497000a349412185b904aa13d433c8015160e2adc58187470d0603146598b011102192c33585fd00120d644c58b0b161a295c6da8ea115e217740068b0108521fc44b483550e160c3c4ef8a4c801b2c1469c876302d2108c0ad88bf1c8a17841d1809501ad001600a800d160e1074002400d802a2c1c00284550012098c3658b0b04ca1fc40068b050d5e2c045748ab710ee02d434288e513fa0b8c1f58999005a2b0c355839e8027033c58040058012001400a8b0704322adc3f88013123e2b443d34013801200145838015002e004c58640198646034c02a40139616108410b82150f822d9c1ad80131442268c1c58a3505b61efc42d83f7010a0152009c035003100160048b07002a0014586898b043e2da44cf8b0b07c1001600280310011003e4a88024800b2c2c2108015160e2adc171801700121fc4586800513a605940078923124a0ba44be89a3160e00243f8819d0a66226446a80a511a229d41da86911016129424a8391071e0ea2007cb0101a6007a002cb071b6a38f46c58c9d092e188413a842b000a01cc2dc84f515e21774010800f193a01cc6ba8d7e801f22fc722825d160e004c6598b0d000a36d40c48021001e3b241278f1f1e1a3cfc29b86211b160cf46ba813c8043327424b80730b7213d45788e3d1ca228aa007c009002a2c340098b0101a6007a002c0131602034c00487f1160e00545868421156e0b8c0bd852301960a4402c835b060a1314002858d0b2e047c00780cd0686011c20a810d024e21ac3d388a9124a26c418a88550f1500160098b0101a60c141ad80590522148c0bd81f319663c7c00487f1160e005458681891e7e14dc55b82e31b6a38f46c58c9d092e188413a842b002e192c4bf86fd09a635d414e8629017e001402d80d1049a349c5788d7f0a72177445f8a371c8a1f642f083a31d92092c78640139e3e00243f88b07002a2c340c48421156e0b8c00b8db5193a125c0ce80c511320b2418a8d27048616e427a8af11e1a004c00a82c9002e067418a8f1f00121fc45838b0d03122adc0bd80210492093c17089fd0ede29d44e2814d038607544048480804305ec00487f1160e005400b84211e1a2264586818905c6192c010829101a601641aa835b07ea09c437e830d11e605341c58a1f06c20ee40b18062804336d471e8d8b193a125c583862104ea10ac00a80c51a4e090c2dc84f515e2177400b8ec91e7e2c3429b8cb100ce232445f8e450bc20e8c1258715146e35d40df40139a72108c010824f16460b844fe802d12460ae439d83b50f622bdc0fe80610b1214943e08abf071a22fc07d8012804300245838015002e2c3404d801f160e005458680171e1a36d471e8d8b193a125c31082750856031469382430b7213d457885dd1d92062479f85371962019c45f8e450bc20e8c1258d750279007e2108365066e0484186838b072e10041cc8361136a25441f080ed0af6177c03a8148802f005458380090fe22c1400b8219156e007c48f87a70b062b3404e852302c20b7425884431619007e00b8b0502f6148c2c088c50d9e2c2a00bcb0b0012005c3b6821f16d22c342ac811d10b5005e585801f0b4a00245838015002e2c34764898b1b6a3cfc0108f0d1aea0732010c2e308422c140bd829101a611e402c835b06aa268431782710b261f040a881f100c22b0c348857b0271007e0048b07002a2c344c58421160a05ec0f9802104a616342cb8f0d003e0d6c01f4021960a05ec0108015160e262c1718b050c9625fc00487f10522034c23c805906b6245c37e80cd0f8213bc56185f304a100867868ec9002e0054583898b161a36d479f8d750399007e18c8b06802f2c340c48b0a802b002400a8265004e005401d8f3f1d1a2c1c00487f11c7a327424b8db516d2093c00f8d3900e616e412a842b004201345868f0d1e3e14dc0218b0b00120054130801716d2093c5838021161a009c10b84d504a6014402a4043960634942fe888114ae18dc3b18169084607647288b0b1d922afc2d88365085a2bc42ee8a2b0ada011410a82170f7e1f040214045917e2b4472284931cb2017a021c015001200ec52b824f004e1d8c2d685fd160e22040b482b50042098412987f10842138c02a82a303a2029c03d8af8802f00540048b69160e093c01d80211e1a2c3401380511d923a346da8e3d193a125c00f80730b72095421584f515e217742b68cb3009a18846c58d391e7e16140218d270846121c45f8e4505ea005c74a8d750279010e00a800916d22c1c127803b0fe200847868b0d004e3b247468db51c7a327424b801f00e616e412a842b09ea2bc42ee856d15a2124c02685371e3e3cfc2fe888114ae1d8c0b48e5113c2))) (q (q (ReplayFast.packedGroup 6 0x13c0858577021202dc12b8253014a0aac45584ca8097012c2b483af076612a42a183d50112095c1298a650555012e56885110a4a2c3417185c7097223c4025855d0906044c4a984df09960ccc2bb404b8aaa28fc0a98a59068e0aaa004ca2b001100d61b282e3019216040418441096a243c4a8804b004a041a010cb0b00ca0044582824f08162c24210835b03ee2c3400a8b0304fa165c2c680c900422c0445087ef006a26c42228729088e2a5c044835d0736027c26f82c1119a119c129825f019a0c841e388df07aa03542bc403596160194584840b08420d6c586802115a200545818b011142206c1b2827d05c6165c2c680c90d3a00d41d783b30a8602244a882ab005a141408983d50212094c142804f02860d9c0cd8036805b2c3458182ab028e237c5034021961601940088b05049e102c584842106b607dc586801516060b8c064802113622e2c222844700322b4426f8af30f82058c04484b3075e2332010cb0b06b6102c032859d00222c141278b09161a206c00a8b03001e0bbc045401986ca102c581827d05c603242c080830882056448789510f12009407a400f86ca03242c080210106110403087c1001d005658580650b3a005455b802d04fa2c342d0824f00222c1452b8b0908420b8c2cb858d0192102c1ad81f7120e17443f780170a4a26c44d781e501361fcc04789b5097627fc33883930252166a00acb0d161601942ce85a100222c147288a571612108417185970b1a093c0648d391d1a102c1ad8585011a07dc6c589070ba218840058f0d0a4a26c434e80151d420064659804301a23b240f284df1c7a19e402b86d30c0e182c01d89910f260dfc03e8a2a80af01b45804019802a3a8452b8b0b00ca16841278011160a102c584842106b607dc2e889b10b3a3c3469c8b0d011a18846c5800b0fde206c2c28e8d1ca20b8c0648063113236d476481e509be38f421580950da6181c305803b13221e4c1bf8a2b15e203446ba83da802b295c58580650b42093c0088b0508162c24210835b03ee17442ce8f0d1a722c3404686211b16002c3f7881b1d1a14dc7288f1f01922b4424988f7002a32cc18d804301a2079471e86790da635d43b2801908262474004401986361d943108b05143200646da403596022c2c584842105c601942cb858d0192023c25884bb0ce2058c094804f00bd0056585806500222c1412785a11612295c205842106b607dc2e889af0ec616b400a402d961601942d0859d049e0044582802d010e26c458580650b3a16840088b051a4a0bf43018d390b9a024406880591966362c02b868f00a210dc4a78b01049e3c340498ea1161a394452b8b0908420b8c2cb858d0192102c1ad858503ee241c2e8852500ee1a7448e8ec903ca137c71e8821006a182c01d89910f2601b417640878026021a036ce6512be0d4c190806c80b301941278b0b00222c1452b85a116121084205835b00b207dc4d885d080b302440088b05113200b458580650b42093c3b18a570fde0b9c55b809300b22c2421082e30192102c1ad81e509be07dc1bc89070ba2298c53689af013213e43f9809b859a235204cc3310bb502460088b05161601942d0824f16122c34046ca570842102c1ad85e903ee241c2e8852513620242016c0931d42004469c8d2505fa180c02885cd161a2c2c03285a1049e2c142ce8a571ca22c242108e8d08160d6c2c2881b03ee241c2e88f0d0a4a26c40488d8b01a200b458580650b3a2c242d08011160a2c3452b824f081610841ad81f70ba226c440d89070a4a02443f78d391a4a0bf430185cd01a23c342c28e8d01263a8472882e30192053c44c8db5027e2bc44a786071d92079426f860b1c7a00ec51589910f2602541bf402d996600b402b843700ee253c046860700d2109c01d8ec91321025647b87e30b061d5a049cb0b00ca16744c58011160a01941278b0b0b3a168458685371e1a34e469282fd0c0601442e68a571ca22c242108f1f01923a34205835b103607dc48385d10a4a26c40488d8b0fde2b44249809301a200b447b8cb3086e015c4a78077123a002676481e5117a0022049ca570ba226bc3b185ad0029024621082e30b02020c34d88fb00c101ce1b28072811706740e881a480e72284039408584ae06f203ecaf1003236d203dc42708a200ea03bc62100ca093c0088b05143200646da4075961601942ce8ab7019205c43d3402d802234e465980430636349444a8b05160618dc0168065049e2bc400c8db480e701dc22040718c4601b614287ce80cf1f0c58c8511097e1372032cb0b16121084064861280c7053c57487d680773c7c29b803a80130dfc00440318156198a004c03115560022030c9570ce100260f7800880bf26a403e810a80b7226417840598a1a2c0a02bc31b1a722c145818d250c6e2254548404586fe011202aca37007d01462e682448087010c2e640098c16264401d4005961600140048b08807f11cc388403b94820a2401d803f06e500c62c28030808b01a44c84043863604d4054403f9e6e116201dcf3f03fd00d631986e0806318cc371402d957e10b2013c2c71611008610a8ada803f0f2408b401d849e285a00cc87711ca02d200bcab70fde007200ac2a30921004e4928ad2801b2c3428485c08013252c5a681e4800b2c24004800d16d20054583800506b2) (ReplayFast.packedGroup 6 0x3ca006c0750ba61e9c4d7893911aa067448480271601002e58580650b3a0044582824f0b42102c584842106b607dc5868009156e005458182e3001e149400f800f161601940088b05049e102c584842106b607dc5868009002a2c0c01089b10936111c005800d10f900860078525161601942ce8011160a093c2d08b09161a002455b80151606006400187ef002e0e3c4da89fd0fe626b4492819d15f1007e58088a100e6000c3f7801716de0e3c50f801f136a28fc3f98a59124a263a00cc5e90069003e58580650b3a093c584835b161a002455b801516060b8c0078b0111421fbc00b801913621e8c3944019961601942ce8011160a093c584842106b62c340078b010012005c50f85c70fde0d9400a8b0305c6165c2c680c90d3a13740b1805f09120ac401b84df07720d341908b28801f2c2c0328011160a093c2058b0908420d6c0fb8b0d00122adc00a8b0305c6003c4d884470fde14ec006886a801f2c2c032859d00222c141278b0906b6002455b87ef002e003c3d889fd0fe626bc0ce88d4801f00445828b0b161201942ce824f081610841ad81f7161a1fbc1718009156e005458185c7003212ec4d787f3033a2352006c391071e26f4244400b961601942ce898b00130054581827d16162c2421082e300ca165c2c680c908160d6c5868021001e002458088a1003e002c01e804f022200cc12b836e80172c2c032858d0b2e2c242ce8011160a093c205842106b607dc586800f001200b440d801516060b8c00c80111a720024659831b00a2010c0108b0916020cbc0688d8b1616188400a8d27112a2c0c00785251d4201942ce8b05049e1684205842106b607dc5868f0d0b0a3a344cd800d0b822a4471e8a59082601dc33c85410bce0bd43b9860700d236d4213803b1aea002c228402d960214441ad840b1036032415880370d4a0d2c195855d00e1007e24d805c80172af402a4009801e14940108b09161601940088b05049e1684205842106b607dc5868365002a2c0c13e85970b1a002401e803f0066254415b81a680132c2400785110a4a0084585835b081601940088b05049e10840fb8b0d10360054581827d05c6165c2c685c7001226c424d849f09e6111c43e88a30912007c0a5803080132c2c2058b0908420d6c586881b0b8e003c0648041002234e45858b09002a2c0c032859d160a093c2d0840b08420d6c0fb8b0d1036003c01a86211b16002c44c87ef0a4a0d9429b8f0d1d1a349c17e827d1e3e03244cd800d0b822c5c02c8e3d14b217344c7854101a20adc3bb8773086e36d42ee802d0972160c3ab88f71aea1d947288a190011010601b831f09bd00ce5818421006606f4489820b009226d421e85690c4500fe581803d081609f406484470c621ddc01988df005203cc0a38089128d00b6581808102a62c440de4019961a111c00c85c1091221aa00cc7ef161a111c2e080ac801f0084585806500222c1412785a108162c24210835b03ee2c3400a8b030192003c4d885d1008a004469c8b0b161200540328b05049e102c210835b03ee2c340078b031362111c00c86211b16002c69382fd005a27040e7840700ad00b658580651612093c2058b0d001e26c43f7802100962c2c584801500ca16740088b05049e1684205842106b607dc586800f160626c422380191a7218846c5800b0ba22e2c010881b1e1a16147468d2705fa09f4171899b02962c5c02c8789140a173404480d1119a10dc016809f075a32c444a899b1a72349c17e8b1715222c0c0a58ea104fa093c259807f010209a40d98d751b6a010455e8a19129e38f451b82f50c0e00fc034807a80971a9424481331369011658088a10e520d8404f839b078a00b41298a7e805b052c13e85970b1a032458a825f101208141038b0e801f0084585835b081601940088b0516121084586881b06ca0054581827d05c6165c2c680c90fde00b40088d3916162c2400a8b0300ca167458285a1081610841ad8b0d1036003c3108d8b00161fbc17180211e1a16147468d2705fa226402585830eae23dc2c48b170b9a034402d8059086e011202dcb0b16120054581806500222c14127840b08420d6c0fb8b0d1036003c44c87ef0096160c01085c709ba058c02d8835014a26dc24485c1088e067418a402d96022284030804f0222042c05b825704a60aac0168a650a0a058c051406196022284586835b0816206c171869d06ca09f421080c90b8e13740b1805f079e122404483b912a20aac14b889100f209da02fc16316022c3417185c102a6141408980a311b1016617e8b170b9a034457886af1b69015e0108b0b06b6102c032859d00222c142d08b0908422c3440d8f0d0b0a3a34171802f05f638f433c804515e21abc6da404580363a841278e51005e2a1c17d86071d9238f43058a2b008a00ea025cb0b161200545818065081610841ad8b0d1036003c010827d05c6165c2c6808f097621f427c8671097e04a407b8913109200f404282ac80432c2c1ad840b00ca0044582824f0b422c2421081f7161a206c1b280151606165c2c680c90042144402580210a4a2c2c1ad840b00ca16740088b05049e1684584842103ee26c424e87750ede0692025c03500960084585835b081601942ce8011160a093c5848b0d10360054581803505de022a025cb010fde22840258b010222)) (q (ReplayFast.packedGroup 4 0x16841278011160a000c5848421161a001c581827d14a61ddc00689a314d2102c0fb8447001e006c01f803d11be00a418382db058a06f4231806b067d003e0088b051616019412785a10b1a16740018a691346001c0268a530eee2c345848421081607dc2878b030b2e09f4223881b0046003400782b102962024102820701ee03a42a1400f8816025c07a81b4801b2c2c1ad8b0b00ca167400189a300222c1453485a1049e0324003804d15fa294c58187770eea1dbc13e8b090842003458680130012235457c8a270fe211dc0008587088e19fc2c182e5076a028411a8a650f820aac01c8025012e2aba006c4210b42001c581827d049e294c3bb89a314d2102c01181f70a1e2c3452c8a851036002c01f82b080172c340a584e901622022004c59d0b42093c0098af712462c8a001c009002a2c0c13e8b0b1612108417180650b3a165c2c685a1049e03240088b0508160d6c0fb8b0d06ca002c01e800d0a4a00fc4d880190006005c1c7839d136a03cc254812d025e019a006c0151606002c01e8b091616102c2108b0d04fa0b8c064800d088a00bc3e0808901e600ac0238338801b0054581800b007a006c58580650b3a0044582824f08162c24210835b03ee2c340048ab704fa0b8c2cb858d01921fbc00b800d0b0621ac25d83930252) (ReplayFast.packedGroup 3 0x160e00140088b0516160324032824f0b3a16842c68597000629a44d180010fde01bc56789db003a102c5868007009a2bf45298b030eee09f4160893f161210841718a7d1442143c223830d060e00fc158814b00162024102820701ee150c1de8089014a03b4431853080032c2c1ad8011160a2c2c00180650b3a16841278a53000e2c0c586827d0ede1dd43bb8afd009a268c53485970b1a2c24210800d0026002446a8053144e1fc423b80010b0e19fc2c182e50fbe0a044ff8b03088e1084011803f11460e441c782b109ae2a9a006cb0b00ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808100400600000800000200000000000008000a000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808100400600000800000200000000000008000a000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808100400600000800000200000000000008000a000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 85, 87, 103, 157, 183, 205, 206, 218, 228, 235, 243] 0x808100400600000800000200000000000008000a000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
