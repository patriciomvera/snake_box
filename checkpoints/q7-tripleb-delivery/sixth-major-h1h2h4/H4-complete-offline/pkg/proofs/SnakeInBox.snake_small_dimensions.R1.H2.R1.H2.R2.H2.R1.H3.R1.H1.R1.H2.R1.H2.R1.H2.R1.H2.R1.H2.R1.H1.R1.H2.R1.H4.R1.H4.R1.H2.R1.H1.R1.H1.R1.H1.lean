import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xc214426811) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2744688b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1742681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f636c4d85b)) (.fork (leaf 0xea1cc2a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c456891) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc21642a819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da394668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0xd619c31823) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021842f859) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1b616c2581b) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4688b1)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xe618c29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2b45582d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1a61cc2d853) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x202304588a1)) (.fork (leaf 0x102159) (leaf 0x122814))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1131ef)) (.fork (leaf 0x16a2744a893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x1ca19431825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10f1fb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f861) (leaf 0x118629450))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c54869)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x10216d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19a3144684d)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43b859) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0xba16c2681d) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109147) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb7d68236)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe615429843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a232462889)) (.fork (leaf 0x10915d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1b1) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1141bf)) (.fork (leaf 0xf21642a819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234466851)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x11318f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842c851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x106a0b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca334648c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16e2644b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5d64234)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xb215429815) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b435865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12222408809)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0x1b617c2d853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e6394718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16224446889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe619431843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x102a03) (leaf 0x114621440))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f63cc5d8b3)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae324638c3)) (.fork (leaf 0xba1542681d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb9d6c236)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe616c2a853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c456831) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf21642a849) (leaf 0x121892))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3945686d)) (.fork (leaf 0x1a625449883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233464851)) (.fork (leaf 0xe619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1aa1742c855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x10d18f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a23346588d)) (.fork (leaf 0x1021842f821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742d855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63d4798b3)) (.fork (leaf 0x10e195) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2c45682d) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13e26c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea394718a5)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x101153) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631461883)) (.fork (leaf 0x1b61742d81b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1161ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c64859)) (.fork (leaf 0xee1d439863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1141fb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10c16d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xc21742a81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f636c6989b)) (.fork (leaf 0xf21d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb8d6a236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe616c29843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c53867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3544a855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4c821) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232462889)) (.fork (leaf 0xc217c2d81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b21642a819) (leaf 0xced96242))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10d1ef)) (.fork (leaf 0x16a2644a893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c43786d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xea1941a825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234466851)) (.fork (leaf 0xea19431845) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45689d)) (.fork (leaf 0x1aa1d42e855) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a473869)) (.fork (leaf 0x11718f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c32863) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x10a177) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2f45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca354668c5)) (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ce1dc33847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea39452865)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6d66234)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1742a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10d1cb)) (.fork (leaf 0x10815f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b616c2984b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f637c6e8db)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0x107145) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1da394668c5)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c6585b)) (.fork (leaf 0xea1cc32835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238440861)) (.fork (leaf 0x1822c456891) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1ac3184b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2444688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbbd702de)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb615429843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2744688b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd618c2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19231c62889)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b21842c855) (leaf 0x121812))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3946686d)) (.fork (leaf 0x16625449883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ba36c668cb)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1aa15429815) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xba1340e80d)) (.fork (leaf 0x16629451883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da344668cb)) (.fork (leaf 0x1021842f851) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762744d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3d479873)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b45288d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea394718c5)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d236464889)) (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61742d84b) (leaf 0x122894))) (.fork (.fork (leaf 0x720d419825) (leaf 0x114a27)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10e1d1)) (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043f841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc738e3)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc8589310))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239464869)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be35c63897)) (.fork (leaf 0x10616d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca35462845)) (.fork (leaf 0xc21742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda19426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e635c69853)) (.fork (leaf 0x1d21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb8569236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe615429813) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2d84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x118a2f)) (.fork (leaf 0x1b21e42c855) (leaf 0xce595242))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x13a2644a893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a859)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e234466891)) (.fork (leaf 0x1c61cc35863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x2022043f87d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1742a845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x11518f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1942682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3346588d)) (.fork (leaf 0xd619c32863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546689d)) (.fork (leaf 0x108177) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3945a8a5)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262))) (.fork (.fork (leaf 0x101147) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c31827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6565234)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa1642a853) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e23c4580f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a632c61883)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639471863)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xca58d240))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe619431823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x104a07) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ba354668c5)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1cc32855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b454831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x10a169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xba56d236)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xb615429813) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee39c71867)) (.fork (leaf 0x15a2744888d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x10815d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c234466891)) (.fork (leaf 0xe61ac31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x116a2b)) (.fork (leaf 0x1021fc2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1aa1642a845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11018f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c23746a8cd)) (.fork (leaf 0x104177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62dc59833) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0xc21742d84d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2b45282d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5563234)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xb215429845) (leaf 0x11e88c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10f18d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xbe16c2981b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1181ef)) (.fork (leaf 0x16a2744c895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc31853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8f5)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120890))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1c61ac32863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10e1c5)) (.fork (leaf 0xc21742681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb956b236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0xe616c29813) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b234464889)) (.fork (leaf 0xc217c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2d459893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1101ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c437851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233448851)) (.fork (leaf 0xca18c22825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043f871) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1aa1d42a845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239c64869)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee35c69897)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3346288d)) (.fork (leaf 0xce19431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x10c177) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x17a2ec568ab)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462845)) (.fork (leaf 0xfa1742d84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1328b4))) (.fork (.fork (leaf 0x107147) (leaf 0x20230440841)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca31452865)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11b806)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa15429845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c69897)) (.fork (leaf 0x1da1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10f1cb)) (.fork (leaf 0x10aa13) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b616c2981b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21642a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619c31843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744a88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021f42e83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ea35469895)) (.fork (leaf 0xda1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbc5712e0)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb72190c87f12690c7649e8bc112750c6e1068af686332c0c5418bcd14fd0c5e5568b0286271b3c578430d936a26ec58743098b362be2180c94506010c16206840f02e50b961728915060325240c542ff8da62bc217bc39102e50bc625b89db16010b9657f891102922452166c407080605ca165c40b081205ca163c3e507d60622162cf991f5107f60fe8dfe858707f46fe42c183fa37ea15ec1fd1bf10aee0fe8df6835706ac68742b98356343215ac1ab1a150ace0d58d08855b06ac68341b5836a3402154c1b519fd0a9e0da8cfc854b06d467d42a3836a33e20dcc1b919c509fe0dc8ce084fb06e466f427b8372337213cc1b919b509de0058cd284eb07a463d427383d231e2138c1e918ed09be0f48c7484db06dc62c41c7838e3122135c1c7188d07660ec8c3a83f3076461c41b3985607e40d98c1c84cf07e460c425995d6198a129caef0c3d09465768368849f2ba41aa418395d2060a05acaed016908ee1a78873160108e61c5850e845b1acc565881a84431c3c3888b0e840f2c044348a2513ed08164348a25112907fe70988811c2907f66f980011be907ae1048af683bf2bd43b88b8d0edd06ee6288c53014f197c0538afe8373335c0cc8cd8836b33d467b819d95ee067457c41b199ca2d2c67341af9a22344c0d6c1d515ed06ae68181a11a0903ce6618cc1192a2d1464b400b801632f4655400b83fa03cc0f48c7d03ca31bc0ef8c5f038e313c0d781ad036206d40dc81ab00163e9c7d28bde8017002c5f641ab83562fea0dcc1b9180906d60da8c12836306c461141ad835a30ca0d7c1bb188103ce0f481e5036e071c0ec8c911926320463d8c6b18da318c62d8c49187607ac0d981af1836307460b8c0b01e630220f5cc2b184e07aa0fec1e903ca06dc6538ca9192a325c0fd8c8d18f631b462c8c511666314a0fdcc97192a31fc59f8c8083f307e4603818f181107e60d78c0a83d71b8457941e998e2067c63941e5836e077c62e41b783ca07a40db81b3035e30b46178c271836307460b8c0b01e230220f4c1d9187907960e38c4a83bf077c0ec81bb187d077e0e38c4c83b330d40018c36838f310c0cb8c44837706b40db8c30835b06c40d68c20836306d40d88c10836b06e40da8c02837306e40dd8fa51f462f720ddc00b17d506e60d58bf8836f06b40d98c1e835b06c40d68c0e836306d40d88c00836b06d40db8fa31f422f6a0dbc00b17d106d60d58bf6836706b40d78c0c835b06c40d68bfe836306c40d98fa11f3e2f620d9c00b17cd06c60d58bf4835f06b45fe81af03623e747cd8bd48363002c5f141af83562fc20d6c1ad035e3e7c7ce8bd6835f002c5f241ad97e606ae5768bee80172ba45f0400980122e2c00541a980122e2400541a780122e1c00541a580122e1400541a380122df4005400780122dbc0054005800a2c7c00341a1800a2c74003419f800a2c6c0034003800a2c64003400180022c5c001419980022c54001419780022c4c001418f80022c44001418b95de2bac585418995da2ba4584418795d62bbc583417395d22bb4582416d95c6002a0b5cae1001505a656f800a82cf2b6c005416595b2002a0b1cad70015058655f800a82bf297c005415d94ba002a0aaca5b0015054e52c800a82a3224c003414f9122001a0a6c88f000d052e44680068293222c00341479112001a0a2c887000d050e44280068283220c003413f90b6000a09ec859000504ee42b8002827321540014137909e002a09ac757000d04ce3aa800682631d4c003412f8ea2001a096c74f000d04ae3a4800682531d1c00341278e4a000a092c7210005048e345800682431a1c003411f8d0a001a08ec681000d046e32380028233191400141178c82001a08ac63f000d044e31e8006822318ec003410d8c72001a085c637000d042631a8006820f18cc00341058c62001a081c62f000d04062fb800281ff17d400140fd8be6000a07bc5f1000503ce2f7800281e317b400140ef800e17ac00240ed800e17a400240eb800e179c00240e9800e179400240db800e178c00240d9800e178400240d78006177c00040d58006177400040d38006176c00040cf8006176400040cd8006175c00040cb8006175400040c98012174c00540c78012174400540c58012173400540c38012172c00540c18b86002205fc5bd001102f62d880088177154c00440b9894e0022059c4a1001102c61c08004815f0dfc00240ad86fa0012054c37b0009027e1bb800481270dd4002409186e60012046c33b0001022e19c800081130cdc000408786660002042c3310001020e1978000810306e4002407f836e001203ec1b1000901ee0d6800480f306ac00240778352001203ac16d000101ce0b4800080e30594000406f819e0012036c0cb000901ae064800480cf031c0024063818a0012030c0c300090176060800480b702f40024055811a0002023c08b000100f604480008077021400040398102000201bc07d000900ce03a8004806301c4002402f80de0012016c033000100ae0178000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9f41388ccb199a03cc5798cab1962326c0ec84e798fe1adc640427184e232aa1d9ceb307663ad20f7c1ef15e913861cd83a102e50cce1998af489bb2bdc0e7819503d5136e578860d0665135e4c18bc313110cc61988b0089a312d40b944cf80121722251c4a3185109c61388cb486b30d647b644cd86b23daa0ddc1bb18a9125624a8c64899722dc57d44c584be2d3413144c39cce0fb473444bb9d66252c75a44b9937a2bca257c9a1076e261444c8186895b2bec1e380a9079112a61d1839d1309129e0028188894b37640dc8dd687fb36a46c68d8487970f2c57d43dd933a265c57d838b078d0dce2a28afc86232bec1e78b23079509de29e82728423084457b42738a1a2ddc282426d928e250c58741fb95f20a3414441e983920b9c16d41e58a86070c28841b986222be20dbc373160506d6223894b15fd06c61ee8afc83572c04258851b09b106060c785f882ff05fc0c08af481f7399c1fe8e68801706c425281ab036a071c67981b904e609b400581b703ca07a46698cd503f609dc6408c7f198633046288c5301f61af4578427798b231b413b8c811986318c36b8af284ef31ec6348c79191e328c6558cb884db09b4644827701e6327a139c27701e609cc6518cbb00163352252c1af1a3906c66988d2f094a347c0d88d20894b071c67782a9057209fe0d78d1a838f09fc25282711976071c1398ca4894b33441388cb5195509c60e38ca1193e07ec0ecc1b31909071e0d9826d191506ce13884a5094e071c0ec84a30365129e0dd8c56894b125463344a395fa2bdc6138069184912866f280071bcd127e71080051c45127671783a31c61126e77189bf1dc1114624d845116023cfc5218f3c89372bec24d845116023cf45228f3e89372bd479e852d1e7d114679e851f1e7d0d661ac8f6908a23d9a1accb0106b23da423b8f6686b30d6458144999f1206a47c542759f2200247c9427384da323c13a849503ca31aa136c273093206ec1364499892a31a20ddcc5103762bc40528c52892f0a4412f80a1013a2bfc4cd8af085030a0457c42b19b320ac46cd449598c20e1c63144939982330c38f87190315083630086ca84132bec44c89a10c0622d203ccaf7041201e4106448f9606237c220448d9352269c58744898cae1f02243c19d070e0a02242c6950d2e061a241cb0113ee2efc4fc4481921e2bfa0c9caf903260ffa145c28b15f111f6037806b04b908e629d823888ef15fc23ac451160111ae2b58b0288bb2bd40e4852503e1114e3b68af488a32a4c2c18b02823b2bcc37a811d089f1c040c54445846208cc0b94441951e273c542443f90560be457a443d8a2a148458644318da22bc2216cb3504c110ae147817904c510a606e80e102e5109e26484c702e5109628b85231619108657e83e1138a2bca20dc8c5119e062a20ccaff10da265c46f8a8f08190e8e1d18afc882b2bfc48a8bbf122d047657986f5023a1bc2209c2c70791104616a82df16da206a206c91115fd10064f98b00805324fc014893487ff0a3c144407b85020a1c03d83f9852206221fac71b0e3a2c3a1f8ca2714462884512818b0e2a1c5c58743ef9e4628a479243e393162e9c4c643df84ba2cbc13043db8a1a2de428342f185e2141a150cd990542366a1ecc6530d950f4e3c0877d161d0efe3bf8785161d0eee57b8afd06fa150c1af83d70412024c03c81888773225c0c343b791ea0eda09dcafb02760ede44b898486b33d9c7b48359152e2bfa1d9c95b12aa062a1d8c58b0865083e5a7820e875b0f6c57e43ab9a9a358a1d4cd99052a366a1bac7030e0a0dd21d3c93f173624e21d2c4bd0a76141209fc91915fd046633a8119063904ee57d813b027e22d2012c02515f10e661cc8af0825f04bc57a4125824e04921cfc7310e510e6636c86e10d990d3e2828b7f0a110d262a18af6834b3d440d28f5282a31cc40c34029823e0542012cafd15ee00cc014802506922d3c1a7433986160ce21cbcf231e4a28bc518818a866f209c19b43918316219c48c438d937a0c721c3c67b15e50e167458e9e87073bb40d18eee86f73dcc1bd438196f615b21bfc4b10ad10dbe2a5836e86fb2bf42a183da834f069c7be437b834e3dea1bcca2314422c3a1bbc69b0d990dd65548aa3161d0dce2b78b630acd0dc657d814b029e22ca1a8c2d716c20b4a199caf1104e1a64366413386a221c4580412d95ea1db4096876a826304c457a412382460cca097c133025e1da2199c33303150d561aa8af486d71a543244131826a04c43b443698e6e062a1b3cafd0a860f721b1c581046a15aa199cafb0666053445943618b0215aa199c12306650d7e57b854306350d7679184f31e490d667b3858d1ed10d5e4ab8b0e834f3ddc0d38f7886870d0c5794355825204ac3b443538f561ea40c3434f95ee150c107434995ee150c18d43438de22e7c3794335866a2bc219fcaf1104e1a64365433b8d421b2a19cc24905a50496092876a8427084c57b4337906e08f416a43358d962e7c364425191020942199c149031505460a8818a8533366414c8d9a86532bc44138328866321b454789f285cb0b9457f432f87be2bf20c0c1810e7a2c02196c1a7089616da194caf113421a9c3654327871a0e1c0b9432595ee066c29e81ea85ef0e5c17b4145926a051449d432395f2064414542dd845e)) (q (ReplayFast.packedGroup 6 0x5ca0f6caf50a5605f40f68b5303dd18a610b821b0311189e051843285e3273c178851b1601188e02081d7006911fe23f89ad15fd1886310899d08f62bfa310c9a315f508ee11d886f15f508e628d84ab0471187e46283ed15f5187628d838b0a150af677e8ed90579186e75b8ec68c2f0a9475446159d263aa2309ce931d49183e7368e828bff07fc72b45f99c86395a250ce431cb91276250849c8b7b367c6d945b79b3e36e22dac2ad1b1116ce6b98d888b5f35cc6c742a38546358a0d7c1af1a7d16b66928d3e8b5306bc69c42bb9a4a34e2152c2a50b7a3a52152c26b0b6e3a12135c26b0b6a39ba135c1ff0b6639620ffc1ff04d60a9415d8e0883ff07fc722426b8b4e09ac2d78dca8b4f168c2d68db48b47167c2d48da08b3f0ab42d38d8a855b0ab42d18d74855b0a8c2cf8d64854709e41568d4e84f306bc1518d3a835f09e40d78d26811f065c06e8099048e023a1b5c8f10ca2065c3cd867506d517de425862c8b8f271c31545c394a629422dfcad30c4d16ee56788768b732b3c3c44499959e1992228cacf11a50db62dd836c830b16e40c241b38366171a0fcc1b3196207e424c8cc884f306cc13c845119650d662df8358834b06942e145f58b7e170a2f9cf211e5d17c678f8f2e8bdf3c8479645ed9e3e3cb22f5cf031e2917a67818f128bcf3b4416145e59d623b0a2f1ceaf1d8517867588ec08bbf3abc76045dd9d163a822edce8d1d3d17667318e788baf399473c45d59cca39ea2e9c2b51c9d127e24f8e4e83fb36fc0fe45d19b8207f22d8cdc10b61173e6ca8daa8b9b365c6d645cb9ad635fa005c00b1ab517260058d588b8f32c413c41b38b8e06cc64345c79906327213acf8104e90ae67bf827485533e047c2427f9efe3e120e3c1c71a85099e0e38d408017071c0058d4483b3099c69441c78b8e09fc15c82a903b2071c67845c784ce34b22e2c2671a5509d67c18274834f3dd40d343599eca0d622e1cf6306b113367b084cc8b833d7c26641a59e7606922dfcf390349128e79b84a289373cd425144959e661252161cedf05850b0676e82c087073b6c1c1849b1dcd0e0e1c18ef28b7b3a042dbce6b0b6b39542d9c1ff1c810ad670782b4893f384415a42b39c1a0aca153ce0b054d127670382a483ff0aec24e849f1c0a07fc70b449f893e389224ec49d1c6507f66e981fc8b6337540fe427b9ba209ea252cdcf04f509be6e6826e8943372413542bb8b5e0aec2508dc7094a376a250c4a11bd116be6d885ad9b3a16a66c385a79ae2168e6b0859f9a960ab669b82a3835e348a13cccc703f106be24c81af055a0a8c6748cc504f106be0d78d14893332bc228cc83193106ee60b81ba858b30540dd4275858a09d424c8f8e84eb09d47cb42c5858a114424c8f8c88a309d47ca41a5834a3d3c2288f44834b06947ac44a389463d342288f42894706947ab4495892a3d2c2288f40892b06947aa42c38586126c77542c387063bda160c2c109363ba2160c3831de90af615e849b1dc90af61c18ef0856b0ad415e81ff1c3d0af624f8e2c856b127471d42b385660ad40ff8e1c856b127c71542b3893a38e2153c2a7056607fc70d42b3893e38a2153c49d1c6d0a9615282a703fe3862153c49f1c4d0a9624e8e3483fb07f415284a51bc50a962508df084f70b0c13d84a51bc109ee2508dee84df0b0413784a51bbd09be2508dec84d70af413584a51bb909ae2508dea84cf099c15a81d919da0a9a133c1af1a3107e60fc82b3054a09ec67541f9835e345a0ddc26f092a06ec13581f904ce128a2cdc60f009e2bc225bc4b713aa2c02220cf4706e63d22199ced71daa0ccc76a847b1dad0cce4ce8afe85db2714579420d85d20b9c176820d15e901ee03d8af8808b01040218045066505be0cc81cf032a05ba216c197012e023a215c28f02f210b4215439f83320e7a1ffc44116050fd657c819107fd0fc65108a2307ea0fc21eccaf10d3e0f622cac38b15f90b7617482dc840b001410240098a7e002424885c885b32bc43668b9505fd07ce4c28ba5131906a616a8b5905b102d623781a90a42170201ec03d070e02d20f8caf503e22d240f94125824a2bd2068c19f01a115b62b68b028acf159c581456f8ade2c0a2c6c77315e910ce2198afe8b0f000442e458393ea2c022bfc005112915e63658af08aef1b24578456b8d9a2bc22b4c91715fd15964898afe867b000419e41a3834627322b0c8bd15f5156e45d8afa89b313645804559833205ba21ac43515fd10de21b8afe887710ec57f443988722bfa2abc1a10eb5154e0cb808e821f043c57843c7878e2bea01ac18f00690f161e28afa89bf137c580420b84162bda0fbc1f715e915460f88af483db07b457a41f583ea2bd2195c1990e510a161428af8850f0a1c57c428385062be2003c00706550a261448af8879f0f3c57d43cd879a2bea1e4c3c915f5153e4fb8b008a9b27e4580454b8ede2bd22a3c76915e915163b88af48a6b22cc57d45338ed62bd2298c9fb160114be45a8afa8a5b06a456e43e187c22bf21ebc3d715f914a653f8b028a332a0c581451394f62c0a281c9f1160113f65428b0289f72a0458144f994fa2c0a27bc569160513d637b8af289e7065c32444f18df62bca277c6f115e509f637c8af284e31bd4579405180121722027c051009e2bec3098af483b3) (q (ReplayFast.packedGroup 6 0x1d162c18ba90a6107be02681ee88272bec1c584128e8721fc2c347418a862bf239ec2f504b518e644b86388a1706b4285432995e21834194472b939e2ab45434729886e10ec04d834102e51ab605084368d231adc57944f38d5a13ca227c6ff089d0f1e57d834b0a360f1a317cafb068a0f3a2f3caf50a362c0439d8a450a6517165228a410a120e2c57d437f960615ec1bf406980d22bf22b2caf10d3a0c4a23fcb030aca132423f84268acb2c0c2c0856d0ade0904165447f859618ba1e2c0f319550b1657d83c516ee0f3209fcaff027e15920ecc2c51a6a2bdc57a8d210da2076469e8d5088831104348435988820d62199c3330bcd0af623f833305791256220849487070ccc1c1449d858a17120ffc47b093906ee162847b037607fc72e42a788f60a9a2d1c2c50376168c6dc42b388f60aca2e9c47b0ba5099e16282668e4f0b140ec41af83760b140d741c7858a071a152c1bb08f60b141528ea48bff06ec162847b0bfd16d616281bb0b69167e16281bb0b3d09ae0dd82c508f609ac74145a983760b142d445a7858a06ec2d3472583760b142d18db285470b140dd82a284f30b140dd827881e70b140dd80f2855b0b140dd82ad1b1d172e00585ca8c2f0b1423d81bb0c2d17d622085f4834b11040d244a38882128a24dc441093517ae23f85ea8bd311fc2f442c186660b02161c3331da60b0a391c47f1dfd08ee23f8f00826708ec0998afe8e4307bc01981f4839b07340e8817283b7076c0ee81728e3f0ea46d3471d8fee1fd40c54529951e14a22d8c0ad0311163657a858d1752114a0f6caf5009a0bd40f6449f8a86075c282427b88f60ccc23f844115f236141d485b31b4616dc6de827b0b620acc24f8e4b0bb2397c1c28e750bbe3a242f38e9b0bd23aac2f68ebd0bea3b340d382c10df63c041bd8f0f0b823c6c794849a872b0e3c1ca81728e370ba40d4470799861c1c6604719939e18dc2a6471783a61c5618582da8e270fbc794471190d6062a387caf50c021c3641785328c3306ec1628d3505450fa61f383e9161917f630c85fd03011c2e04e829104c5169655685a48e132bdc185819b04211bf67298afd1cea39dc37cc4c31cb61b8671e8e468dbb351c368877f15e91b0e7388e73098638f42fc46bf88823c7437085f3034a126c2e4c1a70b820dec37d415f82ba057c50e400b858a172435f8d330d561be400546bf84ce002a355c6d11a3d11fe77c84b71df50b16672817f19cd06ee23f81bb0b360b1223fcaf508fe06ec36e8af10c220b1223fcafb058a014c0dd447b8d7e2bfc35586c315f50cce76b8ed508f60ccc23f8afa88f711ec57846fb9f0e09d237cc1d9038d016602c802500691ac635686b1030d1bde0a48141127d05360a68143127d1bd627a810509dd1a1657887010c121a14379cb930ad51bc63818705161d1a163428af0827f2e5409f4057804a015c01a456195f6156c2b086110dd607ba377caf1105e183419a46eb9486147e28f8b00828f132c0a3852e88f71bac4d9847b15f51bae4d88afe8dcf010c01a46e581020622294c9cf0a511af635e85608dc70fcc0c4469f86161a7a370cf291e560d7478b8f1883f3351c1158d48836734d415d40f3836603cc0fc46dd858a013c0dd46db9ce21b667238e5a8daf351c3bd8d488da73c8c51a8f248da3351c10f8d488d9f0c041d3831d10fa19bc0c546cd95ea1cd43bd85448d973c2c78c46c982fa137a19ec33d12690916122824702e51b0e70081331c0511fe76a847f1dad1afe700823b1c05047e49f811f12691af65c8855a8d771ce4513850282b7330c660815782ae056c0c446b99d563af2357c39d0cd91aae700834d1c051a7e0e982d286cb14ec287433d86ca0cf2086c533021a151234bcf0f0d2b3c6c7944693836a0622348c5f50936069c2e0827f06f60ae2347c73b0a8d0c5618a8b0c8d1b35dc6c6468b8f06151a344c53d0ce11a1e5788afb0c12132c0888115172610c232dc4f1173609c21c8caff05ca0c0432d83908d0b182438084308d070724340c51d07b519fe57986ff0cde13d233ecb03047a19ee2c084f68cf314740f2440d95fe21b4550840c8cef2bec3068a410a5d13ce33a84f28ce72bc44d5860d15e2197441785788ce3074c282466d83a6163e2a1850488eb163c23a4111822a04442b5466b95e21bfc32b83128c7f2c0431b863e81c72c042928af50e7629142a640df81be038c0b9434d84760d3457f4669932a26941bc46679602153431b810b0ccb044c2a34663850a2d3c143455195ea12b431485508cc32a3c5818477046a11aa32fc603030119560e281728c9f2bc41f886370c0e0b62326cb01161e0de451c854e8c970c2c16f46498ebe1d740c346058c0a06020dec175037a1562323c6b315e2208c37f865713420c4a322c75d073d190e57886590dfe0c4a320c6b315e2266c32c86ff104e0c4a31fcb010a621534434863d8e72062a0a5c54d0296100231dc9d113a6061a31cc8630b0d18ce28d86328c6f2894513818a8c6b12dc25584bd16022a4427c40a7814e2bc20f8caf50436012c0f8420f95ee083c18d46238726038c31146338a0e2d6c28744d189661342318c307063e2c320e0c341067900fe01f80e3038200d2317cb030b02090c235462d95fe160404d843286c70d8c581462b84922be2295c24d0496) (ReplayFast.packedGroup 6 0x1956378882d0ead0f4623c83d083572c041a581aa8397072c32a48b78b7a07fa3a9cafb031201243a940538b36014c57a48b58d4a268444c898687a301241e848b3960228943a247739ade0ea46bb87728d9312c42be86c8846f08dc5dc8848916324e45e58936915f149c2844633896218ca2c3c1870eda161a455c17702dd22a61d1866d15f909e62738af319561c1c13c48a787f20a2a1e2c3c509cf139c57948459af2363442248a58e46397a240caff1356197424048958af612c41bf8b670add224e476837e8d932c0428e86c89123204c6d7488f8f261e540c3468389621a0a446c96b12f613ba445c1c911131494284488783a6192a442c35310c22be2441c8a7115215e243dca1b17822872237c1cf03ae0c120e2c1cb038a0c12233c46708dd197e352865e90ef09bc6d18db690eb01fc0c448738f223c2a438c22f05b501ae219806b087509be40e826e83ff20740ff44a5903a12922e8c81d0ba107f640e81fc8bff20742ff426b903a09aa437c69b1342263a433c739089d218618582d290bb23a454340478076011c140485b80d207aa42cc2e70c95215e57889ab0c1a15e242ac39d0d2f150c1a745db9c8e398442985d51d12176c74d85df1d561e9475e85ed0f9e1a5c22048539cc21bf2428cb03159623a4289484f8d32208c40d484d8b16096a425c4751522096a424c717167a1a7a423cd470f063522422c3a91b45210e293851b0a051bee08686fb0a89149e29386eb15f51b8e4de883e81f7399c73480fb0dc50e96547872a843b08745ab83a4907f1ac40c38899131502260448af69053207c4148b0e8e931d2457f483d8c02061a41cc005031520d656583530e550b9657f82e50cb21fd23a4c74905c91fde57f89450fed08e678b82391e0d0226044808d106920de57e82c706cd20d63368afc8ed32b2c3b4483383aa0ce23cdc7990f36061a418ce67083639a2415c2c70361209657b830b03a60c92321caf10fd62e34321481d9b8a0be46e141c7838e34d469e48198d46197a200cbcf0801160e089818a83ef11d45478436805f00bc0fb436596060b2c33d421d897a0d92068cb010b062ef42a6406d843a0864586406383120fe4050805b80c601b402d80d0902b074c16f464b845e192a408c4bb1d711fc657a86070fe10d5e4a783568fef21ac09f47f58602062c43e893e8fe3041c2c6446f88de2c323f7cafb10c619da3f6c6070ad51fae57886590dfe10c2388cb01151e18dc38c80a70e6e1c423f4c4bf09821ada3f3c8e9137a260a3f2c60105fd10e657f8439166a10ea2e6c5cd1b2236123f1cb01152210023f0c99711be263a090c56b024215e22f5c2e90bd308f416f4161880205842a7447b9cce39a426188cd15f5045608a810904f90cce5808379161e2a6c2c1423b866608ea161c2c304750a9e16185e884df09bc153426784ce35520e3c1c71aad08ee11d85ea870708ec78842b587063adc76542b3856611ec15a8e508f8f0acc72647238566392a1c1c3830e450b0676782c08d6f03d43e3469d8d3a2bca17ec6b715e50be617c8af505fa20dc57846b58d6a2bca21fc649087e206a1ddc74707751f1606d87c48f430c143d047198e322c023efc2e901ca074c32547d393561f4a313caff0b16189a2f3c5250bcd1c0e34c883b0e0609c2071c51b01c518ce1c9863289e723ac27947dd8f261cbc3ae832a88ef11dc533846a84b3029412c424f8266093a3edc13315d621d236ec6dd1a9116b624e85ac8fb3266c34d89888faf2ab427e47d5897e13040b944259606109c27b42e385c610923e9c65d0fa321b4550891a8d5321b457d452996062364556852885af2ab418c40e793160f8c16b86a901ce2bc23e7cecd058116862d084fc8f8b1f1458047cd91b619d418e41d183a21f2e03280348f930bac1708b0c8f8f03e40b947c58c6e1ce42c147c38e660caa3e0ca2510fa28623ddc2e904bd1eb607a85528f4f21b433b47a5866617a21fdc3f707f62c323d1c27905460eac3688d32889b113425d8afe80d301a457b47a191da0b2c57f89bd0f3f266c4c4405b80b6017412f45f78bee295a3ceceb90f231c8c76483828f1f0e2c3b784a88f1b351c1df8d488cc7198c57c406d80d601bc12f406380c601b412f471395e20c4c5c684308df704d40c5444d9d66113475a415b8042007c0ad8af10e0e2bca30dcb011e0e3c2c78e85f30bea069c37d837b0b821c4c24d452d953a14b21fdce6707f639a21fbce691cce0fdc57e43fb87f62bf215ec61b05791e2e47689828f1339a426188a515f51df671f88ad1c790ee644c83b88e9b2bdc0e9874c8d231a4464083c48eef096c03382608ee736346d1470d95ea1834386477188522bc2132c58b0146099234bc23b0d2d1dbe4cb8afa854326345d0898285330a8414c8b0c87f30a3c1fc476d91ce23ac0c3476b96022a4438c47698d661d923b3c63714391d9647489bd09ad1d86578882f0ead1d6e55683fe8eb30d041e841818c0206023abcaf1134218342b547558c422684162471d9b321c746cd43cb95f60f2c5b883c88ea72bec28d84128ea318844c4474f84763c3a3a6c54303d51d2e5b884368e9319640c5434d8a861872099c34d02662bea3a2c74516011d1e57e8af700be150c1d6803706bd029e5808a8f139e1d12052c0a5014d07be57a852503dd)))) (q (q (ReplayFast.packedGroup 6 0x150c24f83df0a091bee56588df0d661e3c336462395e21a9c4138641122218da246cb0101d603bc39b86fb0a050f7e0e7817282f705ec1ef426d80ca188a089c78107a6044c08b826d091913ee27d8bd309f127fe6d184a493971c8c4e549fb95e21824380856a93f310a42f549f785f215aa240cbc5090127d673a85dc8d5321b426c452f8d5214ba4f9c4b10d0107be57a82f503dd275e4eb8ebc8c373c1c4728eab0bc61e9430d49798afa08f427b427595fa394c2618978834f069c13a496b9c7a25aa4afc72312bd27c66c2826e93df3ae416049e98d6e0ce20bac17502dd27963e38e5e93c73aec16044e789ce20c24f0c63b0c72061a4a4caad06120d821fbc3a90b6e16cc1fb491b8cb2252448d4993936e17744c949918f4a2642432c8650e852776396832a857311d454784f684ff09fc15c49db8d6e21624ebc9c91d55275633d8b8306c1273607982ba9397397c4e4ce7511c9271e751861286c310141b04715837e1c5248ec8b7094116462c8891c8d2b3ab430a8694938338f44e049759ade35dc2d78974938b3ab475e448d891a068a4e0c4a10c7a394c2fc49bf9ade167c45b88db0e4915a65cb85689377252449e494b81d603643a4470b83c21c2a1e5c3cb1e4d186e74b861a91bb0b2c4a545d188522bcc3d18af08567174415941fd83fa0aca2e9c5d10ba50aa60fe85d2834f069c154427f834e09fa2eec8dd0bb926de46e8e9c91cb237474d426784ce23920e3c1c711c912966de84a491c3354c470483591d220d22b7c56f1605221611f88849223244457848c5918a2bc2025c04b15f5269e4de8af28f8b03ac3e245a58b4a2c0a3efc22f0fbd226e1d1889a881b103457f42af855e2bc232fc8990cbd1b263648b008e071c0c579418382fe060a129c06904a521164d38af88b7b211457c41ff8b7a07fa34acebd1d721a524dac3f103460de24d7c57d09ed14b64d7852c936721ec50f8ab9090d21660df88588e4b1c940ff461b9d7a3a9c30d49b19cbe39d24a5cea3129524963d28ebd124926b6140805d051126a66d185b6934f361442249a39d72267e7518ea68d7f0c0431b86bf0315267624185a382fe096a137c5a304dd15be2bd82cb0add266631b8a1e90e30b9c43844f188561604031411d95e6113c278811c9327177c75587a51d7a26463e7898d9e2e2c0478383ef088125fe18087d2922f0eac2d748f381d6245a2dec5b5075216f238ec2c707991afe43e886b0afd07660ec88e08c7b39cc4794395872a1b9a2f9ce3d0bb5139e0d080fa894f25fc0ff43f7992a2bc46908af515e632ac38384e6853f18f4241429987ee07fc14c85bc853b36646cd871d053e0a7425345c98f220e0c78d86bf0be63c2c78483ef0b9126061c18f1a92ff23242de497b9c7e2bec57e8e5309862462085c10b0af125e672d895692eb2be41d48da292d71c8c2ed4967834206220fdcaf9060e07ea4b1cdbb0949257e7ae85da92bb3544470495987ca18ba30dc7cf1d721d3c3c8861a92af39c44794221844218da4aac241048605ca003c307000d252e74785da85072d7c141494784ba2d2412f4945875635e2464c3ab0b6513367338e6908f62324587437b899a0dea4a0ce491cb524fe2d988b6926f39c44798e9687e7399c1f98e688d871b0c47949338c6e286a498c0050925249e6db826e924b1f3c2f6874f1e361726794849b0b911b6e36d88f28b4f169c0ff4695854e0b04220c5ed0e9e1a5422049238c12132a307cf2314523c922ffc5ff04d6183c490c4c31c79136626c8b00923b15d42b649198bf2183a48bc0d9060219bc1c648959606101444a4915800a113a489c22f15f12446303870105b1243e3e482de921b21f41d3490986060b8416d4905889e0b62481c69b15e5042e08583128db7394c57e8afb1c7e130c36d44158602196420a440d8cba1032480c22f0e2d0e9646c83a48d87394c57e8e491cb61b0a47ec28d051523e658080db01d61ce438c482d960221ac41648f78fee1d22155cd990556366a278cb9b09e119ee58184050cf523d60cf818a918b1a94301857891831d0457b45c18b820dea45ec99b11aa207634d87d9937a262a3d1c8d5137a1f622edc8c1118a176a273c8bd09ce1e8a30dc8c50c3509ee46088c504f51afe46286be8c3322f4273861888832314220460f9182183a0ddc8bd09ce20740dd45a389ce22f42d145dd918217721c2c8c1070906be27381ae854b230427388bd103a0a922ffc4e7117a17fa2dac4e7117a16d22cfc4e7117a167a2d4c4e70b51169e27388bd0b4d1c9627388bd0e490a8e27388bd054503ce27380f2875722f41d542ad917a139c15645cb917a172a005c8bd001635ac6c04617918222f4273881d0c2d069e46281a686f723141bd48f391823a1a472c8bd1ad1238645e8d6691bb2304744440d935610322b7cb030ade2d9c27b44d982fa15f426c426b917a23042738e5304d5172646281a50b91236e1d48d8291a71ccc3f148cd917a139c2d483ab0d560a8a2dbc5b704dd232e0bb884c84c701fc13148c59ede2ae47b848c19cfa23b473f48bf9b260ff2157c313171e0bfa155c2af0556062245ecd5d047e357a38fcaf91b0a364438f48bb960610141bf48739cce187c73443cb9e323ae4439404b80960fac1e544138096104a45cc74f1e3520b65808a250a61) (q (ReplayFast.packedGroup 6 0x62c330886b08de016418241f382260c04367831d06122ab4337856d08ea0da209acaf9046a164c149828681bf004c00b80de822b045426484c7062a2be208ac03503a6150c13940df89921e0201acaf301be00d4578882715f626ac5808a4110da183429a86990222048426d80250a5a04d425b836905ca2a640f9875b1186045209ac5430919045655986f081bf2bec01a8af11356209c30686991602290443683d90a86235c3a98649026a07cc1b88745096e19c2054c191031101b60368210806b00d457d802515e600fe46a842c806b2c0457d802511aa1abc25b80a90d5e132426380df096e235457d8997160229044368af3137a2be411a803f08de1164182855d00ca00d402c837d0b36233c29a403f846a23540128afb132e2bcc35989bd131e23cc26484c701be12dc5808a4110da198401f811481532c0c547833109f21eac2b48af2804b009405488d502a212e220ec6d7108e062a0d9c8210e761512089cb010e6e289c2414025995603cc24e81c70a8602a43e688891a3e06cc6be871f15f20ea46c2800b0b9e2bcc5658b030ede12c458084b71e623d745d38ec50106044c71f85d3004a2be43b78acb160613242638314804b2bc464a8623104e1c1c30c89110b7a1294391802503a61712012ce3f097a235447984bb1d462be411a83a91b0a12c458083ef1e0e3c5c26484b70906198439b873b0aba1afc180818b1ade0fb41c680050b660e1c2db86630bb623741fc8e8f004a1074162431583a61f82089caf311aa23cc4de8b01174e2b24562886d1482044c17283148f9b02a45658b030ede12c425b88d50f991f86214830b0bd51f365808afb148221b41728af3174e23cc4de8829062b1f3433a830110021bd2181c3030629108644084208edf02a43b788d502a226f4579476f8a8619c237dc77b0aad14be4e8886482272c0446a899710da1bec1f189d3022620a219ec1970cea0cf43c0415187460e2c3b783e2827f04b4299830113ce04fa054c0a915962c0a054c39d0a862b145648ba712fa25a44bb86af096e12c42648b010fc211bc22f83050b8a063c032803510ca166c297826d15e2209c05483d902a2120a3f0c6af09622c044bb8969174e150c48387e103a617123f0c4b1096e2bcc57888271222190c3308af88b07051c2c147a795f626ac3d38afa8cc32c0431b83690906198439b83090eb70c04486818a8ea723fc47d833e86d32c0431b854d105a0da222bc70f030d07ce57888271209020e041845707460e741c58afb16062b2c46f899703e62bca3a4cb030f2e2a5427d405b87f2016c0c4464f846222aa198cb0114821cc44ec833088af193c22b8b730a86074c28446bd83a61442327c64f0106140c580467984460622327c08315962c0a2cec28f0b39187e02f83ac8b3b0a443a94591860e23f22b4c6b3137a15a209ac135160115a61dc87e08a97391c4298e6111ca175475585dd0bca2492281cb0311b21d6a09ac7370a0604d43ba448d83a6141222bcafb01062bcc5818acb0d6626f43f08899112e0d4c33684b7155a2142004c59d063e0022200c40110850a5e14b83e8885f037c2388462885b26f435984d6883f2bc432e832887230e44180856887bf075c1ef436d8d7a2bea1b3c19d03d5020e0418af286b712f42c8424f836606c6355895c829b3cc424d40a98c9e0fc432c8712814f164c21e4083814e22b457880a90362238c0418699104e24440a6808309620e742078780829b19044cd857d096204cc2a189bd117a0e8c33c834f0f02143c0d682430a4e2dcc2b68afb0612183429a812d029a062a0d8c57d096208f427b40a9814e22b40548af9046a04cc5788b01133606c434c88271222190420f88e30106150c4de842d096e12f42ae81d30b8a0b94180818b0d7e0e34002861f070e093c331835b07f20db402f8366885b2c040d88543140a1e042828197038606b421684750ada0c2436782e5025a180431d442d96021fdc246874880b30b94180806515f20e74580831d070e19bc331818b0d7e0a3c14880050c3e062402c845706f90b965808737144e153a054cb01115a2bc4099899b015206c61d1838b0ced02a64568af9046a2c042a180a70c462bc434c8827122219044cd813311aa26f405484b70e8a198418487f50e6e153c0e985c4822f2bec1dc867681532c040998a05036e10bc15c8309140e0b92048c091015206c208ac60b022a14d202dc09d00b500fe57d889709622c0452084b7073a0e1c33a842d07721924213873103ae019401f854f006a18dc2cd8535022e152a456c8ad120f1f7c57c48c78cea24d2456c8ad06162be2456c8d5118d207e3bc86f082272c0452086fb115a1d743988161090614cc2a58637103e044a463ca0d010a13244fc480192862b245628b01107620041bc84f3120e1d12414cafb132e0f8c44b84d715922c0452086fb0c921cc42418161144218dc3058535022e231c4148774844328845118220942301a4277488983862222506c6b30cda0e8c1c58afb132e26f44c5436784a20d9a505c881036110be217841f09ed28264408836940f1cdc2814497892e20da37dc9970772262a0f2c52503c906ce2d681b311c1029e5798af906161bec04284c909622c0409980a70c4627e60e989f88df71bec5794a05948a143a0bdc28f02f5280e0d685048f03) (ReplayFast.packedGroup 6 0x1c044be8973139e0dd4213872b0a0e134c388858115fd0dd655684fc85db2c0c57b80df15f90a96580858515ed02b607a81db074602b43f485050a762bf2056c0ad15ed08364e786ff0e022a3c1b48a3f139e1bfc3808a8f07fe0da451c8374823736147838e5315fa325457887070b520eac11f83a901aa0d4c3cd8daf05b621c46b782ed124e0be468f8e490d861f1c2bc85ff10a639844db877d0f123a642ea86171d5a177475f85e5054e0a944c640d595e203dc106833f05b502b607a80f908be13ec11f8425155a1a4424e81c701ca32546558af115e61c1c0d7824f1afa34d44668d791b260ff407c80f508be13ec11f842512fa25cc17e80730d6e188c0ed85851602273c27e8bb312ea129457c83a91ade116c4b689650e261c0437f81991b0a16cc2db87c700161734159848f1d222bfc783819506163d6c1cb8f171e620e8c57e8e530e8e1e042a18e5f00e217142ea86fd070a23940568e911602273c7838af11e62032c06a87ab023636bc40082ed0af21b0c3068e97113625ec44e84c5028a16ec32c83b2815b0ee40568afb1c7e02847238ea304ea3aac74b85e51d4e3afc153898d05823ae47598eb5076606d44b346598fb60b92311c3a3084e2bf43368af689f71adc27d83a315ee037c57e44fb95ee2c0c07a81db12fa25cc27d858516022f4455685128b0b215457e44fb89f62c0a23ec58515fd11664e787d687c3110c31142a585823aec75182a4856f1bdc0c5425d83420eca0e6c02b084d01d631b854e80e72bf442b86b707c212dc07a8af7039a2bcc0728af107460bf4039819915e225f44b6896512e60e8c32883d710aa2bec06f854316022c0c44587ed07b101ce039865910aa037c22c854316022c0c40c407380e601c403a84b7014a02b20fbc2110eea21d2056caf70746037c58188551602150c4be845f12e6116c22a886508ea07dc425843304ba11f405682b710c121965818aad09f921863a3887504211fb654887ec87c32bdc3578afc865f2bf41978b2d07c1215e57b845f08aa215c57e8af7074619b407c80f515ee0394578865915e60e8c17e84d1084e074c22c854316022c0c40c485790ae02944be8973010a10cc23a84b7098e2c0c55684fc90af2bf41d1866c8fdb149c5808af10cae20bc071873b0cce1fb431b48198b8a2064388484583b61412421caff06960ec2414cafd03860e8c2a1850490332be4400891084fb113c13e4233813608cc12d480185f224023fbc0ed0e411e0e3c184528feb04cc21946939d6a113434947e3833a1d323f0c1f9137d09f6495892d04f91c86579844f031619bc13e46e583862bd228cc79715221462356c7210dc9027e04f84388c5f2bfc1a2862f016210e2313caff0696189a2c2c341086511b657a872f0e19026657f846d013210ca113c685031500be3148189005e0c6a10cc219044e077a115c1890c5208ac0ef444995fe161422486ac8f9b171c12947cb903201a43a68afc8f1f2bdc0e98543061602a6107821100be02a23bac211006207aa105c30916a6082a3b7c19d03d51d6e4538af8814f165c0534753839e1324139474b8e762a442a647498142251a3a2cead0bca1e942f685f5034e170424d8f291e361d3c3e7873d933e3afa28fca450a3d1cae2938506884324ec21089388dc7033c06580cd0dc51c9643187428d9b2bc44d086848d2b12ec74846798aba249a331c0a501460ca2330c9a115f5190630e8b008c47112c21e461b8ad210cc056818900c30064030807a88272bec29280190036104a037c73b0fc5019e033806e8b932a442dec8e90e55053e57b81c30a860f720a1c143029e28622cfc8e51d563af42ef87cf05863a5c30d8ea71d7217222bbc173064e07343e5406d95ee06fc036456995fe1d2c21a406f95fe01bc3a585688adb127457b8d351a7a093a189caf10cba266c189456980de019c21a455d878a127469e895d1089133e794849b099d154e3068a410ee914d678389928a5b26ac48d45178a2e142227cc5390a110dc66c28724812f025c1b844cf834a170413f44c591ca178434a44b9801a0b2c04d855283f3351c6a48af703f219e2246caf9046a157c143446f96062ab442843dd8436017c107433d8d6e091443042a59ade2be46c283a905490bb66b78af91b0a0ea449f426f878a127469e895d05760eac4ba8d6f0b3e09bc46d85b681070bb433f4035806a009404188d50f1d020e3598af2806b0cf45818035004a23643a4404195e226ac3068576806b2bcc0128459007e1e8c0418af10d660cf458188df137a262457d80350a360c441f583e507ba010457c83f908de12cc2688445012e0ba4262446f88b2009401f803515f6146c2a1850e88b300d43578b7f0a860f660e9850887af0ee443743ad8ca6215a0bdc17b00b50dc60be873c86cf04b40c5433d806a12c4336431d8d9a0c6a18ac4910b2e133a049c3ad01260f5a184c1b906cd07ce5818aad09f906de580886b116504fe2c480b4806b2c0401a80250a0504561c38a1080b30e142ef403595e6235408a8af10d4e209c58080250a8624443d189bd0c8200d425b84c900b2074c2e24035822a2bc401287a315f208d441380351602020c2a18a03140a07940f987110cf6037c24f8305057206dc09f83090c020cf431d405982260c0457c823516021b3c18e83090cde))) (q (ReplayFast.packedGroup 6 0x2bcc57c842910461ad433589bd033a11dc0a184b705a20b3c164898910162b14564822106e6283c500850909a2149c034854f0dee0472036c0e706e6280428481eb00d200ac2138af900aa00e402385550b2e164c036880b1312261c10c876c80db149c1b98af31602213c1388ac515921c04102836d17562a6c2a786f10266057421a843303be02fc05c806c84330ee407b85e715f5039e26484c70852208c35a8af30cd626f425e819d096e05dc58082d105920afc2b480690056109c0238ab90432287c43f887d15fa061c32f8afb01ce202c4c38af701ee150c13e40e789de04744968af70256039c2a180f7111216322b4c2c90e9a2bf213ec5e70a11086657989bd144e289431b844f023a15ac40585fb0eda2622108caf310fa09f205dcb0115ee1ccc0ce84b706e6280428484d10422149c05d802b043215342a7842708ea04cc01c8047086a10cc2cb8593017202fc586422195fa2bcc3a68069142209c408e822110fa26ca280c637143112ce2da83a90b6d11de25b80f901ea109c237436d8a4e038c31f8afa8687196c579420596022a8441688670905050e0a184bd16062b2c47486348287140401684b702ee0b4416782c90d6a0afc259846f084e065c06e805502862bec1c58afc80cf00e401d805504221dd4023828b0aaa01fc03385690b6210ca0a1caf3137a11bc1d188231602268432386cd103a261c31b88e7102e202c5628ac90b06081403484d10eda1f2c30188c515ee0c6c0ce856b15fa087c43d838b028611dc5d58ab90f721f042ab844e828718fc0688153177a05fc39c86f106da062c5538142840b2bcc4de8b010cbe09c41a1876d123e24b43e187330e7e034408e8a9b040a230c37844d18ede1f0a259c39d15f905de0bb84b309622c0a191c28f064512d61f283eb00c512ce35a84b301ba015407a803915e22bcc56588e9137a1da43d1898915f6188442144b382ee12cc07c84d089672bcc4748acb02ee1ad44de87e7085a26241d18621096612d426883ab004e0f1c57f459f9ade09bc1d485a70dfa1b0c2cf433f8c1a0cfa045c08b005a05ca0bbc17715f61df41c58afc82ef1df40bb839d15f91cbe32b82ae8b072bd4324826594821cec38641778efa00b41d182d1059e0b2415f8af30ed226f458181770ed211b20bbcaf109e62bfc1bf82cb15f20e040bb855904d20992279c99711aa039a236c8bd13422bfc449881c879b056c36b893103f100ce01983cc8427146c2a1851080ef01f403b821286cf2bd43ae846c86531944279413b95f6268457a860d10421d5c19481210ca2160c44b813b028e1a1c40b83668b072bec4d08af50c1a20842b386490e6a1cbc22983b90b051df657b866d15f91d46306853282371ddc08d474b87162bdc2a18a028e8b34d457b8af1192a1c1c466472b835a1412025cafb0a4a0e2c025471387162bf2388c38b0d2d133e78d85ef099d1aee1a283cc8d63394c72f85d51d220e1457e8e3d15f6391c2a586fd1cb63acc75a844d11ca256c3a286ad9d2e139c4ab45918d6214fe1dc89868a3f074c42a404195e219cc417865d173e0102200c51f08010c561d1838b0b222bea187c30f0a7e0c52270c4e10cd91aa6270850484272bdc1088b2d04251a4e36b88f503f1174647485d08d230ecc00182ec83df2bd40e181ee8cf3222457a46598a4e0f6a327c76d091d18be520806e8ab72ef42ad45418a721504586430589920c12256cafb0a4a01342564285870e0a120f2c03503ca2bd2311caad1269185e23487508c0b3c1c75685e50e7a26422f4c30b15f10a0e141828080df01bc58045d1955a093c5d985128b771e442cdc9c71d7516463af86048b0b0b3c15f825e8acf2bd432485328ac30b9c2f4449f8742127a2aec1330d51143e444803515e9141e17f82af00a7014c57d424d80ae05ca125c24b049a138227ec9af160513ee1d48af884cf099c6a381c70e4e348468f8b5d1a910fb657e8afb07da2342017c02f15e902a60548af687230e4457f436d86da158226fc62f15f50a8e151855c89a70a8c33c44c5904e200225cc74b16010186010806087bb0f7457b4243848612e2247c9d10e4911162c88af882a30e740a8435b86b62c0a0f2c38b03c90d861b08b0287ff275458142318d762c020bac23102e90ff6076894a87571adc2e8439786e6292a1c0cb030702159a1bac4b50c9d0bb63498eb2849f1f5c5814245803a00640fc420d8046007c0fc41f595f211143ad413f848a1a7a08dc4df0d5a07d206ac07315ea20a457b40b18a0a2d5c28740ad9602273c548863e80e703d407c80730746109c57b866d15f901ce0398af6810b0bac09f407385da2c0c05680010d2212740728c9519562bc45798707035e071c005896500e60bf438986ff0e02117c22a83a303a6093c33883d9069e35f425b87e9010a149c58085cd0c6e1d2c38f80b115e20ca4306857910022be2058cafb1c7e222c2e98d1f0c3225d42528d3516060e8c0e9834f15e619c425b8cab1e620dd4556896503a625cc4be8b031602244c06a8af10e26083421c8f5b074613f4289847506a601ac57c88010af2166c1e680b103f2046a1bac30b15f10bb657b854315f90a961608eb91d7612ec7488612815b03d40ed82a50d6e0e8c17683a301f203d4056847503b603945788af312ca01cc17e87130dfe) (q (ReplayFast.packedGroup 6 0xeac57f85811b0a16cc2db87c700ee0d4c7ae807107160232012c06d1ade172c079849d038e35ec2e68c9515e21c1c2b6871f12ea1294159854300d234d406d86b71d8a0fbc78b8f311e0e094c01285c714aa189424c806d1ade172c65580f3093a071c6bd85cd00ba131c2648429192a2bcc57887070ada1c7c3a28975094a0acc1688af70a860b2418d8d35097a12dc0bb8b01144e286450e81a11ca61adc57c8ec51e620b3c15f858100ea2b2c5648f5d072e3a8c23d815f0bb235240458509141612d401b8e3d05da018c391802102e614d44ab8e5b1c8e079c137407580ba131c264842915e21adc35a807507460e2c33080e080eb017426484c7075601b42c081a115ee150c35a82d102ee2c0425b86b708522bc457c8af3059e0afc2848a0b0a4e12d457d80e71342034c39680e104b201d4195402595fe3a3c3d188bd0976009456583a315ea34847ae850f0da209bc71e87c71d46176a0f5c44f031613d40818d851a6a1d140f580790ee616cc34885b70121084657e854315fe3b1435a82110fce1da41d1808d15f5084657e854315fe3d74045808d00e1027e034819d0e9902461088e53021239a40368d6f0b9632ac079849d038e35ec2e6805d098e13242148af30ada1c7c35a8af70d6e2be46c28773094a0acc2ec87c71cbe1bf42ee81071a92000c03489bd059e0afc2c08063004202440818af102ee2c0416782bf102e1ffc56587f10732022c445866081230eac10285630fce1da447483a315f6185c048809f106d084657f87a30ffe0b62102c05d0992131c1d58e9100da16047298d6f195603cc24e81c71af610a464a8af315e21c1c2b6871f02ee12f435b8af91b0a1dcc25287c71cbe172c2e682b31d8a3c5c79882cf057e3d7404580711d46222c68f859e83cf347c0f38d20811700b4045847f007209a412f40758ffa01d2046c4b5141501de03488b501fe2bec070838b092d01765818acb160612dc0468b030d6a2bcc02e8afb0eca039457882050f521eac5348076840b12dc237408d91d2093a03bc9bd07ad01c658083ef1e2e3c1c75186b080bb2bf457c806d05a20b3c16482bf00ba2c0c47484b708ea093a02ec05d051e01dc130405d95e626f435a8b0311d2165457b85430a1e2bfc30b806d059e0afc02e80a304b601c4046842880bb2c0c2ca8af70a86143c74884c300da35bc2e58cab01e612740e38d7b0b9a05dc57c83a91b0a36446d3856d0ee612941598c951112347c5798af10e0e18642d985b70f8e175c1c288e9137a3cc425b82d10592049c237805d0f560f5c71f8e4710a6239474885951eb63c1c13a8e971d5a1cf430285e5054e3b144c6845b05821d1c17689a2839b32ac3a28af280a3165c2a4805080eb2c0415788830e021bfc03a419387ca1aea046c08d08f905ce57e8e5301f626c20a1ceb3089a0ecc20b81a10e39049e58187a908dd039e35a89bd0ed210b458188eb098e1324073877080bb0b3c16484e309d613a427284bd0fd2130425f8b0311d22b2c579842d0326011c144828115f60bdc0b9805d15fa00ac415410180d20dcc0f540f78a622eac2a740e1930e2f2c4c2406d81c201b43cb8b030f2a1e4c40982d10d6a132426386b708522bcc57889bd01ce2bec2928af715fa0e2c2a1850881cf268429f40e180da1e5c58187fb101e200c40984b702ee0b4435a84c9098e1adc2148af315e226f433f8af7137a2c0457a873b0f260384447876d13062bf409c80bf0a9e043431b40e195ea1cec3878afd017f150c2e2406d80da2bc407080dd0177109c05c406d896e05dc58082d10d6a208c0a1847701721324263842915e626f4194806d1012205c33f80bb11ce192457b8af5017e150c57e40bf8a12222c2938afb13421b344c385910c6e0db4399854f0f7e220a05dc81715e60ca4580842d15f602ec093864515ee2bd4445854315f902ee40b8af3137a260c080842d15f6202433f88231602061c57e81390176150c57b40bb8a12222c2938af50e760b942a78a250c6e047430381070a8d01b605c84c9098e2bcc1948429097a11dc0a18823096e05dc58082d105921ad405d806d13422bec4cd862115e626f40ce814310460b4416486b5017e0b4416782c915ee019c2a18afc817f02fc57e854315ed02fe28485e70d8209c403481ea81771f0c05d880b158a2b240738af3137a202c33f8ac9158a208c58089610eda25c405f874115ed02fe28480bf0a4e2bec34386030c6e0db42b584cb10f62a6c0aa86f081cf230457989bd0cfe2c04284852701ce02fc57d89a10dc5039e0c3887f0c722bec44585e715ea181c39d863706da15142a7887b1536057442f86f1031609c4034831c81772c043e18329137a208c427883b10822bdc05d876d116a2bec05f854315f902ee4118b0107ae26244c18afb132a26943348afd0a86142444585e701c62bd407b8bab153602ec32640bf8a12222c2f3860115e902ee09c8186817312dc2374067833a019c0e6830880db13242638af3065226f4214819d08ee050c41184b702ee0b4416486b50cd601b426484c70852208c35a819d028605dc58082d105922be439f8af7017223b446a80bb017e2bcc33584bd096e01a40158427008e2ae41088a1f144a18dc22786cd0ad62bec57e86070a8619e205fc74d15f902e625e873f02ee2c0439984c9098e) (ReplayFast.packedGroup 6 0x35ec2e684c7099210a45798af10ada1c7c16482d1096e2bdc35b8af9004a36143b984a505662ab47ae82cf15720fd41d48ec507de3c5c78382bf06e60404507831b0e8a16cc2db87c700e216041b1808b1d461424293803b1d2200f4798817f0e6e1ddc0178af5003a222c17685f2807b012c2ab829504c2161414381e1014200f4031818280e30dcc7ae8ec51e623c1c57f8e8f117a12ec1d18afd0a1e38f475185da80cf21ec04f8afc80c7061405b404b843e1dec57a403b8846267201cc06d1ade32ac079805d098e13242148af315e215b435a82c905a212dc57b84bd0d6e2be40128d850ee60b3c55c83f5075226f4348803b007234d43a285b30b6e012c03383730202018c38086f502060242031c2d10d6a05dc58084b715ee017425e84c7099210a4578802500da0b3c1648ab907ea1a4401d8af30d6e26f433f803900d235bc7988ec515f2172c65580f3093a071c6bd85cd0ada1c7c6c28773094a0acc1d487450b6616dc3e3804b00ce0dcc18d8101155a3d7455983ef1e2e3c1c15f818b000a018c45e86bf01fe055412985f7072d018e57f8e910b02018c0458ea3043614242ed8af50a4e38fc10386630b45019e43d809f15f9012e65580f300ba131c264842915e62bc42b686b5059205dc5808af70d6e2be403680251b0a1dcc1d48d6f059e2ae41fa8691007626f433f80390e8a16cc2db8d3500d2289431b844f0dea040c57e854301221d3201dc06d1ade172c65580f3093a071c6bd85cd00ba131c264842915e615b438f8177160212f435b8af9004a36143b984a505662ab47ae8ab907523b141f78f171e623c1c40581cd075616cc57f8e910b6e0d8c3e38ea311da152c2168e3e80732bdc57e854300ba12f401282cf05922ae41fa869115662a9c5e086b505a205dc58084b7098e13242148af115f22bcc4de834309de04741c386751252121c4978005144a21cc1438ea310f601ec148803b102e1ffc56286f102a605540ae814f0152114c115857f15ea180439880388077394c57e806d1ade32ac079849d00ba131c2648429192a2bcc57887070ada35dc25e80251b0a36345568f5d038e35ec38f86b71d8a05dc58083ef1e2e172c2e68f311e0e0eac2168aff1d2238fc025827b1a3e186201cc85f030d009657e8af70a862bcc02e84c7099226f435a802508522bc425e84b702ee2c0416882cf059200e433f834309de1c041c386750c6e00ec40988170ffe01dc0388a1910fe019c1c5888b0a122bd4293839f00e9019e57d89dd00cd01de227800500ee1f0201dc2c9059e2bdc35a82d102ee2c0425b805d097a131c26486b708522bc457c8af3137a0094036803909de0e1c19183431ca6150c3838c951d8a0fbc78b8cab1ade3c1c1d58aff1d2200ec0ce8487051611142af82911eba03ec04680e70e7e24540fb408d9d4603cc24e856d1aee36146c681c71af61c7c2e585cd1e622bec71f838b1116142468f80a70c32015413d403b95e626f433f83430e0218dc27786750f82286408e887f125a10b44c4898315f61b1436083a31116142457a8527007501de0ce87750eb501d641e812c80e31cfc094812b00ce2bec1c5888b0a12149c0ef40678cbe061c1dc864e80ab3acc2218eb48077192439b85328073394c57b854300da35bc2e58cab01e612740e38d7b0b9a017426384c908522bcc578856d0e3e1ad416482d102ee2c0425b84bd0d6e2be44de80251b0a1dcc25282b31aee363438183a91d8a0fbc7988f07059e0afc40488030ff2202c42081cd075634d42d98aff1d2216dc2c087c71cbe17541c280391d22394c2a184bd1e2e131c2e58cab01e612740e38d7b0b9a3cc40ce83090eea00ac213803b008e0c8c0fa855f1d460bb41f98f5d0d6209ec1c580671c7e0f04284403980aa01c40c882110056017c100842705960bb46a38039040a157c3b488e915f6185c30d407180ba01b426484c707562bfc2c08e910852073457b85431ade32ac079849d15e615b46bb8d851b1a0b241688177160212dc25e86b715f2071c6bd871f1d8a0fbc78b85cb0b9a3cc478382cf057e1d343ba802b084e00ec0238233064607d42af8ea302fe0bb41f98f5d04f60cac0738e3e80ab2bcc4de8af10f82286450a8a27144219a42278721072e26242b280d9149a23ac24c8258804b01b435a82c905a205dc58084b715ee017425e84c709921adc2148af115f20ea46b78cab01e612740e38d7b15e615b438f85cb0b9a3cc416782bf00d200943fc880b108220ec36f81cd075636144ba8aff0b6612942c085b705661f1c57e8543013e1d3403c8211143228545108669072e03842b58a5501fe040c3e6402595fa0b2404f8af70a861ad4579805d098e132435b89bd08522bc433f806900da0b241688177160212dc25e8af9075232ac079856d1ade1f040f586b505920b440bb8b01096e2bdc02e84bd098e132435b842915e22be457989bd00da0b3c15f81a1144e287450c8101110200940c780ff084e22f402a803915fe160403b825f159609a423540258342017425e84b702ee2c045138a1905920b4457b8a1d0202131c264842919562bcc3a2802500da35bc2e58cab01e612740e38d7b0b9a017426384c908522bcc578856d0e3e25d425282b3097a21fc4408af70a8601a435a81770d6e2be41d489bd1d8a3cc416782bf1026))))) (q (q (q (ReplayFast.packedGroup 6 0xea443b42c19ade1202123c2470f2109d613a89c083c318541238ebf05820a9c0f0446f896e11ba28bc4b10171144622f8ec48163150c05844f3873a037a1f1ce4707c50236411808c89d7061c3b6887f0c71084e258821289d31a6c3b2416f801e14ac0b7406380c62bc226cce4909410f4e4ca83d284e3147426c4247848e09c2271ce971d32246474889971c7d064e0c98afa89c30e8c1ce898683e32bd40e1852503e10866292821889a320c457d84c315f903ee07d8afc899f0aec20044cb83a62bda260c2910e9112fe20b82bb9ca6396a0bdc2bb02f512ce3ad83870c4501b6359806c85772bec1f282ba894b0e742a186bc893b0dc448c449993422072018caf703a61c240188824835705fc39d8b010af606aa016caf5148200b2029c61100a50dce1b988e11a6a055224bc475152211aa247c5930b2e0fa2243cb0110d222ca240c91710ee0ef423ec3a9086111ee5798cab0e0e16a223bc95d0d5603ca238c8c90d560e0222cc66f1375114e1dc8280836706cc57a444587561c7a12dc599046a096a218cd83119110ae57c8d85075210a66c689fe81e703cc4708d35139910362068afe84c30ddc4a282611a3d10364368aa1090210320e6c5cb039907f61cf83ab0b9a1c7c0fe442393a613420d7c2bf035d105e73b88e4882739dc4db44019cee17720afc7c702bd0fde3e38e6087e71c8c0af43e38e4639821e2cda509490ef66d2892684cf099c6bd43b184ce35f2005c2670015071e0e38d7a8757071c6be439f838e002a1ccc6190b5d0e0630c85b286ef18646bc4373878a16b21a4c3c5093903ce07985ac820304040c3413b82762bc2151c2a309650cae2008b00837b06f458142138716084a0e7c2a313e105c60e78170864b1164581412d825a2c0a191c51916050c6e4ac8afa811711c404543158c5e2c02188c5d11605081e1038af0807b26f401e42f791ae14ba16cc3bd08650b461748025110d0b3e44b82c991ce123a0e6c5cd039907f64b181fc839b07340fe42bf81e61272127caff059a093a073caf91b0a0ea407342bb868e0c4214ac2671ade002c6bd85cc851f127c2b74287806a1b92140c9a10d4e0382121c0130485082e57b81b9033a082a13ec6b315e5025e00a800d12aa025a123c6151021063601a8afe812b02540558407048e1eb20b8c171031a13242ac427b937a0f8a027c04f009a14ca0f5c1eb160509c674886150b3502b65808a91139e02b40c58bbd0f8909a625b827282432bc4306812084c31b4457b425f85fa1a9c169425d9596240212dc581097a15c212cc63d1ca617e2127caff08f2189a119c1d30b1d088601a8af681372bfc04d83b08437070c34b421987261442108c38b03a6084a103c6f308610816520811283ef149c28d852516022bd4417868e83eb0a5457c41eb897a00ea0ccc51d0331079e7298afd02be1764490872283c31d3c26741df8a6e145a0e6c71f12c506f646a88ed15fe16042354199896215720c2c8d31601060e43f858682ef0974176417595ea18042c6417395fe102c316415f8baa394c72f415d8a861aa20aac3c50575054e5808869144a03da0a7cd3d12b903de07b8b0082872c0c202846a825b273c237412b95e2113c1bb412993421bba080c87910be161a073cd911b4d03760a18afa81a72c0c124803a816f211c34940a9884e1aba048cd6f0752169a046c65d0da900ae3ea802b0649022e23c8aff0c42237c4c44063889e018a03dc38b111501de2a1838b111101d646f879e80e312dc0ce84eb143101b656587e680cf194c1dc403991aa00e457f406390461cba02ecafb085614942098959031100e647488ed0cf900b63a88af4804b2be4012817705a20b3c16486b5057e00b457880e501ba2bf402e8af3137a141413986a907462bec279876915fe018c5798769137a0e8c2798aff007223b433e403990162c041d1848f033200e457989bd0cea13bc03484dc8073061c57b819510b60c5401c8af480c71e2c33e405d95fa150c57b403d91d6231a01dcb030b320e0201cc195037900b657e802505a200f457d8afd004a1ad4016802f007500b60168afd004a00e44d0803b07462bcc40e88ed0cf900f6139854315ed00ee3368af680731abc57b402f93422b2c47484a8805b2bfc57e802505a200bc07a802d15e500be57e8af709c200d40ba8af4805b22f41d183490a0900960bb8f0716020b3c16486b5096e01b46b785cb15ee3cc45798cab01e612740e38d7b0b9a017425e84c709923c5c35b842907de3b14578856d0e3e2be40128aad17822a9c5598f5d1b0a1dcc25282b30072289c017803d005e017425e8177160200e45138cab01e6131c2648429192a2bcc57887070ada1ad416482d1096e2bdc35b8af900da00946c28773155a3d745e08ab9075226f47628f311ade0b3c15f858106c611fc476818f005a2bf42a185090a4e00ec748806311162bec26b8813102e202c2778675090e27744f040639ca6172c079849d038e35ec2e6871f094a0acc57a8d1f0dae18642d98d350b6e169c3e38e490d86397c42989b71d2e17542ee8604807b2bfc74787a3117a12ec4058ac5074622341a189b30de23a8c1b9815302262bf41fb850f12d500be02e84bd02ee2c0401c8a27059212dc033806900ba12f40bb8b010072289c0368d6f0b9632ac079849d038e) (q (ReplayFast.packedGroup 6 0x2bd405f809481730924129409593422bd42c1836710c6045a049c54300ee09cc2c184b701ae033c43188970305020e0008aff15f22bf4041823f0f2e1e4c1bf8b0308a6102c20484b1101a0f7c1ed8681051e1bac0ca855902fe1c32041cafd0a861a9c0e98517069e127c1d1802f07362c0c295846d15e502066c281a315f101fe1bb86ab128901ae65580f315e61c1c13c8037857e111424a86d11a3e0ddc2154033806e00ca000c0b915f62bf41c480f115f602e423481371606101457e8389000234d407e8d8515f23d7478b8107104601a4798863309e601dc2ae81ad0e96150c5808f0715ea347c74884b7098e1424457820f07de1cec39385210a2a040c69e8af3195611dc1d5871f00d62bec57e84c31ca634d40058727071211a42028cab1a7a11dc1d585cd1c7e174c2ec838515e61c1c2a1820f0d4e208c0cf80ed0106118c1be842f01260eec29f83e7058e325433580b7060e258c318807f01020a8c0ff848f0ae60cb436d830912f6138c75a809480d701ac44783290c9103c62ae8afe812b17840f0406b96022bec31b80e30a9e11d4099885f00d6062c0d0804b058e07dc02982c480032bec05c800115fa0e2407888230bce150c1ec400195f204dc58180b915f6041c411806915fa0e241508b01000201dc2a187f10a1e2bfc23484050a8625f4353882310260c2c01286af03a6118c25b8423115e2bcc041831d06520402000c0b9026e2bf40348afb0712208c08386a71036223c0e9830b160600942a1800106be01e426e83d900ee22bc28785e715ea2bfc02981ab08d20c6c2bb809504550a86581863315f504de35380b915f6041c41187971596206c0ea813706220e4c178413781722bec1118633160102e609b8afb03a62bf42a18b030f2e04b405c8640826f04dc57e8afb0a860e2c28742538616009416f42238f2e2b2c2e441399566159209bcaf915fa2bec2a1807b15ea0e2c33884b70616027c3ee882303a622bc57f81ab0206131c284875304262c040128069041e04dc40b8ac9158a06cc2f3870f0f0a1dfc02982530aee18942e3819708a229540c3839710fe0fb209bc30b15fa01a42a181d3041e2bec03d8af5071619c425b809f0fba092441188af15fe06ac08184c70a121d4c10980250d4e041c11180fd101e1db412985bf113e04dc205857700a60ed40fb8a0b134e1e143bf804b0f16262444d89a5132a04e419984bf0a9d04de01281d306160b7c57d8b010d4e2bcc4de8329054210fc09c813d06560b942a78137092d088e57e8543061601a40e9820f15ea027c3ee882315f606ac081821316021a9c083881b03661c3c3bf888f0eda094c31285b915e626f4150861702720c6c11143ed90f614d45128a230cd20d5c1f6830d136912fe5598028892b251421541079006041a18dcafb07160c6c0c980530bcd088e1118a2101ed0c8e6c685188447088c39d82e501ee1e1c31b819f0455088e0d082230f0d02c61ce80b08417255c209410795fa0c8c581810700d206e42a4820b073a150c0e1850903c600943158814820f2bf4105839d0a862bcc57c8323020e208c57a803515fe2254580802d01fa1cac3ae84b70929082e0dc806915fa150c5798af909ba1bb41918b03020e0ca4265820b038627cc40584be89972be45d185431606208c57a803515fe132c403802d160212c414744cb93420ca426584e108a622bc1b344bf9602114c4048554811b26843538b01011a21b455088d50fa608c618087c509d608c2208c6eb07b50e3e07b84750fe90c8e5658afd0a86041c57c8323100a00bc0d6834f0b922c02191c1b900d22bf4083854310460e3c0e18549155a1a9c0178025069e142458081e306460924208438f8a86208c0168b010d4e074c017834e83830e3c0e044578142186a1bcc9e50a650d36759844b1d690c6636b84928613391c25f41018202062a0d1c9450a5d041e0e9810682c3251448b4137957200a2083c34d020e2c0c54889cf155a0c62083cafb020e01dc57e4107820e0d340dc806915ea1cec57e80350a8602fc0b08aff061210142a58af30dda1ba41948af9026e0c8455c8aad06c504de57a864908ad041e1a6813715f6041c03b8afc826f2c0c5658a91139e2ab442e4107820e201c5628ac915f60d3408281b9104601a457a87f10e762bf41af8543017e09cc18481b30e1e15a425b81370f0a094c31285c708a229541cb887b144a18dc33483f106f20fb41ab81a28853047c4cc410795f6041c03b8afc82db35dc2144107820e0d340dc806915fa058647388eb15ea192439d8543017e108c387876c820f2bec083807715f9041e0838517096e0d3435381b9104601a457a873b15fa0d7c05f81030ad226244c189a5132a03fc12985bf113e226c43f813905ca153c0b0802902da0efc40481b28ad31bb45794565954e0efa083cafb04e6150c57e4103820e040c2a345638f8a0c022aec5430a1d0d360e98afb1602145c1a68afc897f0fdc25f402d805a2bd213bc4c31395041625e8276805b1cec016408d820a040c04645538e76154a275c4b70cb1125619484ea86472c0c4e7832283c33ab40f0437b86f63cc424a455593a61f0a2a5c9d30c8915260e1835e8a8b036c07580ef015914fe0128dae8a6b12c425e89331601129e57c8d850752129a299c9c90df2105a297cd8d0a33) (ReplayFast.packedGroup 6 0x8ee184823a885f2be41d48d851ade32545788cab04f20e0448e8d6f12ae09d407d80ef085d0fa61858350859b0b34234846281372bfc1a5809a86331eac478851282b73254211815b1ade347c1b98d7715ea120418c80ed019d0c666b78c951a3e0dcc6bb8af515e2108c18c848087c30d246b781c71a3e0dcc38f8d7715ea0fa44ff80cf02b6085a193c2e107c1060e57c818303110936193824c871306fc1c4806501f21b9a217c0b7094d0fb657b83ed16022bf40e9871088572bc434d8655161d108e6b78d1f042e108a214c1d30e210d3e34d834f0ec9108e43b84fa830303f40c04403955a214409387ab08450fb657d8af315fa2bdc5808af107da100a19fc33f15e1108e4de88e907ad0fb65788af315f60fb42748afd15ee147c58043bb9c7a2bec7298afd1d663ad4226844712b60eea20ac95704ea03ec07780b7137d101e58188bb09620dfc236840b08120e8c3c043ed95e22c0457b8afd15e62bec1f684039606147c1f284b1074600e424c43ed95f62bc45798afd15ee2c041a7c51f0a86074c1a78bcd074612621f4cd6f122e0e7a1f2c543096219c21e7c9bf123108462588210868f071c15040cd95f6146c1c5834707ca0f3a065c0cd01961a9425743e7847a0ffa04dc46901350906578860d09b627dc16d417d8266029448584348237122c2328462815f2c042588af504821b24057851d02fa15f411e81c905ce046a0e5c1cb0d010eb657886a107590f8617583e88557272429980fb01fa0aac43b426b992a2bc45798cab04d50f2e64a847b15e10eee0fc84e709390ed64fa84cf09861b821d0c41503150cae78b832a873f27fc23e83c48737169c48c435183ba03e41a8431b939e10a2135c70704d50bc678582f107320c6c1f78f2887330fbc16f42af8dfe0aba04dcaff080e026a18ecea3058a3a9c164831c872b0a3c13f42bb9d2e1f3c75382ba8537145427c414f829e0dca124c1b115f209244244109853604221c7c79b0b910e0e759844d06590df6307817707950de675983e11d690cae45c83ef06550dde0e9810486cf14e435e432385061e74191432b8bda0caa191c9810645053e355814e866709c40d3423b8d720e143e785e1117208ec16f832a835f03cc35581ae865b0c2472382c51cb61e942f6828304fe09c424d8f2911721f3c35c82bb1d6a3a9c4ad86ac8163177c35c87a501610cae14183239e520c8c13f431b852e0c6a191c49b04e10c7e147827e85a33c2c168431d8f4a1f3c2f688b9052e3ca418dc27f09360a3a15aceb905690c1e1c185ee85e30e0c78e42df8e9e17ba168c74f1e390b267568ebe858b3aac2f142bb9d563afa156c5cb0b9d0a861cf85cc8017002c2e6429f8b96173214bcf5b0be906967ad81a4851f3d6c2e042839eba17d213dcf5d034909c67ae85c084d32b2c581419589060652125c00d0729014618f8050848309c4580421f896211ba0dec8e90379086e0fa82ac81e31a8c07841c18806070210cc28315f105c61208170842f07d41cc4209835a09a20fec37915f907d61b9837683c7033c26941af835e25720f0c1b9135905be1c285e0820339a408088a3114205ba046c997011906c61688af883472bd43058664832b0e3c2a6418381561d6a0c0c10102ed05fe0e1868082df18dc07b40f18ebe0602023c4c902dd00ae023802a80ff0d2469e80f10b5201fc191413796022a844168637053d042614b82c6819f1b5c42380ce80c72bc434c80eb00c5041e15d84128207366c0fa8d9881f7008c01080fa8203036406d84d081df03b407784d081fb006400d80fa81e306c41b940d78a0a22bc1a784b702a5033e41c81f8817738f44e084a1082502c63e78f5d088102661c5855c812b01fc6c640938b2615c2046c8d504f5020e0e18218805f23544bf40018d4e2bf4041803515ea0a1c000808d043627cc0178b02805b06b40e1802c811f096474b408381061e541948af280c703b403140838002024c3c983b9012a0b2444785830386063c11f80830f2e2bfc45d8b03080a00044d086a7020e208c57e8543073a02c403b88af096e109c047820915e604cc4de867f0c7e11d43d98099118902560418aff01261e5c57c88951601024e57c80010126074c57e854301060e742848505096e02542c1812d00d2083c0f180b8812b225c473872481272c040418afd03a62152041c0830f2a0ca4579408f8212248a041c0931c7a000441180831602023c3c98453101a00b40e1889107722be41118f5d1e622684762806915fa150c06b80f11a421c9c57e85431ca6070c3688af91e0e3a8c7488d3507ba083c0ec8217088a07f4176896303ce22941c285df0f4a26343e78ebd1d5614cc04089cd1955024e000882301062c04047879308a62034016807715f9023e00081d31b0a2be40418b0104463d745818f071e6226847628ea31d222bfc0348afd1ca6150c0498e3d012a0e8c1d0824b019e1b4406b80f11a421c9c1cf8af319561c1c13d80f311da0eac22285cd0ba603f405d8d35041e0f744e6821705da125445283f3070a177c3d2898d0f9e3af475589c90a6603ec15180ab011e325207ec54300d203f41ed40958002020c58081d315fa024c2a18af904462c0c0348509115e025410781e3047a094a07ecaf9041e078c12940f190461fbc324855281af01a410f820e819f))) (q (ReplayFast.packedGroup 6 0x2bda080caf516020344520813081c305240a083a6815b195c1574039807202b457e80cb15e502b65788afb15f202b457a803b15fe19cc34e869f15ed032e5788afb080e2bda01cc03b15e22bec4d080ad15ea20bc57c80411602099457b8833120619cc3b0812115fe07ac57d8b01059e2bc44d08af50c1a20bc1378af715e626f407084b713a6032c01c883e81c32bc43828b0115ea20bc39d8a41034618dc30685471342199c0a98a9b153e04ac1aa877910f605a421540cb81522bf2056caf715f20b9c38b407f96022a8403f40a981f203d4054407f9602235443685630fa501060208afc80c33c1c08b8b0080832bec030803b00fe2bd40208af280ff2bc457d8061135600ec32e8af311aa1a6c366868303922c04550886d04621f42030cafb15e22be403080cb00c22be457d80ad00fe00ea065cb0101961a74353869f15ed032e57888e909622684254823315ed01fe5788af700fe1a74353869e80ff2bc44d083b711d2032c1c7406195f22bc457d80ad13423b147488aff007638f464a834915ee34d42a1814f07560a8407083a3112e3cc472983e516023c1c0f58f1707de018457f80ad15f62bc457c8af701c20e8c0f5803b07ca3c1c5808f310a8626847628e910386240c06b807f02322bda03fcdaf0e2e0be4579866b1d4601fa030caf51a3e0994417860d0e7629040aa81ad0e5609bc2b3890301ae12dc6d78121083a0aa45798cab0202251438385d9117e134c1c2896306123a8c030427d87de2c02070c9a10502038434e869e82232bec0888af0823708843e740bb8ae6164c23540ad95e602ec57b854315f20e7401d8afb15e209d427981d307ca19b445784b7098e27a40a9806313421a1405640938ae6024a05dcaf315fe22ec5808af9080a2bdc2a1839d00762bec578827509e60c3c0e9866d07b222bc25b84c713d21adc031825313421a1431f8637092e03dc2c988630102046c171408195e22bd42c18651067d01fe69a83cb195638f464a834915ee053c1d582a1088a174c4b183f3070a3614578870707de3c5c03f8af71c7a1b4404083091ca6018203fcaf51a3e01fc20e81ff1c8e02ea13ac69d0d321a7a088c6090d0e04442ad426f95e2194419d426584ca2bd2114c6150b7508864cf82c882330b9c08c417d8a7e216208cc025110d045e35c89ef02f9018603086950161018671e8afb06120e0c058403b80760724173806115f202e457b40bb87ee02ea077caf3137a19fa030c03b05ce018205bcafb15e21e9c44c89a10c1a1fac4368a4113f60eb431b81170c761cc4241406195ee240457c403b80c202dc01d83ff15fe03bc08c40b7823203bc05b412f896e0da205bcaf102322bfc3538061007634d457b836111763c1c7488af5104e0fb457d8c951342048457c85930b2e3a8c5798cab0e0e361471e83491ade0d1c0e38d1f0e3e174c1d4815507c20fcc1c2821708e226a418482c51c8e3cc457a8e531cb6074c05c82e105d60fec4ab8e971d4e0b24153832b13de278c2268613019e0e6a01dc11900c203bc57f80b7097a00ec57c40b795ea046457e812f15e20fb457d8af502322bf457987071a3e325413c8cab1ca60fbc78b89a1104e1a9c0908ec51e62018471e8d6f15fe3a4457b8d35080e3c1c11083a907c23a8c45280b684432bf47488d6f042e394c7628e3d0692071c38f8d8308e20f144528ea3016d03be57a822115f902de11489c9061203ec07780b7039d08a671e83491ade0d1c0e3871f0ba60fcc1c28afb01623acc22680cf04de0cb2097c03515ed046609783ed02322be45788aff15ea1e9c039869f15ed04be5788af507da046457f87a7074604bc25e868915ed04be5788af30e0e3b1471e8c95069235bc0e38d1f0e3e36bc4b18af507da046457f8e53114a2bf41a385d307e63a3c1c280611a6a32ac10b84230556391c72d84151d2e12ec4e2812f1d463a9a097cf311e2e0fbc25d87cf0bc20b0c2f6832282332bf403081190cf6131c26486b715f21a7c57b40bb87de3c5c13a80bb058a02c43d284bb025e0caa0bec2a7065504660308afb15e23b145798af903d63c5c0be88ed0932394c1d18e3d192a0d246b781c71a3e1c7c6d78963114a0fb41f78ea315e21c1c1a385d307e63cc40308af515f632ac2118e47076a396c57b8d3507ca10547838107023105f60308af915e22bcc762858115ea11ac1bf85930b2e05f42628af682fb38f464a83491ade0d1c0e38d1f0e3e174c6d7896307e62bc43838cab0846391c1fb84cf1e0e0fb40f583ef1d463c5c34d8afb13423cc457a89fb15ee1c5c217810701623acc75a844d00aa05dc0da87c904521e3a08cc0b11d66113425d8118825f3a4415d41199d220cb2030caf5086a018457f8afd006a2bda030cafd06622be4579843504fa0fb4202858115e22bd4413841915f618344d08335024215ac4fd863715ee1abc2af8af706162ab44e78af5104e2bec520860d137a23a4167812305ca1cdc1aa812f0aae05f42b3804b00c204640da878e8247113c091890c886b2bf457c833115ee1a7c1f480f501510cc657c8af107da2bd420c8afb134229043068af30d3613a453a8a6715ee121c0e984c506160904090812b0e6e199a033cafb15fe0cc4033441995fa106428f8af688332bcc57b8afb15e20d3c57e406795f62bfc20c80670f4d) (q (ReplayFast.packedGroup 6 0x76a0c2cea30309078e1a4807f07560a840a985d312c60fcc02c817f1d663ad4226830912b6078a102c8b9038a09c20fac94d0f1906ee0e783711c9206ea0a7c349029e2bda0a6cf2b0299076e79584a2834b3ca40d241d59e5209ea0e2cf29029906fe7868f18836f39241fb41af9e620a0a0d6cf31052d068e7988358833327d4162418588020b120bfc385058905de20085e082a707d445f4147928a22fa0a0c259082504ee12c8e988263255c74c40cb81962bda091c5ff15f90336066859c82330c645814117801e092a023c017008d044603f8d350b52098457b89170d56085a083ca89154a2a1a081c10b11ed04061d08afe81a32bd4303878281972be4117830b033602de002875b155a0e1c0a240b187460e4c03640319ade2bdc64a83491a6a053c6bb8cab079600c2056c78d129e1072040c05f106d01fe0d78af680cf394c0fe40418c0e04aa01dc387043100e658189cf05ad00de64a8af115e632ac383838080630b043688422805b00b41178af8805b00c41f68af115f600b458189cf1596100c579403195f238f401d80811b5e2bc468f8c9504f232ac0ad8e4715f600b45818af31e621a6c38383ed0062273c78b83491ade071c38f89631ca6229457e89a115ea29043068af71a6a1a7c262807f0af202dc05680a51d8a144422a80730cee051c099812b08661cdc23a810080632bdc57c8af100760fb40168b0301022bd457e8af315f600e41a7806711d226840e98daf1c7a32541a48d6f068e0aa40e38d1f0e3e258c1f98e53114a1c1c6558423076a391c798869b1d8a0c2c262824113f62bec578860d098a0cd47298e5b0e0e3a8c57e853b1c7a32541a48d6f038e1c7c4b188a507da29045818d35006210545568177020e177c01b81230dae26fa01ccaf715f21a7c01c84610d1100de58189cf1ca638f457d8c9515e23c1c3d28041006e3a5c48c8e911cce39a446c8a8f10da14b4102841a815b396c71e8c95069235bc1a382a9038e1c7c4b183f3099e10540838f0707da0fbc0568f0716060fb44e783ef1c7a2bec64a8af11d220c7446c8a8f10da14b40db82051d32134420e83ce815b3a5c18e40419d4e3c1c01b804107761e72040caf705ce072416d85e880830884020403b95fa00b45818af115f600ec57b8af300ff147c1a7406383ea3632030c69b15e500ee0168b0315e22bec5808af700762684548806115ea20bc39d8a4115f20c2c12f81210ec2068c38c406195ee2be4173871480831f3c178403b83aa06fc13240398fd21a7a01bcf0716023a641108ea70f9e0bc43ce8695045100be0568af0805b2bec01d8041007200b456584b115ee00bc57f8afd01962bca017c41f15fa05fc57a402d95fa2bc457d803b00722c04017882315ee00b42a1850507460e7401b88ed09322bca01bc03b16022bec5788039008200bc2068acb0b0213da017cafd00c23b1401d802f16022bec25b8039008212f457880db00fe3a4457b8823005a3cc45658f070a862be47518af31c7a2bec1678f1715e22684369810301b61c1c04083dd02ee32541a48af71a6a053c1d582a1088a174c6c28cab0796018c01b895e80c32bf4020803b005e2c0439c8afb096e00e425e8a2701a22bc44b78a9b01b601fc74882cf15ee000464a83491a6a053c1d582a1104600b47988ac9158a2b2c4d081031c7a150c57c8d85088a174c7518af319560f2c3818707010200dc26683dd07e605dc1c285df00c6391c18480611d4e3a5c4ab8e531cb5018e57b8c95069234d40a783cb15e22bcc3838cab04c236340be8876805f2bf457d803b007204640208ba7005e018c565837f0812102c25881cb15f604ec0ed841080c72bc44d0882315fe197433988d502162bd40cc8390805f2bf40588c9506922bdc69a814f07560a8401d804100720464762814115f22c0457d83ef1e2e2bc47838f31174e2b2c4d088231c7a0364076806302420ecc0178493195a2bd46908e910b521b440fa88bf092a05f42e983f31d46134c11d40b195ee00e40208afb00762bc441189a1174e02c41d1811702622bca058c4d10072010408c8af7069234d40a783ab05422bc401d814115f62c0441189a1174e2b2c71e8111076600bc0c58e9110d219dc57a8d210da205544a288bf0ba612541f9838516020fbc78b8ec51c7a3c1c7988e53114a272475180b082832bec5808af1007610340208039159607ac57c4119807201045658afd15f600ec08c88bb15fe12c40a080390d4e2bc20a0c67315ea147427e81c507b5046608c8afc8263018c1134119807200ec57d8b0115e20e744118af7005a150c282839d15f62bc4580882315ee00b42a188af15e6018c35384b702a61b340c54117960200b42a180d68073010401d8afb15e200e45338a75023204c42a2811715ee215457e4131826207242a289f315f904c657a882f0c1a1cd40808afd02822bca08ccafd023200e40988af302832bc457d834f15ed046657e8af902322bda098c03b15e204c457a882f15f2010401c8a7515f62c0418a8a410e7621a457b869f0d3a26843b081210346062a098c1c9026227cc57e413195f2010401c8a7514ee00ec57d814102622bf20a0caf715e207244818afd0e2e150c17c8af315e22684580836b09321b3433583a30772062c4578869030904c657c8af7023302a434f411783a6) (ReplayFast.packedGroup 6 0xcc57f803515ed00ce071802909622c0411184bd1e2e132426384b7012a3b145788af30e0e347c64a834906e60eac6558153137a2bd401681ab05421a9c411803907162bdc2a1806b00022be46c282b3015a018c05c88ed08160b2c216861707be3a8c0c78065017e083c07b82c1026600cc14e830b0fc6035a05ccaf5005212c458084bd15e22bdc00080ad0a86088c016838b0172074c28440e381c62bda05ccaf9005212c425b8af5005a06ac29384ff01720d8c1708257014e11cc0ca40e988e6029a04ac0e9005212c458084bd096e00b4234840515e22bd40d58af70002025405280ad032a074c05f409595e22bcc57b86a715f2150c0168af510460e2c140809507b103a657b80e3805a0e2c11940ad95e626f457887030d4e289c5128637023a113c3038841040d025601484b1160218dc57b84b7005a11a42028af50356149c27f819504ae02e201cc039005a01dc57b404181d2010201ccaf115ea20bc014802d0072038c57b821103a6018405f8103005200b41c58af70cda131c0e982111e0e2bd407180bf15e2018406f8d3503ee1cec1f7882f1a3e2bcc6558707012a1b340868847044e38fc40b8af91b0a3a440ff409595f2325468f8d3502aa2bdc5788af5105e07dc016838b0052037c0e985430cda131c57987071956051c4de83771e2e084478380e3017e08f403083ef00720d241b983ab05420ea41858ea3026e2ae45538ab31782252423f81bd1b0a01ac762818f00ca0254159820f0e9a067406b80ef0cde19ac0178459101624f44d28e3f1d2202b40ff413795ee0c2c5788af5105e00b41c581d30a862bcc4de8061026e067c337866b04de2584034824b126904de0fb8ea315ee0c2c1d48c951a3e34d40aa8af115ea20bc016838b0052037c0e985430a1219b42638af30e0e32ac0a383771e2e084478380e3017e08f4030873b07de00e41a4837307560a84261863706da03dc54f8a9b0f7e05240c5841d043627fc15981370c1a38fc1f981a515e62bd4578881710162b240d98001103e0d0a0d2cdaf13d2134c76283e304760a6209bcaf515e2151c17f83550ef21d9c0b486f082072bfc32e8aa113362354089810281af1424783873b15e218dc09b836d01ee3a443db87bd06521bec1f783b30316035c42f8e3f030e07d432281a4849701e450441ff992a05540a383a9043627fc151830907c60d241b983ab05420acc1f9802d06ee3c5c0e98daf13d207fc76282bc8293001443e814900e222c43ba8387114d07de57a80e30e7600e40148af1105e00b41c58a6714f22b1c5618af70422074c2a18061017e142425c8a2315e607dc578848904b219aa0fbc76b04be0f4c0fb40e3805200b4580821115ed00e6016838b096e19b457b402996060a9458089cf06222c0c1528b011522273c556802d07162bc44748039158e2b0c11f87990f6a1ebc3d88af915e62bdc34d89bd03d2074c2a18af50a1222bc14080e311f200a41f8887f04950a961528af684df2bc4075826e854b10a40164265805a10a403b82a515e906160c2822104c90b3e72981fc84630a9c11841d5841624840a041998d721f3c45c81c504e209fc0ea85ed0f4a061437c8198834f0a240a989631d4622944e481a6846317b44f7823084cb1e943e785ed046322e40d782308347068c1bd827e84630714138827e834f1ae43e781a711723c8c1cc8230811f25040478921126d00a6014826513f90b264bc8b02817702ec58142c581662c320fbc60703ed06c60d88af6857701644eb820485570fbc0e242998416085c15d42499d4607d2102cf1707de081211bc20b053205020fac3f3055506c60d887df15f106c60d88b01046e2be20d8cafd08522bec57c81d304922c0c0d881f515e5097617e87d915e507d618582e905ba097417e8764815b07d4056423784922c0c54888e9007208dc192403996062a4401c41a59b5e21da08dc185023500ae57c819b09ca00aa08dc7a5126e046c0d242ab80b20c2415542bd811e136415e42c195ea181c34542bd84420aee0c28204815302a404c8338834b22e416f81a4854b2bc434d8b01005a0e2c547899b0c8604bc262891084fb0b4413e41a5838a06941ca427d854a0aec78b835d04f90aee18382ba854b26042f881ad04fe0a3c0a6c1c5029a0a9436542bb835a071418f42b7896e273c33e42af855e00b20f4c30b03d2009442c42af871604be58081d3017e04bc33642ab8d720812154c8b903890a0657886070501081e3348206854b0fbc784400b8512002a14bc26700150a260a783b0850700b41c9851506cd015602a834d0f910a0638082fe8453058428c8431077906d60da822884f70c9c25a41319d4604c210bc6b9044212ec10b41318262088475382a484f30744165426f81b21fda132c11f056d098664a8d35029e2bc408883cd02c1051e1a4807f0756051c355815282132be4163819102120a2212fcb010e762bc4417854d0cce18dc303820684b31fcc334424b95e220bc1b584850fca061a047c4d9011d090625d81768477394c36c42299d6a1e720d3c8b90be206bc0d38271038a28a479241bf845226040e281a304fe0dec79381bf138e0af2118c1c503aa0cca113caf1105e244210bce91126d06d63ce82291d6611344bd81b50fc1025603f8094840b1f3c16185ed035e081413f41db9e4e)))) (q (q (ReplayFast.packedGroup 6 0x2ec2cb82eb05c2015475183fb057500a60e982530e2d004e0098af70fbe2be2009caf715fa00a400a8013001a074c017833d15f100be0e9823d0052103c07a8013001a00dc016839301322bfc2c08469010a050c1668729053602ca014c02f03a600a422f8afd0a86015c01a804a80532bf42a18057005212dc357402980a608f401b8033005e2354578899b15e626f40e983ed005a16044a482b7084a03e40218337005202fc01e4053807208f401b803303a62bc4030802f07da2bcc01a80bf009603e421382b906d22444029405783a600b457a8043084e020a029c4c515f1012e19c8af8807b044c367402f806e074c11e802d072600bc5788af315fe10142c08469010a252404083e70cf6050c21284c7099203e4021807f08c60cdc0258aff005a0d140e9805707da0adc01e81d3053602ca01ec437014a02840c481a115fa04cc0c781d307da00b457885430aee019405f8053075e141c505844f007a161c09287c080972bfc2c08037047a050c0168393080a11a4231808503a610ec14d80b2806f00bc1f6802d139e00dc02588ef05ee1d0c57f813308d205ca025c03701ea065c00a8013001a2ab401681d307da273c11e8393005e2bc45798af9061609d409f89db0c962bd417c8649012603c42fe817500d22bf4412835f0a86027c3e0804b031623a44de80d6812700dc0cb8015001a03d457c813f0026276c57a81d30c962bcc207802d07da273c0c388850e62024c405883b10820e9457f809b0b0211a412188e902e61ca41c38835071a041c099895115161932049c197002a003409f864905f208b2040c06115e1011e0408188806f2be457e80bd15f20c2c0168afd03a608f41c984050b0211a401b88e9008e220405484c70992157c21386b707ea015c0328457106d011e57c8afd005a101401b808508d216041878aad03a608f457983a7008e2be42028037005a11a4187830b155a074c1c9802f15e22bcc07c805706a2192c4de846315960b8449a848b10de0e1c09a843d094a137c1fc848c808f109c1418093014e00944848901161a110c21b872904aa011a05ec03715fd02a601684690b02101457e830f047a0e4c00082830126070405386b708b605c413d832e814f074c01683930c96118c24587c8806f00b40e980a8805f2bdc01780bd014e2bfc0168037060a010c57e803507d22be203fc38915f9010e07c8af505ce045c02185610406117201bc6af15f900be01b802f0192031c06280c3017a029c57f823d005a2bdc18185410ea609cc26386b705a6026457e403795fa00b428a80bd074614dc284402f95ee00bc05e80a715fe08f40168037017a029c57f823d005a131c26486b700fe0e8c26384c90d6e00bc01682e10f92119c231848b15f901fe16a809915f900de57e83a303ca1294484843d08ce122c06a8462805f02f40538aff074600bc6c18af701ba00046b78c950692071c6558af115e61c1c03f871f05420ac434689ff0566029c57f84bb1d1e08f41f683ef05ce2bd468f80371352057c06f8af1014e2bfc1f688d9151e0364258899b07fa036c57e40df80660d6c7838ea31e2e016457e8e53006a07f46d786b9116e023c753823081bb03743368afc81bb08f401684c709921adc16a809915f9036e57982e715ea0be401482ae81b30e8c3368afc805f15d405e80a715fe08f42c98571098e132435b8af7005e0ce201cc0d9007102f60e98af6814f029c0e98af6814f2bf457b83a3005a11a420280bd098e132435b8463091612444b9896d0b02021411e89490a86142414d8af9110e0c2c05482e10f92029c09a844902120e1c21089350896282c032872881af00b4578819f01de09bc08f81b900d2092a05ec8a915ed02ce06080b3017a0c0c487402981b600a2056caf9075236146b782bf038e039c056407d80fa098a05cc1b1000102b6079816c812f27fc27d40958afa025a037c0bd01820b12020caff005a198c1e082d880732bfc46a8af113360fb407580ed020100ce25884fc805f00b404c8afc80530104578400180022bf2013c1eb040900060168af700ee2bc40308af5000200b40148af704222c045508af10cba20bc1c5899b0626042c09786ff15e500067488aff15ee150c014800103a600b41088b0115ea171439d8af1105e347c1f78f071a6a0e2c5798cab0e0e26f4013819f0cae03bc01786ff0cd609bc0dc8e3f0a0e1884034819300f20d7c11581f9058e08243aa8133068201bc57c8d8509ba07fa013caf315e21c1c6558e9115ee150c014800103a600b41088b0115ea171439d8d1f07de3c1c69a8039071619b406f84b7098e009c3df87b50b7a052c12f841d134238fc57c8d8503fd009e57b8029005a2bcc2a181d304222c0457a85c50e762bc441782810c6e1dac57c812915ee150c014800103a600b41088b0115ea17141c5866d096e03dc099850915fe160411e89090e2e095c01388ed037a03a42194027805a00a40008af704223c1c0e9838b01be19b426389e91d8a32ac6d78d35192a347c71f8af115e61c1c57a8e9115fe3a8c0f187a5047a1c5c12b869f06ee3c5c25b89bd0a862c042e2873b0072130c30b81950f42009c06e8e53034d000601980ed01b203ac57886a7005200b457b8377000201ae5788af3137a1c82019c033005a01dc57b4063939224dc0c2403395ea) (q (ReplayFast.packedGroup 6 0xe2c2928550810b055c363810e800f0a3400340638bda0aa402c404795fa0e2c023405980c601640d6402b80562bda014c22f0051020e072825c810316642d0407f80160b2203cc4bd0016034a013c027024d01a603487ba80eb08f400584f680e301a4057404f85f2013a031c06304fd01b669a80b9052901ae69a80b91ade099a034c1b10001019e0008d6f0692071a032c3ef07d9018e147800b04e101861328b0280bf002c0cc405d8016018a02dc00b0531016600581ae80af02c4581405589662c0a025c06d160501160458b0280871da4581404180160d9201ec9cf160500e65dc8b02804f277c581400b80162be200fcafb08f20bd400f400b95e600e4578802d0d3623a455689bd15ee074c005826515f9002e57f802715fa002c1c580d6804f009c01c83ed07de3c5c11e801315ee07a468f8af10e0e00cc6b78d35192a001465581cf029e05540b08af50692071c38f8097061600f46d78afd04ca3a4403382a10566057c751817f1d8a00b41088f070f4a17b426189bf00520be434d8e531282023c10b8ea70f9e22e402087010eae06d43658f2703b6068a020c3ed15ee074c2a1802d07162ab4762863715ee0fbc78b866d038a068c1be83eb0eea017c5058070807b2bf4009803915e223a44de869b005a2b2c30b80750e26009411e8af700520be40f48d1f15ea0c2c0e9802707da273c5568c95075202fc01e8af704222bd40cb8173048604cc1a2838701560b943c78321028a062c32480d0807b19b426484c715ee074c2a184c30e0e004c0198d6f1a6a001465581cf029e05540b08349038e1c7c04b87691c7e0f8c34d89bd159601d4748802505420acc0af83ef1e2e109c126806500f20bb4729803d00263b1426c814102ee246409d89c50f9e0b0c2f681be807b36142d3403985d208f40148af6804f08d401382e900522bda013c02715fe096c2058afd011200b41c584bd0a762112019c1b10001009e25e802711522bda013caf3004e2bdc0e98104804f26f40098027047a236457d8997131600cc57b4027917a2bc2010c3531605005600a8af6803f130402e401595f21f7c00a40178032007c010805a802b2bf457b80770059001657b800515f1002e2a18afc800b00141748014800b2bcc00288e900822bd4005841d000a2ab457e8af703a600b400b80e10072058c38880268073010457a800b083a21f40028aad074e254c4a68d471a921dfc3c2884707da005c122803d161e05a4065831a8017005c0208af5000a351c6a4877f0f0a2ab44748ac3158e269c1ab893b0cde2bca002cafd00822bd457b81d31a6a347c0aa8847000235bc144871f07da183c122820d05da002c0168af1002e2c0c00982131d8a3c1c03081051e2e2bcc6558261012e0acc0028ac502ce05946d7815b007218dc09086431c7e3a441244039808232ac0008d351a3e05545818013002e00145628daf02b605940b381631ade0a2438f800b15ea098404b82b315e62bdc0e9802d020a3c5c57e82131e0e3b141f680bf00961b5c3078245041a0bb46a4854d0a621d8c095886b090e3a4471f8248800b010457a802d15fa0e2c5818af7002e08f457881d300c2015457989bd020a0fb40258d471a921e1436b88470072010457a802d15fa0e2c5818af7002e08f4578806100aa2bcc4de85430ce2351c6a4877f0f0a1b5c42383ed041a09140218b0300d2080c100806500d6109c00281828087010c31b80ef0cde05ac1ab893d00b222c2021c04115ea00b457e838b16062bdc00b8af103a6018402a8af3020a150c338804b1a8e35243c285e90e9a0674038887b1572010c02b847f132a1c14012804503a100e657f80390602235404c863715f2015c18589b31279016655c81bc80af05a41cb8acd0b862b5202acaf70dae211c016820d110221f420e806b033e01a441b405395f208bc3ad404b83a612dc139854315f901063688af6802f005c57b403d9a9200f46a3403191d22c0a00bc01705d200c40148af8806308bc57c40279602273c45940178096009c05c80171ade34d4133871f048a083417686d11a3e055414b8ea311d22c0c57f88ed017219f42588f07005a0ddc76283ed1d22074c57a8d6f1956098404b82b315fa150c1c5850900a600b42618af115e61c1c57f80b911d22c0c2c088ed1d222bd44e48e5303fa22940188e3f008236ba029c6b9040a079c02c404b804e004c4748b02804f009c1f68013064a2c0c4898a891516351c6a486d115ea1e1436e830d03a62bc4030801316062ab4016839307da1b4457a8847048a2bf42a186af01ae2be420e8637009500f64dc89c3077d009e05c8d6f1a6a099c38f8245041a0bb43688d1f02aa00b457880171d222bfc57a82971d8a00f4579869b137a262426b8995134a38fc2e98afd1ca6130c2ec8913008632ac1308097114a27240b7802d03a62bf43888f070cda150c122820d05da0fb43688af5108e3a8c06b86b915f2107431b802700970c2c43e8071016d010e6a481391a8d00f6016838b15f9005e00b8af107da140c00987a315e5005e3688af505d2005c4808af8802f00d457e4015845e00a2008c03d002200545818427002e072457e815d15ed00f601e8acb05de2be44808af6807b00b457b807715f900de1058f1707de046a019c2fd0d661c6a017c23d0b0211ac0098ec5110e) (ReplayFast.packedGroup 6 0x9428040059602146c00283d0800f0004009800703e2012400e801b00322bcc359800d047e004457e80470716150c01a83eb1102025c4d38aff005e017c49a8041001e0e1c10c828b01820a4c00585ab06de094404383410eb210e428a806e8017002c2d24013803a006c00c8047110213b4053802f00be00ea003c00105e608940ac8006801f000423c85210b120bec1e480b509ad00360218b01043e2bf42a181d30c3900260008011002a260c26b83a309590016000834b031a07b2000caf315fa0fb400780391d22325469a814f15ee00046b78067053e039c0068af9075227fc1598d8515e21c1c016838b098601dc57a8d1f02aa02c40af800515ee074c00440059b5e001411781d3094e1a7c38881b700563c1c4e4803701323b1401789bd00e632ac43781bb1c7e24dc13582210262027a004caf7005a1c44783854304e60e2c28483ed001e00e40008d6f00ce0a7c073800d15f20ea44ff82b31a6a053c03b8d1f02aa02c40af8e911ca607f404c802500be014457884c3005e26f4013822f07ae38fc36c893704420a9c6558013123204c402d8063048e3b1457b8af90336000427281fb1d2200b42618d35029e055405886d9126e185457f800906f20ad475186128027347c69a800115f236145788707192a0014048400f95fa00c4000806701ce003457c83a913fe00a444888771ade004c0028d3515ee08fc38b82e71a3e055425381b7053e0acc0af81d30d3e3614016838b0986150c38881d500563c1c059805d19563a4449b8221054e018c0078130806300a444880011ade004c0028d3515ee08fc57c871705ce347c0aa84a70752003443b8e53128100a60088af715fa150c01684c3071600046b78067053e039c0068af9075227fc1598c951a6a053c01482e71a3e0554058815f15e208bc0e9800507da00c47488d850e0e36bc34f82cf01321c440158f07195606ec49b8221054e018c0078130806f000403380e7001a2be41d489ff1a6a053c57b802905ce347c0aa80b11ade00146d784a7036e0a7c159815f07da00dc729894080572be457b830b03a600ac344405b805a016c11c8058807700ec49a405f80160c5a01bc00b006d0176005806080b7002c13e40578016015a02ac00b00a9014600581188097002c025404580160c92021c00b0259009e00580268083002c022403f8016273c581403d801607ca01cc00b0a0500ce00580428063002c294402180160082017c00b00610096005803c8027002c01c4011801609a2007ce53000a2bc438380011ade00b464a81231116347a006ccab15e600046b78c9515e21c1c088400b95ee074c005800f15f22bdc012830b0bd5002e038803f07de3c5c57b801315fa150c729801115fe00cc57c8ea3075201ac0738d851d220034783806d1a6a35bc762802d029e0e2c261868d13fe0acc0f3807715ea347c0aa80b113ca07f4054805d00be38fc4a08eb31d6a11344ad80cf094e02540e987530536142400583c304f1002e005802e807f004457f807915f1004657e8051007e38f47298013006635bc035800f15ee00d40ec871f1a6a348465589cd15ea1b440b0839f114a01b42e981e700220a1c2a183a315e6142446a89bd015e00b417a84bb001a3c1c7628af90162010436c80fb00b50146028803f1c7a394c00980331ade01ac0078af7006a076438f8d351a4232ac4e68af50da205841cf88a500da174c0f38af311aa26f4057802d05ea12ec0068f071d8a0f547338af901621b6402dc20b00b5014601f8e3d1ca6004c0198d6f00d6003c57b803503b21c7c69a8d211956273457a86d102c20e7c452806d0ba6079c00882870a860e8c57985090a46077c46a89bd015e00b417a84bb001a3c1c7628af91b0a02c4028817d11921b6411b805b81360294050404180660bd457b8235041e1c2c314403f801e2bdc01a807715e900460078af7002600d457a8af3011a01dc57d400f801e2bdc016823d10922be2007c0051b5e0034783806b1a6a2bdc00980331ade3b1457e84c30a86003c5788c9500ca053c38f81cd12c601ec1bb8d1f1e2e05545798cab04521c1c0af89bf036e394c4a08ea300b5003e57b823d10922be2006caf7001a00b41088afc801b00340088aff047a0102006cafd15ee150c25881d7001e0034354401195ee0044016821115f900465798afd09622bdc03f8af7002600d457a81ed002200fc57d407f847a084403f88a90e362bec47689970105010617484b1008102ce1208098816335bc57c8d850752023a020c0330146232c02040ab95fa394c0554095804a36ba008c033096202540084059930217c40a68058815f054410e401183960042055cafb1c7e09da03ac2d107320aac02c407180e201d45808afd04222bda03ac0af15fe02ac580857d07da2bec4cb80b1047a12c403a88ed15ee06a44548082816302bc57f8afd006a2bda057cb01096215f403a823d08162c0425883ed0066028c05588cb0082077457e8b010962057457b40ab85d20fb2054c0131d8a1b64299805d0302017a053c9bd15e5026e04d8240814b3a8c35c40a18f9e027e15380639e2e2c0478383ef00c5026e11a841704163a3c07d80fd09e102667488ea302fd023e346808e812f2bf41f5861e8127028c2c5884d09aa05ea047c9a9000a2322045c26d049d022602682f50386))) (q (ReplayFast.packedGroup 4 0x150c17689bd03220062002c00f000a32ac05c80ad15e63a8c35c8009002200e2004ce910025001600287cf1d8a1f7c00040058586002c00280010fbe0022002c79d000a3b12005c001000602e457986b3001a08fc008805900ea3c5c783853d0956146c005802f137a015c01c8045006601042858aff13d627b457e83c7009e024a007c00101722bcc006823f0022347c6908015001e2bfc017805700662bf400f803f08ea00f2009c0130fbe0002009c03301550026000801715e6003c57f8e910026018c751804b00663a9c57e8e531c7e130c49b86d9061600040068cab15e61acc00180b9033626f401784791b0a0ea46b7801b0012347c079808f1a6a273200dc23f0eb601541c3813d004203fc40184ee802f07b40318001033614f405c81ef15ea05e40e182f5009a149457986b3001a08fc008802f137a015c01989890082143457e8089095a12dc148809d002e021423a808103c20a1427a4019800208fc05c802305d2074c185880300a601f408a82148027000457986b3001a08fc00889bd0066010457e80cd006a2bfc051858b00d1003e01a8afc801700040f6837515fa001e0008035011500163ef80008007000c1858006800700040f8801d00360064001819d03362bf4023838b006a0fac44089a715fe00bc02f811f000a) (q (ReplayFast.packedGroup 2 0x2be2001caf3000600cc57d400395f2000457986b3002226f40208003160207b41ba800d047e2bf401a800715fe00cc051858b019a01a2001c0b91ade32ac15f81c701ce2bcc1d48d85055a003c05682b3000600140088038800b3a440f380130131000e00284bb00022bf40068af315fe001435980030146) (ReplayFast.packedGroup 0 0x8af9000608bc4248af680072bdc00080030fbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000004040000000000004000800004000000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000004040000000000004000800004000000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000004040000000000004000800004000000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 86, 107, 122, 174, 182, 206, 215, 219, 231, 234] 0x48008804000004040000000000004000800004000000820000040000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
    exact (j10.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
