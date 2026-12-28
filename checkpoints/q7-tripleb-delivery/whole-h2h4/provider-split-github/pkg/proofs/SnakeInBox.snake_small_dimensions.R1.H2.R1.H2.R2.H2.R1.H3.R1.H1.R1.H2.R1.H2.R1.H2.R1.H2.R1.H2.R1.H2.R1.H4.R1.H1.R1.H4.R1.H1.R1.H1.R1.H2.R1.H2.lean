import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf61cc35863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4d88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12589a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbcd722e2)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5702e)) (.fork (leaf 0x15e2b45582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1308b0)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1de39c578a7)) (.fork (leaf 0x1722dc53897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b9370)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a804)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ce2bc53827) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xecdd2254)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x123816)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x106e06262)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdd5b324a)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x79072)) (.fork (leaf 0x1762bc5588b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf85e925a)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1298a2)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122814)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc54831) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x103e00260)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe3dc024e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfedf625e)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf05d9256)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x124818)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d4598a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e27c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdc5b124a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10f18d) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12d82a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x104a07) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14c691520))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe75c738c)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcdd94242)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x102dfe260)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e29c4b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe2dbe24e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc658523e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb5d64234)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722a453889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd55a3246)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11018f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc2d7e23c)) (leaf 0x37c3f8600bf1742d85703e))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeadce252)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd1d9c244)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x105603262)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x128820)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xffdf825e)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1962ac45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb9d6c236)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf25dd256)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd8daa248)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459833) (leaf 0x151872))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1be2844f88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdbdb024a)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xf55e3258)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1822e45a899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe6dc638a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121892)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd260)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ee2e45b837) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12781e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f80e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c638a7)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb4d62234)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xeddd4254)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3945686d)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd45a1246)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x132834)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x143856))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12689c)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11e80c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c63867)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe9dcc252)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x131832)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe45c124e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120810)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xff5f725e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x1d22c454889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf15db256)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd7da8248)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb224a)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x6b056)) (.fork (leaf 0x1762bc558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf75e725a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe7dc838e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1035ff260)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844f821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc758723e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12f8ae)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce31c53867)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110a1f)) (.fork (leaf 0x1622a452889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12b826)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd5da4346)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b414)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f2fc)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45582d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12a824)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422644b889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xe5dc4250)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1005f93f0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbbd702de)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd9dac248)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc51833) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1338b6)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f89b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdb5af24a)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbd5732e4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xf4de2258)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe6dc6250)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a25449815) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x101dfc260)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb4561234)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14785e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xed5d3254)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x123896)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x107607262)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b3364)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e23c4580f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc157b2f4)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf8dea25a)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c638a7)) (.fork (leaf 0x20220438841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc758e3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe95cb252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x103e003fe)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe3dc037e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xda1341680d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xfedf63ea)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722c454889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf0dda256)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x124898)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdc5b1360)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6a054)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12d8aa)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021f43d875) (leaf 0x13783e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe7dc8250)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xce595242)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x102dfe3fa)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 23 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe2dbe37a)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc6d8623e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12f82e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee39c53867)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a453889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeedd63aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f23c)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb255d2b8)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeb5cf252)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd1d9c336)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x105e04262)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1288a0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xffdf83ee)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba56d236)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x87)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd95ab248)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x133836)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdbdb035e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x6604c)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf5de4258)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c718c7)) (.fork (leaf 0x102a03) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1822e45a839) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe75c7250)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcd593242)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1025fd3f8)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17e2dc59837) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f88e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c63867)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb5563234)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622a453889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xee5d5254)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdedb624c)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e88c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2402803004003004)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12e82c)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c53867)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb155b2b4)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xea5cd252)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd159b244)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1318b2)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe45c1380)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x16626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xff5f73ec)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb956b236)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x85)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf1ddc256)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd85a9248)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x3b83806e8da1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb2362)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x72064)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf7de825a)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac738e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x129822)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x1035ff3fc)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d638c6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x11b806)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a452889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12b8a6)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd65a5348)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021e43a859) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x145683504))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe05b924c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x11620c05803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce38c63867)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb355f2bc)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12a8a4)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd2d9e33a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x106605262)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61ac2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1458da))) (.fork (.fork (leaf 0xda19431845) (leaf 0xe65c5250)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x130830)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbc5712e0)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4d897) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12581a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10c611266)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11de21f88ef08e511d64b486f5117911ce21d8445132220a446044238416108a1f6c3ed132111c6122823f038901b603684c7131506063ca81810f3511be0fe85fb0a7614d2236c9910bf611ae491890c88d3261407b81b088cf17642ef842a88cb26042ad85b488c707f429d85850a6911864c686d70f29117e0eb89e103a111763ce8a390f35116e4c6893f0f29056e0ad898088b319d433b899c88af248c49382b888ab20c441981c688a710441f44413882625344c2442b8f4a10aa227c7e90fc62672225c2fb05c2112615282a7038910b620b878108571ea40e5441d930216fc51085b8866f0c8c19b898f12621072214c98513220fa401b81a8884324d449183f0883f24fc4c6441d8d8621fc41e441b930a06c44e881ac88330bec4be441793161df40cc878087c70a7414c81c487bf092417643d985460a840e243d5850e0a340e443d39c6e391a14fc29f18e50f3e14f8c70879b0a7c63743c9853e31b21dac29f18d5032e0658b86874f032c5c243a381962e0a1cbc0cb17010e2e0658b7e846b08d45bc4389846a2dda1c3c23516e90e0e11a8b7286e708d45b8423984722d6a1b8c23916b10d8611c8b5686bf08e45aa435184722d4a1a5c27715f50d2613b8af8868709dc57b433f84ee2bd219ec23b15b1096612c8ac886730964563425b84b62aea13fc25b157108de555827f046e2a7218cc27f15310c364bd8496861325dc243410592f20412113c2270d96263a176c2f305c10b6627a89650cd90b5e4be803d01750b562aa85bc8597170c2a085a8858b1494293899c857f263c360887f107d016602c81c4857b07ac26084ba8557321464382a98db2263214fcc67000231a214bcb5d0a922d7a0abc15713010a46034806284db20d441b81c684a3258445c413f827e16aa013c261004e09a211ec4db131908e65a781fd16a108d65b68b6f020715844c081030ac62612119cb5d139a2d7a114cb891716088609985811301032e5bd820316f903160628b248017002c59a8b250442002c1378277166a032c5758afb161a002c59b8b15163d088657f89c51601032e5928ae113762b8a005c291019609dc57e826f15de09b456f8259159e08cc1148235047208f4110800b1c8a390c52f400b801629b2110c22114f508f611e8a84847308e45494235846a2a8a114c229156508ce1288ac0819709dc137823b04b2096c5888b1316022bec5758aed15c62b6c5648abb052e08dc1198a9b153a2a5c54580cb15110a5e5558507154d0a4658a8b2284ff09fc54381e7151109fe1198a8a84ef2bc40ff8af284df08ec1368adc847709bc13b823b046e08cc5568aaf154e2a6c54e8a9715160324544427784b62af2137c259159509b6136825b04a22afa136c2591599096e55a8003156d096656181eb15890946114823b156108a611a8229154108d611c8235152108e611e8239150508f611e82511c86390452e4251801629aa11ec22114f108ee1148237153d08a611a8229151d08d611c8235150108e611c823b1c8238fc52d423b801629a211cc22114ed08de1148233151908a611a822914fd08d611a82371c7e38f452c42378016299a11ac22114e908ce1148a7d046608d471d8e3914a908d60058a62846708845384229845208cc71e8e3b14ad08ce0058a64845329cc110c97914dd002e4ba8a6080130024504800a841b0024503800a84170024502800a84130024501800a840f00244fd800a800f00244f3800a800b00144d68006840700144d5800683ff00144d48006800700144d38006800300044d2800283fb00044d1800283d700044d0800283cf00044cf8002839725ec4bb8998839325e44ba8996838f25dc4bd8994838b25d44bc8992838725c400541bf91f2002a0d1c80d00150676376800683371b9c00341998dca001a0c1c6e1000d060636f800682fb1aa4001417b8d46002a0bcc69f001505be2bb800682a715d4003414b8ae6001a0a4c571000d051e2b68006828b15ac00341438ad2001a0a0c567000d04a62998002824f13a4003411589ce001a089c4e3000d04462708006821f137c003410d896e000a085c4b300050426258800281fb12b400340f98956001a07ac4a9000d03c6252800681cf128c00340e58942001a071c49f000d038624e800681bf126c00340dd88f2000a069c4770005034623a8002819f11cc00140cd88e2000a065c46f000503262368002818f001c23580048187001c2348004816f001c2338004816b001c23280048163001c2318004815f001c2308004815b000c22f80008157000c22e80008137000c22d8000810b000c22c80008107000c22b80008103000c22a800080ff0024229800a80fb1074004407b879a002203cc23d000901de11d800480eb08d4002407384660012038c20d0001019e105800080c3080c004405f8226001202ec10f0009016e073800080b30394000405781c6000202ac0e10001014e0408004808b01fc002404380f60012020c079000900fe03b8004807701d4002403780c20002019c05f000100ae02d8004804f015c0024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1a9a2dec5bd13010ae615c898a8d670004359473f907a263a39ec20b129d1bbe00286ee889b083422640bf817e25f2275c1ff09d51cee3c1898a8e731e744c647378f3e263239ac77f1315041608181048e670004107472f8f02262a257c003095d1cb6103881486b70d6c4c7472b83fa03a215bc2b713150aee15d898a85830b044c54579840615e2394c1eb00c502e605c897c817702ec4be40bd817a25f2060c0c112f90f460f3802882bb05744c0436386c6263a1aec35d131d082610483d082b305644c0453583fa14d20d5c1ab130906b60d68984840b001c10241af835e2612393c83f131d1c96420898e8e47210c4c74721841a25ba142c285131109f613e89888e331e6c4c647178f2a263238ac90f13211c4e48989908e1f00244b9470b9216264230ac61513051c1641c898e8dc324544c844bb9222264222ec90d13210fae1f5899088a311744c6436183d612ea1a1c00908a1096e2bf88d70b4d022e1b0808b16862d1459d8b39162a25f406a8b2516522c6412d809995fe0264580408b86862c94370897d162a2c6412d8aff01162c02381cd290ade34aa37dc3010fce0b8a376cbbf0b962f0223cc479131d1bae19381c488670024219845085ab26042e182d48dd3260420e81410b8e072a373c7bd0f862672015c02b03911b9647788c1147622e2355c6ab15510d0e1a18b2c8803100470546e388023822370c343165d1a7634e8ad48d331a6457246df91d2230236ecde511e2379a36dccd9051e336a36ccc110c86304a367c9830c7a150430e46cd9a521eac695407584c201d413146cb800a0722364cc4d03f2312a363cc1f184230446098c0513c62ff2316c62d13090b7e16f89c105d11ade13489b104c90b5e20c897d012a0b5a358c0a1087607620afc15f13011abe48e891913391ab64c78923124e262c111835a8d271e9c3d1899c88a7114c4c8459b878604741c7447b8b0a162c0e341f983f21a4c4c2446583be073a1a4c1df039e0cf60cb819503890c5e18a83170507136428842779302157c2c0426f930223bc232423b859a1eac4c542398506262211ac5990b36071a119c98f06460e641ad40cb83ce11ea062c5950b1e071a053c9850aae18f4318400b84661ab4065823504b22dac11c8349067a002c11d826f04ee2d2c59c8b4d15fe2c540628aff16722b44053897c818b2b6457680c516022cec27f8ae2818b2bec5748af9161e2c7c0628b30867b0cf45848b1516390d2658a8349163e2ccc0058b4c8d5b08a45ca423397522e9c3568b9704651ab612c8b6707120e9c1b8c229172509661b886ad06862ccc12c834916411ab65a48343165a2c945a38b3b13922ce21a1c259162a2c7212dc2371609096611b833d161508de1a186ad0d5e096412d86ab046d1abe34e8ad68d5b1a6457346ab93121aac553849515491aae4c08aa700a22a92354cc59000e316a352cc93000a3252351c9891942095c65146a19ac612fc6b244a7894e263c6ed88e51bb9129e6ed83b31bb910062008e070c2e3812200c98f094e381c2008e04894f129c4c8469f9c4e0834714434b9c5e00247184349867a2c3c1a5869904de2baa19ec3490d3e1a7419e469f8d322ba234ecad113062b4c036897c835306a44c2469b930624842a386148d332b8411e8ae28b7715542dd46978fe61fc44ce467b8002091c33d468792a2235445d467b8432083a339c61b13050de66dc83791b75194e40f865191a222fa314c103047a18a40d4464d919e22fa323c465038d19164c7883f146e2102309c613130505064c08581028216e20d8c1b1130910062008617131d0fbe1f789908c6f13d434485108c43264449f8829121518664108823038d185e499898280ef028418a82e2804f09a4013898f06c60d6c03b805d0391181e1c9839d133518160c48137087e07d40e645fd811a02440e245e7866a0ccc0e24395872a0e7c4cd45e187aa098a2ebc1cf03b2279433645d38efa262a2e8c3ff06460fd22e0c83b131d12164c6879f090a1e522dbc8d711a2236c4c7822304c116d633889828b6736e44418dba8b6320bc45c459d8ba626722c0c5b5130115de0fd811908bd06f660881bd182515d62f185df133915ce37881c6894f381470384a7124a262a2b8c5bd141a16ea2b7c7b90f66072a2b6c6f3106a22ea2b5c9cf02b915a63cc898c8acf20b441581c685030a044c44565978a2f6a2b1c6d70ac31e7c50987988a671e144c54531931a135422e452f8f3e28543ce45278dae071a1bdc37b133514766f782091be1142e4ee81ce890b0444242449d83e61272282cdb91b76223444781ca89fb072c35f878489d32634401845c89cf0b8c4fa82de89cb15fc45f44e399fa3442270cd71040e35ca263ce11098d137e4fb83f089bb18dc4c244db86460faa251c4a31c35131e2518e18898721f443d899c897f20244c644b98af6156c23744b78d1e1a2434b849d130912d628b8a0d0a31051e2d281470b4512ce2a181ca896317cc29a44ad8b8a16f2255c8bf14a622f2254c5c50b9226721bacdb906ea36ea253ce05080e381a252c7b51339128e70a820b1c2d12864ac8972893f1624460449d831a073224dc57f118905860b08980892f16d451285b68927049c0e544878b4628942d04485833a072a0dacc11036a304a23cc6c5123e20ea216c42d1315)) (q (ReplayFast.packedGroup 6 0x124c28b4787898a1e1a43cc63f09a218ca434c09505ee0b92430c5c102921c8a42bc1cd13aa074a423c47f0195210e4c285530c7a18d20a2c16f028a18d2420c51b1426145227ec98b085a10ac26284fc907f10ac0e586bf0e7520f64c788cf102e1b021cdc39b0b3520ee26a836090730eec1c7483383ba07b40e948319316072c21584c50e75209e4c2855f09b225243164407926a101c4c541138c2a044c33946c1931e1d843604825931e151c47287248feb1fd44c24227811e024c0e24225844e08944c5482381ea168240ac3a100720982409c1ab139e06b2408c1c70b1a032a407c5570c6920360c687ea901719c42be866c8b1b16442c681c69013161c2c181c68ffb120406547fb84c627ac13346c1931e1c8c39286c10a8a072a0cdc725033617023fcc81b103a071a3fbc6710b1219b23fac4cd0c7e1fbe26e8a230c651fae04a86168ec321fc44081ca8ad726042b5815a8dd7162446888c4864b0924049876084030c9437541f183e208044cd411b805a024c08d83d08fcb19b40c6868513091f6e0c9819103891f6610d87328faf03ec395433186620cbc0e2416982ca05a40e447d584460ec413047c986561f1e1ff83f48c2f07cc0ef811903b1101e30b8407131d1f0e4c8891f103e11723b0c02f026a0f423afc4ed06c11d764128827038d1d6e2f789828eb336546d443cd9b0a35641e647579a5e350a3aacd051a3d1d4e6828d188ea3337c67a42ab855633223a7ccb519911aa665a8cce8d471aa4351474d982e30aa3a5cc1718611d265f58c008e8f2fac603438b87162f6a114c229176d1b265ce8bb68d4b08a45d846a1973a2ec234fc69f1b7e1d846d3469f8a3a1d846d5451d8d3e14743af8d868d3f1a846cb451d876a0f343ae8d5a876b0e1c3ad8d44870f0cfc3ac8d30867f0cfc3ab8d1a867f0cfc3aa8d06867f0cfc3a98cf6867f0cfc3648ce0867f0aac3528cca85570aac19f8387076a31f2155c2ab196d0cfe28e833f0ea2310a28ec4b10e9e30b2258c4a70e9a3062253c4990e96300a24cc4990e922fb224cc38b0e8e2f721c5c37307162f1a1b9c22906e62eca148c1eb00260f64148422986a208a45cf4029801e00340f3804b08e200a2031c1eb011a01a40c58062888f163440e81fd0ab614fc258420d8cee08343f988e7125e25ba18cc96d0931061e2238186846f08dc59483190d3e2d021a8c23706a214745954401894e10023b3c76708011db6253876c8f831d9c3b647bf9b6e372a3decdb51b951e7e6db8dc88f3b36d46e4479b9b1a368a3cccd8d1b411e5e6a786988f2b349469e47939a4a34ea3c8ccfd1a251e3e66a8cea8f17335c67647858792330214fcc37053d1e0e61c829e8f03303c611477f981a308a3becc0f18491dee5f18bf68017002c5e9477180162f4211bc771046e2c1a3b8cb0316350d2e70f834a874f38741a543899c3e388a1b8ce1d1c45022e0458bba8673022c5dc400b8116002c5de425986722e82045c77106e20e9c1c4808b04b22da23b8c33917491dbe19c8ba2869738841a544a39c26128a200ce0308011db670084008dc737fc37147699bfa1b8a253cdd9094d1d9e6eb84a68d57375435547659ba61aaa34ecdd10d391d8e6e7869c8ec3364c350c75f1b051a666b08698879f357c1e744e19aba13843508d6a89c313846bc475f8eba1d7c6ab86a11acd1d7e2708d748ebb35043adcd2d0eb3345c3abcd030eab33cc3a9ccdd0d93331c352c2ab19650f2664183c8874732041d1439798fe0e5a351cc7b070d0aae1da86a30d4a31e41558c888d4b1a9464b46a38d46329214fcc49053d0e0e623838286bf31141af46a998820cfa1dac751076a1aa461f86c9189d1aa63548c5c8ea330a43a7cc150e9b2ffc3a5cbe90e932f643a3cbc307172ebc1b9c22917350d4659f831884531a7c114838b06e62d8459e8350845308a45c6469f964e14765818b1684ff2a5c13f43d3952a09fa1a5c3d306961a7c716434b869638d21e9c3d30a3a1a7c715451d869638ca253c51d1bda129c6f1451d8a3a37da355c6ab1bd6129c6f046ab8a3a37d234ec69d1bd2129c6ef469d8a3a37ca34cc6990d4235ba34cc4e11af90f3e1e786a11ad90f3e2708d7a879b0f343508d68879b13846bb43c987920f341558c90879b1a9464f43c98d4632b21d1c3a307920aac64743c98d4a32721d1c6a319550e5e1cb83a3055632321d1c6a519350e5e3518ca8870f0e1c1cb82ab19150e5e3528c98870f1a8c653429f853e0e1c3648c56870f1aa46324383879e0e0c3648c5487071aa4631435f879a0d7c3648c5286bf1aa4630433f87920cfc3648c50867f1aa462f433986720e8c0458b65070d0ce61148b9086330c641cb838306be2d8a18cc229171d09fe19f86990d3a0ce413f83190d55152e2a589828e8b00f44be4743904e14fc2fd85348d5b355417e8d528b3b1e9c3d1859d085503a60fe812d01f603a22ddc9810b8616ea250c4bf0f8e0b92190c1fd064203b4074431f92421ab2107c00104320c7c107400980121282239c43f08e51d0646588e9117d0af627d85f5057918760e789d703a5186e4c1861d141e186a0c0c181131912e641984b88b7316e44c045bf8b7e26021f8c3f113210fa61f4899087e70fcc4c846358c6a2612318c631130918ce31989848c5f18bc4c246a7800e) (q (ReplayFast.packedGroup 6 0x151c46885c0945b28b4309425784ae2622519c98517f61b640decc05183503564be8b1501a9002634a8008836b06f40da899a93d323ac4798692935b26140708143092522361508217047e21ba126c98f124226b209cc139001a0934017837a907300bc13046c798421b1c5fd8c0483ab07544df81cc86f707142fe83d086f336e46dd837906f5192e608864b1825099613289e904c5115622a883886fb0df40e4888d146525a64918968948328146ce454b931e152c3824a3f8b9610724dcc943122d0aee4c582c113720aea4b4c98b147e088c4b4898e947f262c18382c094431a143164a1b9436263a438c877144221c2036c06d12f928ee2fb8923122d286e39f8a1b0e4528de3018941122d178601a82430bc128ce00181ca94631b5c3594a29814e072a512c8ef12ef1bd44bb469b8d36260a511c6d50ad1287e2be85a89423206441cc93f122d1a6e2fb869a8be313bc41d418f8be2063c4c240418176010405e4391872220e222bc92108ae088c4c745158a2a284428c49f1843a09a203cc0790391272e2a388d10b45136e344880a86a326441ff84da80a301444c440d5846e0d4406a8b2492db0f8c46c48a984be27c413346a58d4a1b744b646a5931e1b746d987bf139622a213fc297175625f413f8b150d4a26042b286ec94331b7445447678dba1d9a3cbc6ad0f2d0f364dd86ad07991d8e36e87628a3b0a5c4dd86ad136a239c28e8dae89c31ab4270476f852e1dba351c8e70d450e5e473839689630a5c4da84b118610e8e47383a28f0b239c3c24339852e0ce212cc29704b108a64da82970451022e14b808a855726d414b88e70555129e14b89b5094d0cfe4da88e7052e0cfa509c9b5052e1a92504c9b5052e12c4615438b852e26d41c54351852e26d41a84237852e26d411b4499852e26d424c8c068ef7002c3bd47c18dba1f02200c6dd08011db636e876c8d571b7435547658dba1d923cdc9bb0f351e664dd8798879f1ab41e746998d5a354434c4a0793763622502c9bb1b15280e07f872a93f70e141d984aa93ef04ac09781c493eb24fc4c641d783aa271c0eb4137826e04e40e249f38d8e193e5f28bee8c97193c32581ca93db1a242c9866c935f03044d780be93cf1cd4519872e93cb00bc3fd49dd851a00d4133406d80da260a4eac44512c618724e9c9910c06250c38549d18242119204cc09912f90f7e21f83de8b7f260434485be935b20643b087248ebb1d744d681c6939f04c44e6c1f303a9272e2d98dc493931b0c0e54373936a0a5c1b9856507161bb45d649c584c624d6144828b13350a161ea822d050911f649a898c8197122c23e80ca938717bc2fb8985031e07cc0eb49c199c61b6a4d8c4a30ed2131c4d8462f8c5e28b431645f18be2260a4dec671130526b64c7891f0ee31af42e0400b852e1dc44de8bab02da26b400549bd8672002a0b6c16d172d26ee6bf882f1b010a5e14b8982936b09fc4be49b19c4a0d2a4d6c259011520fe41f898a89a713bc2698360877f0efc1c7402d92fa02440ef802d017526ae0f283d30c2926a604a88d8934f048c4bf49a5826204cc45d4577810e15da4d1c9411052245a4d0c1c7018a267e27984910195035659d80d516711486290887493330bdc175499789de13cc0e348a392b6228a12dc5c70afe096a4cac1c70ace1574231487990f226124c9c961103e245a4c3c1c708f614ec469497f805a0f424bdc0e301ea144a28bc53b0b45038628b80e10a2125e64c88943121525de46b849a92eb23842a3848692e70ecc4c748f9838e03142a688f890df08bc3994497892e2602290c18310dd0fd61fb83f48a3f148428f899c8b87077c09281d0859710441fa406f8b8615041658a0b0b550196037806491c707cc47149718b86072a4b7c4d90e2d25b66d987bf115237146e383751b4a36b235ac6b50d6505de5df8177178125ae3768bad0d4110161d68405089908de58a823692d324844c143d38a8e260a13fc3d3007a09fa4afcce312af32e466645dd977e17745e0416d977e05b45e0494f931a10ac2b084510daa133c0e548f984da23e24a6c9810aaa21d40a985bc8ac315844c649358f52133c38c49039b3236b2480c903120222ea484c909130122d645a85a692670dc41d348ff930209dc2af88fe924f2f9c5f7492588f614da0a1c633028618b248cc8d71175245612a824f0389062e0c4818b03890dbe0ef811903a103e61b780f892271cdc088871692231b14422490f9822192c6094479931e207c467854508f124360f181dd133514de29b8534921712ec52987149213157c477827711ff038c2de48f78c7623da407c9850c7a203a47ec06d0175036659d8b3901b2036c0e448fb8a6a071a339c1490ce523e60e385390a6923de320899c91e3348469b406580ca1ca2473cc75044a31da471c1310399237e026811a846308c439948dd81ce037c28948db812a0bec170824b048e0cf2441c8b51105236617b82e091a7168c07885a89193232c46a899c916f11ec45d425b84b622d650c85a4916336c46e2423b84760722454c7c10eca128c3b48371098e0e9a451c8f30e1d03e61b6899a81cb039407c85128aef077c2bb463f8c7e072a44ec255049e0cf244ac8d70afe23bc45e489385ca27cc170489197de3012441c5a10b4e0794110845e8927263426c87190302) (ReplayFast.packedGroup 6 0xf3e2708a06814b35341e740a38146029209fc745027d0f2e47783cb130113be33c8982899717e42c486710fc9014e0588052815702ac52a44c9810a020437f8a44897b1d744c7446d898217c2202c0ab09dd0026479800887a7101c4b441e583be07941e985a8876f077c0f283d30b450eae4f088da875310ec406437f873220921bec5f509821d7a148c00d05210c16056899485a70cbc44642cb86fe0df2163c9e713150ad604889a6856717b425e84cb06c10ac61828404855b17cc29d85830a6908162fa84c9097a1d7a0ebc76f0d9106160fc868508bd008e0c28023097e263415882ad100626244e382e704810616011898d055a06120e0c62f130906ae37f86fd038d061e49f86e0830b200c25f886912f905fe1d683a5133505564c7891f0335053e4a184ba820f17dc22e41058a5e263205fcd4b079d00fe4c8883708d9008e011803f055a02fc011803f04ae0ab421d89a912f902fe4c68991127e20a44c1899104ae248c3708445135225f203fc82f10520faa03dc98111de0502029c507131d01164c684d508a100fe3b989850046263415982b1056a0b4c16382cf0086014c01f8045055a28f437f86fd0eea063403d84110836204c0d581f703da260c4c0810301fe01fc1d481c109aa13042f883ef120e1c6203fc411031a1bf437f80bf084e0b2c20283ef105e263c4918a430afe1de43a181c70bfe17c203dc2cf058e0b4c3b98023147a1bfc37e86f50eea26344c282b305620ad422884d5038e260c03d81f303ee07b44c083a900fe109c22683b70c0e163a03fc99b14b60e4c1d5858e80f700fc02982cf058e0ad415882b300461dcc1698a3d0dfe1bf43ba898d130a114426a8983031a0ab40d881ad0826103c39b807b131a0b4c022803f00a61dcc0118a3d0dfe1bf43ba8985031a06c4081845109aa260c0e381fd0ace05fc23185f300fe07744be407f80fe08140eb814f1302172c00e8019020a06140c3810680f70ea415481030dfe1bf40e38567147a11ec29d846308de17cc0eb807b084e0fac2268405071a0edc322884b118101ee37a89890e0228f44cd893514b60e4c03d8239075605542c78980817f1bd44c48701126a099c4be80bf011a17f401785b087531bfc37e81c70dea262438083a90cf211ec29d877703c625f21d4c1e10751228609787c7809a0f420bfc1db040a05fc0b38981018a23bc2b843a98dea266c1d48a5a8eef266c49a8a5b04ce0eac52b477593221dd44c8898d0eee17fc4c147778be213044c14775838e09b423689828ee70b4c4c684d912921c622d8c33110dd149e29389908a7b207c48f86e08a4f248c284c5ef12f1029605281c48a0f1d842a2873e89e714fc29a4023931a0b4c15682cf058e0ad415882b303fe011401f80530086008c279893f131220a4283809512f9141e449843b088a1b84491898289e7264421d8989112602544be44ef810a1b5c52a410d926a09a2085c99108760fba04bc90b1321008e29e810d12fa14f421d89830eea00f404b898d0046260c01e898d09e613bc2ff810b0be113be4918961012e26341368773130a063427a89af017e079427781f3130215fc4e5898f0a4e1f1c2e888ef0b6113be4c681ad03620734209810304421cdc36b87768047008c4c688a109b21c62011c985031a13d427784f307de26bc05f841303ca1cdc38c85070a121b5c0e3847b139609bc4c7849d0046298a086c98d13ea043408585f093eb26444fa84f304d927d64c889611306248c4fa86e08e4324bc39049098daa24240e5454d8a9a14da531c3eb0e5229da450c9491319149e4c684130e6e245c2fd85268eef11bc0e3477392461dca3bac09701811dce2f789b88b1726540e3453d931a14f43e687e70ee61dd43bb897d14ce02544c180c1017e1d14017867914c6261403188a1031e299421d8a75131e162c52185ff105e0faa532c98d132224fc41486e09143261403189ab131e29d4310453d8fc225844b384450a7a225c4508a65014a29a44c888ef130204bc24e4a6994c62612532c991131a298c4c2818d07d60fbc53684130e6e23bc425898103e606c407d81c50652263c32289830a8d14f64c687e112c211144b3853d09b2114229ec991131a26140c683eb07de20bc20989ff0e6e1c644c486d709aa29ac5368a6708f629bc0f38255014a071c53288750a7a0d4445f88d707660984017897c8a7b263c53488d10a7a1d841c688d3039e07944be4a7786520cac0e24a7583c6077421d818d0f92103c4c4890d126a09041d282688f931f1c3e48329038928b64c18a2d0c29162e4c78a431396162c30c4a739486263a538c31505d529be41781c50bce0cac534898e94db028c3944a6b905e0ccc194898f14d311ec3284a6792fa02544d74a65930a0634081855b036207cc4c04a63931a136422849958136020c2f5899494af1d142d147978f2e1e6214ac293052a266a24aca57131a1b344c5405180a212544c04a619a66297e5038d4709c1204e409898492e3171c4b84a5d8d0a19b252dc70104d224d44c44a5982a6072a52bcd2905a634aa00fc01f003a03644be429599b20a5466d4a558c321af4359429399b633641498988852b0a544c447578eae0f322b9c6f70ae5101e20389828b1f163c477882d1181291e0908123038926be4d7897c948b23bc06288b89487)))) (q (q (ReplayFast.packedGroup 6 0x258c49f8a3a954f1d3c3a84aa58d7228c2551c5eb0bda071a550c0af131a10ac26784e8953f12fc37d4a9d8f520b1a53ec2fb04c123ce361884488d7258423541079322248c08346439822190c609470f8ab6118a030c1cd00c2073a345c68b0e1d1b4e4b188f28d6b1b4c35a46e985aa26040e5848f0dd1299e36a8560945b24dc4ce483985f620e250cc1f903a927064e089829427205c37549c19262151c5164933975624cc4c0495f998a262465886db12bd24ce5098932937707b40ec49b58c860722363c4010dc61b1a499c5650dd9239e6628989197633344e0488f900e1c3a445c98f0d86299a443c8030fc11da611e81b08dbb17bc4a0809687eb102c1fa4409910e222c4ce41ef83de07421f9c99107ee10241f946c78946131c49946ad89b2252438b45b19b4a36b444743d18ed2131a1e7c99107ee102c1f843cd87ee0fec4cd43b58d8e0f4204cccf114fa02641e7438799e2026453e83b4852f33c404c8a7d0b620f3447389b5052e0e1c6a1427f813229f413f437394fa02641b9469f8d8e286234eccf114fa02642d886dd052e26ec35688e7136a1a7c34e451d99e229f404c85b10a391d4667887508963026453e84b08f2333c43c844e399e2138a114c09904510aae04c8a7d0555129e04c8a7d094d0cfe6788a7d013216c419f4a138132284a504c09914fa28221c5c09914fa0e2a11bc099046d159653e8564893329f404c84988ef729f43bd400b94fa002c5f18bf889471b1c25144c78d8e131a54dccf119f12a6653e8be0952f29f45ef49df99e233ea31fc99107e6277c1f542f98aaa2204137410d85f20432018c63d0c7d00a601880288e5703b4395481585f620524d8c6c70eda26c254ac18b0fd52a4e60e8be70e912a4653e8099142615940b6838a8dcb20a43724a8f8916211a3a5c74b06bd2a364c88921020d2a2e4f7825e842307241ea821104cd2a264688a26950f1a142f487f6950b0f543fd4a838906072a540c3b104bd1b1e4c68e0d1296383a339cc0b0d8d05be0b786728c87190c0dd8984823f165c08f898094ff03b43eb4a7d97aa063c5eb49f3930a2ff460489f294f726441ff829b07d529b604a82fb05c10d464c8843705360d424fec99113fa0fa206ac09901a9296e17d8a5a87730ee45364a79888a10ec3704a75948236c2537c44f0a6518261838838837b260c30481bc94db0ec45334a6b91ae1392534c9670b261b92533c98f10fe1c8a119c98f044608ca532c74d0d450d8e4c7822307fe0d8a50dc98f10fe286a4e1cc110372304a438c0950232077c4e141bd97ca304c5f781bc833b263436a8871033a1582531ca43117d14ae59d8b390a5a14ac4ce48a3862a02241714805900a228a52dc31501120b9a359c1c70d65296604c80d4932b2fc4602899494af13846684a5587fe0c8c1a889df07e529163328c2694871bcc37c81c693fb27f41f74a358be617d40e3478988561e243c680e0944f230451e88be90e723bc40b88be8a6b166429a426f90e628e443a41359302123c137841d038e13544bd412d825a04d42244a0b86220bc41714827930a1a3c41342f985de0be2503c35f183630ba502c3e707c2073a190ca050e15010e15c8043058103fe07f8320879f16c41e7829711ce26d41c38d4886bf16c41af43b58b620ed2351c5b10d450e0e2d883828f0716c43c1429f8b620a7a155c5b10555281651786e093eb0a3c13149e78b261a242dc47bf860e262a352c20107320e3a1e8cda50a5e36c435287bf1b3228646c885b31b89027e0f981cc8093027c02483d093c70fe41fe816693b70ff422649cf887226a21b5c10106d5238e4718984938f2644491871488d7264423549c5932225943854927983e1b1c36c8926937f26042aa85cd0b7926a64e789bf11c5269e5df85e51781268e4878982932b30745f2874892f3234c52c85a8911f37046e185b31b221d62165cdb91b76223c16549698b56282c2d445498a92260a49cc0b5018620fa48fc983098217fc30a490b800a072a483c96511e717dc26d48db931a10ac3b984d108a1017602e836284ef124413b48778ec21b5443b48d9802e004422448b7922e22362fd85ff038d21a62f789a287030f2c1c088c087670ecc4c788d08f771afc3dd873a8c63261449c86410c6116c661e84ef1875022e2d8808b106e2ed2045c08b179920de5df8bc1175a276c5d542cb9b720b2c6dd43cb87962622412c43710270a6c46c480d931e151c36287e58e0a29242e045238a4614a40e5479b887e0254273479989b203823c0c67113951df637a881711de233c462473f931e1cfc51a872482d713b427881c682cf05ac0b3899a8ef3230c51388b88eef0cf453b872a8eeb02540ef850b8a16074217ec72f05f91d7e120875e8c6707e40f98632894b1ebc2524497930223bc24b4773931a10ac0e586d50e6d0be617c899a8ebf0bcc174427793021a3c13b475d91a222da3a1c7810efa30446098c0917fa278c5fd4701931e24842e046c98dfe22ea34cc9831242044a33cc4ed09e209b228bc97f03ce0f440e3803d0a2d18be30389c48bf31bd452d458f8d32163a1cbc6990f310d7e1af839686730ce45e645b181162f3a2c7ca050f3514be5028d9e87930f3c6978d48876b0f3447389b5052e0ed21d1c3a311ce0f246614507874632fa270c3a31979) (q (ReplayFast.packedGroup 6 0x1dca5a9c04705012d464c78b4f91a22d3640f85c096871e8c215848316852d2e476899c8e0b1c144c88b4b0bee260a5a5cb4b0e0a2634310453d8a7a26425a5c70512c62642079c4bf062a26b2075c0eb01e61dda382c2530e0906ce0d98934956b263c46889310a8e1f92382c983044a1c144178323131e24c453949eb85d212fc2284705886e0f0c38289eb02620e3a524c4fd08562ad2382c983044a263c46889310a8e1c1452485c0969319b42788618968f176c349437786ee08225a2c55102da2b1a5a1c5750b492d062058606967f263c2a188810e4d1e8626c842b0daa25243d04b3d92ce06ac3f04b3786260b8a59ac8dd12f6169a599c0cb038d2cc626a8716965f1d841bf4b2d80a2013c288496b855208e2396c41106d5178e1d0859a8aa3075c563896b14a90a0e34282828a6f154429b4325809a0c9207ec5e30aea03d407e86930e591d1e5f28bef0e8e260a528c43d12c6264225dc4bb14a21172595cc1b070523fe53b898e84df26144a4826e90eb08d42f581c68fdf00e417d80bc8c6b1fbc4c2462d99ce1e422e1ca650db2260a1b7c09506dd09de13b8980821f26044c2855f11fe18b40878634810f021c2e1414588760eac567410f821e05123ddcbef1465193626c87188bab290c326452188561754349424f849e1eea0a2c8750a4205140e5438987120d2a594c96709ea2aaa593c33d15d12c8e0c785f707d12c8620389230c7d1a0e4c286830bd2137256fc33d159d1d2e4988a9c86bf1d2c56f835e963f0e0c1d14a9d898a2a7258ecd3301492ba60438ae881130224538458193021a242c04b1b824a1dd258cc50719a12c5e09384b491f734d405241e983d2276a26ec9850aa618f426e47878f521e1a2c6c58d11f52c4e2f480310c351d1e3a3810a942b1af4518481584922052421c5e90062187a1b8c371074d137626e8a1510852c465198ab6961f2cec2918b388b9b17342e7899c961b131426884ea93ff27fc1f54ae983be04645744b05846e1a8257ecce7152d2bd668a875294ff0a9415380a314fd273608c89cc95b700e417d80ba8e5b1a5c3964ab5941e1cea39cc7a90e71264e4a189928b3b167424785b88f770a944374777802e004c3bb4539905a17cc29c478393161fc43dd41398022003c09c43a38f060e8a14fc29f07451e163c1878493bf0a7c3c2438989460e221b8c4a306e11e464ef87909533277c6874a9793be343219cc3391531022e0458a98870730d41c14a5597962a5a4f3cab51321268657a8990927306ac4d048f9911a23e2370c6e113211b7636e8990923729544c84907818e24e2402c9e71301109627a890680a702dc02940ab810a02aa1d7c425075d17ae40e85ea8af71a54402454d8af6153209fc549027d0c36028830c9113026c04185668053048c01446a392361a8a423c56715f91cf653b8b048c931a4c32488890e7909be2ae826e891b123442340d996762ce456d80d894430a6c17b8892881310246dd426f930a136451041498aa209bc0a48534845708ac3994a0994121a8a52dc24105f6296c4fc88a296171a4c2284117854e045a584c683035f17a4336403b835200ec0d7468b928a1a2a08bc44914ee045a583cc1b0e95042e08589948ddf345468e44b188561d8437781ca86bf12c41af46b1831a07d43584b0587fe0f6431f4b0394ee0faa580c2f707c6224a555c8031555288e4a480310856288a57fc817131e0ffc1ec807e8d3f1e7434f4afd94862a940e34afb94ee18fa1dacd1d1a6e0ed257cc24100ed2a8605b8aa095ef07d40c6885692372f94504475f85361d7a2c0c4910b011b864a8891b0dc12bd644689c68ec7123c28946c78eca1d8c363438187660ec41c08af3902e263a202c6fd08092bc626a84b48ddf1b5436186ee95df26144a484d90d1e157c0e04a9b99ca2a6a576c97d0072077c05e4aeb932209b45724ae7905e0c7457244fb89f606aa085cadf183502761fc810a8053027401443af875e0fec5734ae983f60762573c2ff03d21132572c99112c6041a571c7f5101e072a570c44508761174491899095bf1b645fe4add919e205c513474d8e9a1a8a439c8cf10e52b6e002852294ff291c0e749b59822304c0dc89b4822f045c53f4ad99322063421d89fc83773044609864b037606e43654ad79822304c0dd81b907a92b562978db083b7076c0ec4ab594ee29ea3a6cabb0e9917ae2f58ab495a729dc33d4ad19962262466286db154d2b3e04a8464959b080c0e44acb98660e0a564c03914f92b1e5e48a96949722f452588b893e30a1c4f84ac58982134a561cce315352b064c889230bfe117255fc6a10ac9134e2f684d2945722fc51588c2876b02fc69983b48af318f42bc4abd8aca2fc21daca5f07692aee2b287488dc71d8c263c6e3098d191e65d8ccc818b260406286469573338c54d8d0891cf239c54d4a9397e22a4a4d8ca411bf626c2549cbfb146630145494ab7985e0d7a4d9c56517e230124d8cdb11b8a1d944d8410d848204324afc95f153522c613489b304cd1a7e458869e956b1574279483d907a263a29cc5390aa214d253fc19114fd2ace2a08671028e16a4240814b146a186a41ec93110792ac62a0861a955f248c4344aad8ab60ab2555c7e70dea1f82554c92f125626723a8c1c706fb13541be42ab85561d4436d4a3b9052) (ReplayFast.packedGroup 6 0x59421c8b6f09ee063430b897c96df059433184f7130a263427a84f109da09bc4be8989038e1b5c21c82530d5a12fc17182fa96bf101c39f4165932220a44c886630cd6263449f870a81df0594077814c96b70e8401c807496270a6c21b8abe95eb263c2a388d103350a1614281c883cb23440f24af3948e119256dc3b301ae23141cc8af28e031c044c74ab5807a1fea517c93f003628bc385414789de077c0a34a9d94be2bd469a49ff932227fc1f74a7f8afe2052404c8090b4524664b1826d1231292614d864c9297252c4c642fd85fa276611282608223049c0888a169023071c248881086730ce45df808b04b22e5c4ec8bc0861325f401e83088b1b16344c545df84862d7a07ec5df01f9288e511898c808f011c4c047458ae61d121afc35f130511d60418474946309045b74a1192ce2d6a330ca491315153e04d854e87170e2c33047c780221f1a4fcc38b142127b65898982937b27e453f48f5864620bc4778a6a8d3726f434d48df93da263a3f7c81b1461047e092811e8727090c1c945e38fde25f2075c00f01d50c2e12185e283d30c2c0f4477795b625f23a5ca9d13151a2e3a5898a89bf23d434544a1801e1dda197c99109be0fa2107c23f041d093e12a88de84770cbc12741878602128205dc23b1a51008655a87c28037061c4c84019803600640bb401d804200740bb4067807a02ea02cc8d70afe12aa012c067004a0162546c81f151902960528d331a6a1b346808752924b24944c54b79895215c25bbc09512f925be4c6894912dd2dae101870296af212c38b4b1b91a212ca20fc41f0e6d0e6e21f8b1a840308041cd4b49844a0ae211dcd2b092a08ea0b9cb1512fa2c942b28373177e2f042ee817301b121de06180b511de21da28cc4cf0a311c4e2fb89210e25249610b82b8917b262c17b80690571153e2a78924808f15ac0af804716d5035e06b88bc82af040c0ab4a4d931e151c490819a829f26444b2814f149a274a5a2c5f71683248438a4b23881e2d0234cc9830bee260c2a386710d311a6e036869a93db151c4908724841f08bc107497392c627b247bc98511ee17a431a49198b122462472c8e512e52afe20389210c7d2ad656386ec95132eac4c08b970dda2afa537c43d12c20faa527c7b10f6e267240ac817102928c635d8a30946f0254510497791de20a44bb410b8216260a508c661156d185603689bd0c29271640184608e03151c38049af80d226ba013c043004d27064908a10923f261434281c08b1b1a4c53744758ab616320b7c11302de072a181c43d08ea035e52788ba817325f4035830301ae02e208fc119023e260440ac8ef144d20360e284710f8f27dc3e347c38ede26045d68bb516891d6e5f789f31816249a2e5c221151105ce2e5817313011d160e389970ff91c1612b86f509cd0b9625f880305c90b0e11182c28cc329643b78bb5158e2fc424c810b130501be2be806e8c9b0bdc044435f894e0d7a309cbfd141110262048db886030c044be45fd931a200c3264177977e2f04376898102ee2d5a2e0c99112c218822c3c18f0bee11922c1c67d1339146e4c8893f138913360c7809f0eb62612051c0a30316027a25ec29b0e1510ce4a084cd0c7105564c681550822261426c8b6c8157290c05581c6822b094c08a442f8cc2263a209c4f5035d045608a89830b8212ea1f2c5e9130a10bc2078b2286b709c435b405d80ba0d6a13ec313081e10ca08ac11507860c8c21b8131071e0e62039c28100e609f219bc18100610556209898c822b260c2e08155022a263c2fb87c282ab260c338898f1262151c08a891f02aa161c2c188d1097905564c1898f0ce2045434d897d098a24c42a385c1087223440aa882f06660cd41f283370c8a17f44bc8a370c2e26120aac98f103e055432285e312f106be34281ae883313d4543412d91a612ca08ac99112fa26344068705102a260c4e08985131e0bec49885470ce216244688ab50b46234c2d486bd0e8a22a41478b49086e26344c183c303fe2a8408984cf098a0f5452d8a350c2603dc0b984f10192045420c851b025a07e4344815e96932dd425849c1930626341be85c1130619c44c7858911a22d244e0480d9306263c498880c96931a142f48b489437263c3618a1a96eb263c46888170a852dce271879287270e4c5b8c28b0d6d2dbe17d844901112db6070849296d703dc0e44b69844e0b825b3c6710a8e16a22a1c98f0a8622043224b65898a210a50ac81b142927064c789831382151c49884c50c8a066c4bc45c18b82258c4c84b63924613f22e0c9670b812d0e3d38b42956714ec3a84a679566260a356c6ad131927ae11e836b0552116a2e0c5c112f910664c687a9099e10644f54659931a10ac53381ca8b83170419a833314a2089c32c46619262203232cc253064a112a261c7ff098517064be825314a20f0c2e0839902620e3a2e0c9830ce2296c4c6825314a2178c2c4898f11a2151c45685a31306263c49886450b82066c35e8979099e044c26286590cc228d430980c9022a146a5b0c90d03b1052e4c185410b52052c30d488b8a822c4a259c98f0ec21c9444584b296bf24d4303826896bb25e4392480d931e23844064b5b8356284a25dc9910bee248c25d4a178a32285c289414f9322180c0a74b59826210fc1c74b5782e607225aac5dd134e))) (q (ReplayFast.packedGroup 6 0xe8408a898b0b6a166c5cb898913be2ec40278115131603543b7808b00162f644b1828107be1f0c212898287bf2fd43a18bc10f090a0641283df087e263414c8829152a0a022cdc991087220942c4859b12ce0c8c2f3898f03d6065c30b85d7130a2fec3bf86010f0a284449388ef0f85274e5c38bf50e861e145f2875a9347002c3a18be517e50e060058bf50e850a064e9898481df0ec4077404f81aa1dbc045800b17d6277c5f089630b122e5c06a876f0116002c01087c317ce0ea44c18be50ce22fcc3a1878517d20bec4b180391312268c4e18ad717c6013c18a828107021b941314be3964a2f8a5f4cc1f18122ff4584867917d12fae5fa87430f0a2f943ad4be992c626344e94be781aa1dbc045898517f61dfc3c28be70db2260a5f3cc1f18122f945f94be381b22c541144be181aa1dbc045899117c226145fd877f0f0a2f945f98c09183e1b644c1492797ea30244934be187522e5a4efc0d50ede022c0058c2713be1d0c5f28bf297bb149c4c54bd997b229643b74bd9801a09145ee809117561e145ec8bb514b200845fa8be50eb52f7e171831713192f765ec800b048a00343a18bf517ba02445c34bdd94b21dba5ecc08b067209645ec8baa8eff2fec4c2800b0efe1d0c36c8be717e52f6e41484c891c7077c3bb45c38ab615744718980894f129c2e1452d967614b459c48a384a6228a5d1c2fb04920b8a309c98f1316088c14d80268b87170c3094b37887628da173c2e707c20b8a36fc17f0d6d1a9e46586de882b19d43534343882a0d0a2b1c98d0ac510c61298431166d2a6e01e80390b45206e4c78931103508ae11589909413299450489a3174526be4be8227135d11ae2488689108109b64c8826d08d524964c285e90d0a1fd2176c013001a0f8c176474f953633143a7408985f60222441c48311051f3e3e787168f7f01b426087bf12492f661278b9697af261426c80f297ab205c3284b45927e2d124ffc92113fd2f4e2b7898c97a3022c52c876e955f25845574bcf848604c420140ff831603fc0e24085810a0204470848110112f36277867103a515664a5893f065d110e18a80a105360baa1c4c37108860e22237c55908dd25de4b08976865b0d9c0d4422b865a08aa5e5ccc513121e3c36d4bc9891e12ba5e3c2fb0482228a2cac5950dfe267a5e2c1250a152e1e4c08bab0dda2e1a5e1c75b15952f065f2875a88d711ac4c845a793ee027a1abc22514f90d4e1a9835714f9037606680dd0b4d2806180889287db0fbc50083ec977f1f6c229493392661d225b5c59312ce1df2359c6d70d6502ee5b580ba977b2ff460243f1863a0fc23c5c78b198a33425ddc91514912ee652c86a0970f2ed45634723970e0e0a256c723131d02f641788ef118901d64c08681095900ae05e8075005527360c689cc976f24fc48b4bb383da07dc4cd47e58fca263a40dc98f10361dc21dfc243077d243e6048c1e8d2b1a0434a899c84ff29643b78bab176a00844be8c1b0216243c4e180d904fd2cbe4c8818d045505ce35081728cdf2b142cc81aa893f234424f42d98cde0b6234cc81913061a644908b2e8def1bdc4cf4bb1812a25f258bcb1709d12ebe5178990975323444694ba787660e845134b5389b2200c0c04a1d900625ba268c1cb0062134431c4a0391de28420a1c9850d0a13640a1454b816e02c44c787610a96280a2b9c9810aaa1602115c99108220cba109c21304550c660e385730fdd0a164c483d5078e2d4c142430d86320c3210ec28704391c9e47588c7144d1c8e3918a1d0e4d2e962a385ac911f1bd446780d68d1b179c417851a86bf2f941af45998b3217aa279c9450d1a23b4447415789e6111c0ab4b6f96de264217cc8ef05f12e8e4e180d88d97270c365864a97430ec418f47c791ae1f1a1dfc399077d2e7e1d9839911812e7604a897c97370c1c01c87d497333644520440387320f0c1c742cf9316100c16782b6842b0854115470f8be620b43874b4788ce2d1a00dc9911052006a16cc67d05b12e564c08689095216f25b6c55716d92df61968b7c92eb19c44ba4b938a8e20225c8c1e303b12e3e3218b8e843b0874133461b929624fc4fe41b98372186a5c7c6d90c96261400189c303912a0e4c7881714e51eb636a87ad0e6d0f064c0848f0b8e107213ec1f7078209f250cca831705247e48f8a1903812c360c7818d104d15e62a08578954b00c42158b0d039513ae26284ea936f20ac55247c78dea2e3203bc2570dea01dc4c441619322252c4a483f1031a2612048c091005e1f1a0afc98102be26dc0b04b8d8b12259c06b49c5931a13644a489c49187230c23d8a5d0dfe035a461c82b0dfa230a52ec47b0ace289a272c39911de1392406c197032a06340c783ab089200bc04a82a5131a209c4c4880d1301180e3018a5c9717090459b42218b1215fc110809f130111de2bf847697130b8c25f86ac8057010401587fa970f06343ddc98317ca1eea226c1e3089913961d984e4970b063c2fb84528247048c3ba4b6f903e2dba5c1c57f12e222d25c0c703000602ea5bfc98f0a8e234457a847b16b91cae0ca872a96fb0e845be4b7b92fa2dec4c8843909ea28dc4c44b7d84860efa5bdc43f12fa2dec4c484f5146d2dee4c6893f1052198c335870a821f26144a4810e96df248422e4623855a14ec311861a82cb) (q (ReplayFast.packedGroup 6 0x640728c1a82e7200c3f0410b8e3e1c742d140bd817a1a2440584f709da13d403740bd94b21dbc0458b970aa22fd41c08bad0d4202f452c8b97175a1dbc04585510702042c04389910832296c4c4410b82e60f7c3a38b1e817b26145fe89f3163e26542b28019183630145f28bee80df021c4c8843b05f619c40278cb100de29643b7808b172e15445fa83810052235c4c48241146e224c4c682a5054e2f941cd89f7012207145f7875b12ea121c19e81fd163e263c2a48a43146623d43eb4029931202f4014810b164a260452c876f01162eac5da802117ea0e04338857d035e2ff44f98b1f04fe30145f28bee821726044c285e909b500a652c876f01162eac5da802117ea0e0410f8087132200a4085421f85021eec58f40bd89ea29643b7808b17562ed40108bf5070211bc1208087132210ec0278cb105f62ec444982a50216077c3bb803305c612fc51b806d14b62c942f18a590ede022c5d58bb500422fd41c08477031a291c46b898b09e2263432d86670caa00e44c084d9017a263426c898b0f060e841d5805117c21d4205ec413016202dc2a085530402087c38880bc88ef2ff44f98b1f04fe30145f28bee805300a40ef843b0d620484518446f85021eec58f441389b2148c289848f15490eae4c687a50da20412085c087162a29643b7808b17562ed40108381130226440278cb1172e2a2433886ed0afa0f7c5f8806f163e2a4c4ca810b17fa2c242098a5b164a126459d852d161e140428184ff08760e864c0857d0ce2104c51b818113162634315893b128e083425485be8737120c38f871b0cc10c9e2a387610d8a24c442242ed8de21fba024c04908762ba459382a507550a7e21084fc840325c42a085ac81b719c45c940879052036c04382010b120a7c1cd8a5917850a7e6138bad06721dfc14f8acb05022f945f94201810e2eb419c8201184e0c9c10082ec864f1dfc14f8acb05022f945f942ed81b60e6c52c8bc28403021c52c87c3175a0ce45fa838109ba036c21f80950492021c0278cb114b21f0c2378bad06722fd41c0896311ae26045f2875b163e11dc4c5820108ee262c21f8095049226041e582ed1242263c1cc8b59064e0c8c4c48325074225b2176ca590f8626045f28bef12c617dc5d682ed12c617dc25742ed97fa301460d80190aca1a845cb83a908b9080646287090dea262438082ed104a0c944c6820115c9137614087bb163d12be4c689b888ef260408a898888df021c5d6833907020f7c3a38b1e81b7021c5d6833914b21f0c1c0847708de013c65880db105216244b185f70fd6262452d870b127e263206dc46f12c6013c65888d70b1215b433885f7162a021c5d68981164a05cc5488b9716762ce400f803903be046429480db095e180c278867902d613742a7870901b203bc38044dd8b12258c48c84ed0c0512be0438bad067229643e18381130a2ff42da86cb07460e0c60d8c0517ca2fba23bc3df07461d1c1c1446f810e2eb419c8a590f862fd41c08c27053e2b2c5f2875a82e729640b9426b92c62a32072cbe51121021e3698477010e2c9411b876f011609ac3bf804f1962210c4c285ef0afa19c4237809505f6261434785ef087e26345d184dd1286136425f88790302072c4b8848301ca123c257852915d911be5e0897311ae258c237856d02d5210e613829f15960a045f28bf28da7021c1358985164a08dc3b7808b0efe2fec5cb8551124e0e8c3dd838288ef021c592823704d61dbc045877f17ca2fcc14083a31596309c212426b88ee09ac0278cb11052021c592823713be109404a8bd088ef09ac0278cb1105210fc4ef43e18e862b5a1d0c965145e2632135c087164a08dc23b8989012a0bec3b7808b04d610ec0c6889307422364153838107c21b4c04a8087164a08dc23b826b08762624510898b14762632369cc270b4e0a7c544884287c302540438b25046e11dc135843b131228844c5818d05f6263451d83e088ef1dbc04585ef0bee268c613829f159616d42a88b8710e22e5a135cbe31052021c59282370ede2634570826b13160e6c5bd86d284d720a44c4804f1962235c5ec8087164a08dc3b78ae113162f9c1d888d717b200e42bf8241012a0bec4c5829d0532088c523826b08ee1dd417189630da609d42b68be102d52f9e14e8299131e291c5b7844512c61dd25f1c98d010e2c9411b882915cb2f0c4b18a2e95c3022c572852715c2309c4d18775053e04645658b870b692f860fe837a97b3025417d847711250f860ef809517b20f844e889bc97b310ec4494bd197862f160ef8bc49787309c3b7808b172e15441c08bf5053e2b2c5f2875a978319e436940879052021a4e9cacb053d021e4e98bc117ca274c0278cb113be10943bd8c2717a22fcc3a1829f15960a043ad81f5010e2e5c52c855097832f1c4c44ad797860a7a4efc57f0fd5274e0278cb1087e11142bf86e48fd7235c3f5484387be2b2a3f5c9610dea22ea2dacbf513e50126017812f049601222cdc2370edd0f7e5fa8bf10ce50e863b78551170e1fac5cb404f809e09640458a590aa20e045fa878517ca1d6a140c98517f61b6448740198c8600644d386ca843f17a401888430c72252c210416592ce106206ac21f0d6d013e4c4824101aa1dbc045800b13a626244ef8bb101aa1dbc0458b9703be2f6408c804f02ca) (ReplayFast.packedGroup 6 0x263c089837e8e2307cc5d881d88e1b17dc4b289c08e1714a4392437f8ec20dfa2d7c5af143d1c264158a3487072af41c141c3838628b2257c4af1089104e56184128de312b42038b488dcf089c510465d93220ffc57d438397fa301432e83828da724844c946d184460ffc02146cf8b021b2e4c5830700d2195a315cb190c551ae669482d11a550e8650380190741196e5fe865b13091ac6107824287bf32e41ef46a98a96112a350c98f06460e6412480e88c472af4311466b859a05da334c8490909199e07180df0b4110661be884687bf0f7c20c465b97ca224432d4663973236c232ecbe51575196e1d08019140d1226342803a82c3264440c8160861b0c3424442c19316088c1ff82c08caf262c11183ff0571115e03684568cab24c447f8b20835f14ec0d7465193062f942f78bef17790ed64c58cff0d9a34241da462b95fa1b6a311cc050741096e241825a8c270f0432c460996c6262a1d1ccb90745180e1ff863e84030c8c10042f3884e2e42170c4f705c103a64c7898b07fe0bcc309400f801e1f6c0744601800e1aba2f1ccbb0d5107360fc86850399174e19e81d48b9b200c27a86850f3116fe471897c8b73101c4ff45b58db626222d6c08f12d916460e483d509e70bec279424b8446092c3044419883233146664581812207122b6cac3160e255a06ac28701a915964c086890afa1ba20e7c4ef0ce2073a2a8c1f90d120732119c5490a8e263c1ff82328a9f281c4af41d783ae2b1c52a88371771153605081fb03990e865f28983140e0e8436c8bfd1575152e12089888a5b27f41f4898f105e1942294c40712420fba290c22117a9144e4c5822307fe22f2283c47d0dd112be44087610856131425745038816103c49a45018296044c27fc1cb0ec223ca279c0350ff513b64c1843b105211144c68bae86e72aec0b6837287970f2c1e188c089c32634267873889bb238448844af931624c439a44998f4e17342904487930216442c040db91c2036a23bc803165911d6373897088470e2c4f940db8902036a1b1c1b7084501e61b1805d00f108de11b8ac714aa20dc582446f8b362e1a1f0c77b07c1110e1c0838b0e8627cc4e94157903a055a114c59b045110666748a96882733a454c440399d21e421f6cce715310f7e2838cd2875713843c543a389c2334a1c1cc1d07050e8660e8ab686730ce45f9439b86722fd2005c3390015022e0458bf28717022c5fa43818116002a1b9c3730e910d7e1b98bf083af29640eb432794b21dba11bc23703ad02b64c08083015a026c47780c48643180431142b591c20c9a13fc38b06bd09ae31e8a22848b00544d74243977e264210fc43b088508061218402837b05ac40841af815a11d2044c24101110586389899082ab2d4c4c64149943a2632094c7ad1319043e195872a821724fc0b04091848a024207fc26b132103f6190899081d70fb44c840e5931a200c59840bd92ba13ca037c6f3136d012609580ea8053264408b8bbe80432ec40148967004200a433286570cd219743358a51009226240278cb1010e264446b82fb14420904449898b05c60a94153898d13ee0244225833d00de052c1cd406f9396168c4c7854914ee1f5c4c2894917ad01264c48021172e09640458b870702021c4c88a5b164a08dc54483df0e8e2c7a010c0290cca19a432e866b14a2021c4c8804f196200e40ef80211302012417d8149131a013c6588087132200a40248a510cba19a4332802100de02f446b803903be0bec47e895517560ce44c086570cd6039415282a71312296c1208b2505c608dc3b78b8707022fd407e88a501fe02dc06386830402104438f871b021e174a07fc4bf1316055408782c713d210ac29281ae81fb12fc4c5837d0482013c65888d7005225744aa89810072199432b86690cba19ac5288087132203f45d58339164a08dc3b78b8717ea0e04523898b130220bc085818d08221084163874b0f4a1e9c3d18971172a16e40948051091e12443a882b506f610ac35c80ff0a9503f653587110e121c3452189070ba614ec2a68831125603f20a4c8ef131a06f414d898b11fa262452d824105c60df425f821f0de61c2438686f91156290c4838135029220c210fc37d136e087c24887fc843f159c3a8853b0ab614d20deca5105f6224c4c441af891e2102087c98b1262263c47a810b031a108207ec0fd0b59042e4c58bd70d060a044a5878907460b1c391842081cb0bec5288893131102f64c88a37131101be4c886650cd219745288125114e22b40378b7d131101be0ef8991131a0924092810f031a07644c48a0b00de0ebc19183cf07222eca024c9670051008658a8a590ede022c08c81df007200a4332865714a2021c4c8804f1962259c02483a90eee2c944c2877f00da01bc0778be50d9e2fcc06c828104522c7c01087ba80df10bc4c58a37131100a6014806f010e26440278cb10ce202f4014806f010e26440278cb101ca063446b85890dea2ec430b8439060503960b28984817b0ea42c48985035e13b42788989087602541278a21048226344c5844b03fa211a037ca590ede022c5cb855117ea0e04338804f196202f42f485f50be6197c3318bfd13e62c7c0de810b148601bc0b9898c80df02f42f48bfd14b22e5c2a889850ede022c1c08bf513e62c7c2fa8095132a01bc5d686a10aca))))) (q (q (q (ReplayFast.packedGroup 6 0x19c42a388d301be25544ae8a5b019a2e5c12c80df12ba021452d8b25046e0e2c46886710a8e162446988170182023c498881711a219c42a385890bd20812047c9f30482345436d802119622ff40678a3b1bf61b344988d3f0f0200f46e684f306a606ec5f2820517de29146028acb140e33145e58a5712be18b41f687931a4234dc05f858f011e0ed420883f0819b150c09686450856133c0df887d0a3e13ac50b817b0985024e06b849f019a024c40b88d101be1624338854711a6033c51d8931011e081451a84ae8127191440d884d055a1d42047c08f1441021640b88d10b1219c42a388d312622d9c03780850d8a0ad426e8a35098a06fc43e861f02f61a5c3c3408f8126023a060c9310a8e19c44c285e912920b3c0a184fe808f037c21d80df131628dc4c44005800a10dc06f4005800a262408a400f807a0d5a002c0df029e26241e1825313160bdc007882f01c603644c6807306660cd414d86e7044e0b94175814b0e1a0c4418980c1023a093c0d985e70fb6059c0328291047a285c31b851103f2057c02381a5000a2d6c29488cf0d82148c12240c181c626340078333066a089c4c582f705360b94039814f13121b9c2a38671105e036419285e70fb601a4148823d142e2344186887f1102148c060803d0b4203d43b0811109d1053e007832301bd052e27a82e0801f037c06c83a9001e04544c4400f81be262c06c814b06121a6c4c6870d05ee0a6c1ff82b9042e0d6400786e71311052e4c687471316052c3388547010a238406c8b130fca1aec51a82d88297052c08a89888297052c18589888297037c2a380d913162c4c0a5829b0492234433882fb0fca08944c483c30b120e4c4ee8a9b11a62d9c53e88a9043a1a641ce82890c7e0fe40f8814f0be617d41f285df02ea0e1440b876f03fe072402380f711de058c50882750ebd053e4c580d91626151c16c814b93160a6c17d871f0c2a195a089c8d30226052c0e540e381c604544c440e39316037c14d825d1311036606c843701bd036606c8989022903661dc8985131a262c4c48253029e1a1407180d906420ba20a7c25305ee228c524814e877310cc4b3844107722622219c98b13120452174c2f70536204c17484f7062d0ee651b80de859f030c5b2415d87aa24d403582ce82b705740ad810303f207021cfc4a508a10cbe24188228643200c141430d8de21c92141c4f505050c264c8829b0c050b6640b864c849b234c126420591a614020f4c031086506ce1cf81e883471fcc3904183844a2a0a0b9c1b307a902ae2ee89a7015505862c488d512aa035a0a9c24702a5055e33880b1018e222a0a9c0390762086453e40ef83be00e4077413d8bee0b62071c07301bf26442fb872281b326444a08160819f151c49888d3031e1402055c90b02ed01ce039818d131225f406785890f02032446886710a8e16a4469898502ca0254510898b126203644c6837d0c3213740a9842b131624c42a3837d0c3213744c2867113da060c30c867101560c842b040d98ce21624468854711a6055a067c073031a25f44c4807301b2262c0678095144103660c7880d05f609044c28685124a00e440b80df131a252459480e281730b4c2c0407380e603644be80b90752261206cc6710a8e23442c488d302ad02e64be80d900e602e44c483a9131a252434285990bd2090401c881705f62494071848b0ea21b5c04a8b8881c71cac4988ae309621b0c1dc89f481bf122c0b9866f142a263206cc13d01c6037c06c413d80e6055c09e4173958a21d209ec97d027a13d44b38a86827b04f44c241578ce2151c46885890b5e055c3c040b98172037c07180d991a21cfa00ec01d01b105be58a8bb912fa2aec50440b980e602e4338854711a216242d785a302af03241868308817302e44be898b13120254510413d9762185a05cc0cf017225f206dc039060e088c5cd89ef1501033e4c2816481030a6c0444073931a233c03980e301be1cfa039c97d00e604f40ab80cf102e233c06888bb12aa020c04085d511d223b403780db0752261449285e912921a1426c814315c623dc39884b0811f279c0478a2082af01bc51a86c51262205c46784190a7e14d429c884510a2214c2158560827b262c039898912fa1f1c51b411b931629ec1ff89e7068e22f2039c073022a262205ccbb10c2d01ce4c6897d1316262451b896712fa1ddc4c286f50fde01cc04080db023a1d22039c6f50fde262c4c480bd16d6205c3868351100613d43bb89850786014451a81310ad602e40f5853102e6068c3f6813d12fa046c3468072827b05bc37587f7125223a42c1413b840a17c40e5806d16922cfa05cca35046a071c0f9815680e7262412983c305360e3c19783eb027604f420789e301720c4403981688eef262c4be8989146e259c27a8a868e7f19c42c48ba482df19c447085470cce1cfc0cd816e89831304163464d8ce2151c089876e84bb094c326411b84ba046a3b7c98f0b1223442a38af516b91d3e4c8893f138d1d260f981df176206340ec4747932220645a247398e9e3422395c9851292203a391c96316dd1c7e0c785f714f51b0605880b70d811c460c687108c472ff431146658aae18e2279c241051a13ca08bc24f022d12be35e84ae8cbf197c33288b882cf278c0b3840b07dd1c764c7881716351c4e5f28bee86ff) (ReplayFast.packedGroup 6 0x7f429c853b055a1a9c22481030c3619644c388e511aa035434981c909d206e43b441b1818200a44c68aa112ce13d43fb867d0b1207cc07484cb017a05943388b29000a263c4438161171a1f8c47288cb01aa1a4c0e181c90ac613a410180f7047a19640d880cb156606e2107c16503e606a20e2c029130a0592011c2fb07fe0a6c0358023058504f668488f11a3a0e5c3ce8b1d136103a64c885f70b8103060148005131e26340e285f7018220bc28d8329065608144c440c1818226240e28029026226344c58005131e090449f84f50bee25943388589105217040b28b9d087612f426589851332175c1c883f504fa0c4448640c1931a071449f85f7005225944148917017a162409e86a70d5e081c48e8005131e262c3e3822302ca261427a85c1099626245ce8803048212f4067843b01d20fd44cc83d3074a0c4c52780c10462107a102c09113160f6436741ff825602444c582d307b21b2c4fb41f193160c1c32b40498092160201ac035051a097a0b6cd1d0b6a2ae2040c23702da02020e2c02909ea262c4c8829b000a263c4b384cb0d962624048843b13cd068e3de81a2837f2d0c2a08b4712d106ce3de817506ea36920d7cd09029634743b28a611b8a05ae6cc816a834b1e4c4788797017e1e7453a81a382ae37141b887650295026619f8d350131064e69983c883231d646e1417b8a5e1e7a0bcc52f1b6505d6520879e82d729046d941679a4634e20b1cd210f29056e6908d3882b30e043a141579bf21f020a7cdf90ed9052e6fc83d0828737ec3e0413f9bf61db209dcdfb07a104a6036836080171a7419c8259176a2ee452a8bef0ce62b2c52b8afd1a4234dc05f8a411b6230145038cb9199a2b0c6848d1d1a66297c6cc8dad1b8e1aac263800b0e861e141d584e30f261e5c3de84010252128c7124129869611141d3411d86fe260a08dc6450619045e35981c6822315ac0ad410f909619a2082c7a3093103d600985ac81df046407740f38da2262a071c4c11315037e2f786d281b3196c4c140cf854e144a066c31b077d02ae090810e8123003404840938c562622047c1d706bd00a64c68029132217dc4b18620809b0ecc54d4047815627e2014c43b131a00144c78047005236943388989022a37340268cb109e60bec1208a5b164a166c049829b19fe023c08b8b97046e033415282a70b1228ec6fd8d3f198a033c5d8818d03e616044fb8a0b17160cac3eb871105e60f3c0ee890d126a05fc1de87fb0d6e036409f40cf800a364468a898d0d9a1b6c010878f09c61e4c3cb80ce81b30d3c2f28208819f34544c686cd1b2214140dd869f148202fc69b8d2115fa295c0678bfd08462cac3278c04819f17a434284d9129209ac3328658819b1ea42678451097e0254171409393120904536404d811e0ea404988d7131a011c03789890b1219c4047837d000a033415382a5019e07f42248227009a27dc28b40cf91ae2634037867106fa263c20c81e7090229dc3ed81c51012152409587d6819b29b4049c989048100a621d8047131a28ec0478005131e26240668117012a00144c7808f008e263451d8989019a0a941538241078e0c7417d84111716282c171818d079e033c002898d008e023c4c78a3b00522624208824105f6296c066818d097e0404154822d04e2024c4f2844903e6012401d8590819f0dac002898f06da0302066c24105f60c74229820f03222da2014c43b131a011c51d808f000a263c4c483c708220c740148005131e0c744c68a3b061203344c4811511ae19c41be806f046a104405e82a5022e299c5a180d9019e079c27886f9151e1f6c210874b0cb2216c4318a2a819f0df42b382ad083100a6229863f005206440c98915019e089a014c98d008e28ec0478005131e26241e38411063a114c31f8893140206440c982f1122a0b7c18980df049e033c01440df863a2c844c68a3b061226241e388d70ce20df4037823514ce037c18e898d147618fc1fd83f3170a26241e3867106fa01bc11a810106da03e41a681f10476090c0f3804d0ace106429d81af12d205d40ac40df8e5a08bc12181e7130e13f206cc86b10da1582067c22f10de0d341b540cd91ae19c44aa81a2818306340f989f716c1024e2c486710d0a136408287170f4e1e8c4a3862502ae10ac46e897b0b4a232c46a88c9058a1052047c98d012a10ec4c289890bd226144a4826f09b21a1417d824117120b8c36b816b01e5011e4c48b371315001602380df07520012040c229158d01ce13c87d8800b2614040800504ae19bc4c48095012500164c285e9131a136434286350c76190400280bd0b32037c50a808f131205ac21d8073012a0c5c17d824105c6259c227888681270bec2cc80df08761a144c6807317122f7c36b816a8103262c06f843b012a263406f8073130a262414d82f714420b941418080811f205c46388e91455020606f8080810b07e42444047931a0014338854711a216243c0803d1312205c0238967171a09043648a270d4e1bf45bb8a3505f62284042893104090216468858916ce19c43ee89670cda05e406f843b11da1f4438688170a8e234c4c5829b0996046c3268407125224b4294899d129604a409d81ab0a7214d40e588651225011e06f843b008e001440b89890b121e044688547131a037c03980931262205c468858916ce)) (q (ReplayFast.packedGroup 6 0x96183898f0e4a12b408d8abf0a52089403480250a06099a014c65d13fa069c1484007931202444c28305131a252426c8989000a262c59b8a3d087a089c4c58029060e2614182898d1292001c6d28989000a2cdc51e8131026604ac4eb83d9010a085c11f89dd042a08fc4c58307042e27746808cb1009e309c5cb8259087a2f94045828115960eac2718dcd0db6263459b8a3d12a6258468a85b3102e151c46885cb0e82331452b8afd02c607c411f898b042e2cdc0c7898d130a252426c814909d208c443283d7038218c415d87b103fd07c65e688d3017623c40f88d8f072e1e740a1837102761d946e28a75163a34740448d09164a257c11b8713162108564c780f30652085456680b8810b262c002812b07b2275c0998131060e26344c2894909b2262459b8a3d12b6254c21e833d040a27dc30e8aff179a263c03481e50e82272c2a388d10b96046c078884b0ec221342b480850381089e113898f102e08740c78195032e0cf405383d908e2000410b822d08f604f411484ef03a206143198ae30c1e2bd2116c4d301ca1efc1eb8230845306540cb847113160cf410b83d9131e23442a38b3711a6263426c814909d208c45e983d7057508764c28305000a07540e681fb037107c61ff832914dd02e611f898b042e0004183898d09b20b040f8832900da08c4269821d0ad1021633f84a4805326141828989000a262c59b8085131e0ffc0148085131e04cc09589d713160f6405c4029845200041508329043629bc0c7802903f207ec0dc4029931a261426c8949014e262c59b8305132e0aec46b895b12a626344c584e905ee00a415c812908f508a64c283051312001459b843d067a07540e681fb037326344c284d9100606e2113c98b07fe2614182898d129213644c48b37147a0c1c111822700020a84194823f058229bc118818f01ca15a4053847b0439089e4c5898d130a136421e8989000a2cdc401833d03aa07340fd81b8843b04f42b741b9938a265c10640b993160ffc46b898d130a252426c8989000a2cdc4ad8953060e081411182c1065208fc1188a6f0ad2063c0538028810b26244c58b37087a02e400a8017010a262c4c48b37087a02e42a38817147a256c4a981310266172c3a0898b131a26144a484d905ee0524274884b10ca070433f8a4f0371083e11880e4810b2cdc4c28305131a0bb44cb854711ae252426c843d10062eec0aa820d039a06140c784ef010a029c15981cb065e199c28a420d931a26144a48b6d038106e64c582a1042e0b045af82ba800f2624002898b166e28f44b0843d000e07cc0c689cf08220884597849d022a20bc18e812f07b2263c2dc852d0a8e234442787248173151c4c682ed11ae26144a48005067a187404281eb0bda27dc0dc81d4800f26344c2894909b210f44c4800513162cdc14d82f70292217c4368855038207e408a80070172263c034854711a2046a0ffc67f0d2226720e2c98f10421dc20e1c8d7037e254c10641b983f607e44c6898509b2200c0ae89ad166a16144cb41b183e610ec04a854b093a0454097844a82cb06340f9898b03aa045409783d90d9619720b0c97b11ba16820aec3370c65007e164801e827b265c5994115825606540ea40f78fd219dc39040ef91ae1bd418140e98a8e205c46988c10d4e19d433b8b4a8197248c414888d176d0306349867508ce16a205ec63d15610216176847b11c20edc2f58481063100ae16882b6804706ac3ae401f84460ffc5e982d10006007a010c96110d2262449f898b07fe04cc095812f07b207c43658307044608142388a77000208c40108023120100a63db8bd30f6215d444140279316088c183815c80471bfc2c58aa309ae1f3c094402191a2235c4728026803f05fc03c40079316024416981ff0ba5001600280c113120452002c0c1005226345948005131e001c0a980390762071417d837d012a077c1d480ef15d6079c01582dd1529001e0e280c10052263459482fb06fa13d44b38005131e05944c484f3048203a451d84cb003e17cc0d58161171a239446580d5000e0304014898d06fa007c2f984f510062cf42c4896701d2132c0e2820301ee0084107823d004613a2003c1c901960df427a88030be62cf43f180bd01d216243388b29129600842a08085000e17642d58b9d007a01043fd81e30a05032e0f9809115b200ec07d8448810b2aa4324899c804706ac215876b0196159c08b402186fa13d440185f3167a06ac2c4894b08fa19640658a350ace158c3b58116803f0304014898d165200844c486db000a263c17d8241198a1e3c4b384f501d2132c51d81650ce22e5c0e2837d0d9a364426d87f7012a10ec0488bad1a2a2a8400f8989018200a44c68967012203a421d84f50fee07140f984cb14760904002898f02ca2b9c08084110d6210a404282db054a0124142401f9b4a06c400f802319fe138c3c9813d0dfa1bfc0d581fd0a72112417580650c3629dc2c08659043219ec4c3827111ca09a209ecaa11a2a19f466280bd04b22ca4658880309ea259c6e686cd110e05845c687e3162a232c20481d717721a4c0e1842309d22d542878383164a295c13f8afd12be04f20d8c0c1005226344c480e91652259c55084f50fee19f404886710b1210ec0e281f3099602f41208005131e13cc0b2837d03621bf437f81ab0ace) (q (ReplayFast.packedGroup 6 0x2b142fe81ab0f4e1e8c09e88db0aae15040e0867f0d22232405c8953006a0302010c43b004100d644285db0af1008604a844905f6224a00fc005003e07cc0c6843b03aa04640028007003e07cc0c689cf0266008407788d70dea02e44ad803517fa25844c68aa1100604bc0958b9704b210bc0378dcd0d9a34546138095089220cc30e8bcd17ca186c4fe81e30386022c5aa8411081e102c02284e90ac2369414a8cc5047a1b5401d8083105a29744c382b511de14143258d9103ae2eb448783e117722b2c3c780d915762c64532862d11ce1e4c1f688f1072e1e740a1837102761d946e28a75163a34746848cff00c601a201dc6f5131a200c46b806f108e04f42408147129d00d64c689490bfa070c04a8bcc804300140d8801f800a007c08c8989006a2634003806f000a007c0ef81190aee26144a484d910060094106843b004100d601a843b049e0a9456f4035800a007c08c8144804307e41b7401f931a26144a484d9000e01bc182801f08760a9415389f70042200c56286f5132e211c23d8a8f03ce236c19e8557123d00864c68007003e261400282a5054e27dc04a843b11ae10bc4a484d91312203448f81cd039e1534081855713ee025421d898d1292136417d82410b020b8c25084bf0a9205844a7401f800e10bc4c4801f026210e4100401f930a0c1446b898d000e01bc4a484d9003e00d44018ac50dea114423d80d70606025409e895312b6236c0df8021014d00d64c4843b012a224c17d4021831e073a00fc985060a235c4c6800700de252426c80050266007c56286f501de13a44238745027a10ac04a80c9014e051c0c7861c803f262421d809511260bea003c005000e046401080071316007c4f08095010900a66e286aa803f262c14d8007075200140038119003e0082012c98509f2265c0c2855d0381008621d8ace803f001c4c68aef131226144a484d913160bdc002819713c204644c58095113a093c56f8999003e29dc039401f800a065c4f0898b07fe046404a889d049e2b7c4cc8a770436084c399827b008605a4088400793162624002802503e606340108029131e0ffc0358091060e088c00388e5006a023415082a307b227dc0248a77022a03ec1ed803b00f20f5415b801f04bd02364c5898f04460c1c1ff86cb01e60aec53b8078800f10ec003401f815202cc22f4007931600a44c78223060e00144c4809107fe00940c689cf03e6001c4c68b37100604540ea816515fe0f641028133127e1b2c07982bb000208fc19486a711821b2408787c9046223b4446809b081e107c29b84550f62180400f406b93160014012818d03e6001c4c48b370dea235c05c843b03a900a621d802911a2151c40b8005004a06344e781f3000e26344c4898b166e200c08a81d5026604bc2e580b9111e0f6412b830701be03a411e84cf00c627dc10b89dd00d6262c18388d10a8e2634046887f12f202545e6406b823a0c1c10b89dd0daa219442584630e4a046c305806b11a62a6c0e582030421047639b894b10921c2a074c98b111e0c1c4688817131a200c27480e9095a08944ee808c81d321245ab40df931604cc447830711a202e412b88170b9626340d581eb09aa27dc274821713ba0234424884b01c902364688547102e262c392811b080e01ac15d82cd159a0232014c02511a210ec40b8005031a273c0f980071312262c59b898d03aa04cc05c86c90dfa00a40b2408d91a21edc3d880e90add00a644689c0804300940108989000a262c59b8305138a265c4c6894909b200940c689cf000e205c46880df004607ac2f680e5025210ec2a38005031a273c0f9811503aa04bc2e5873d07b2212c08e4021931e10ec002818d139e07cc4c4898b166e263408a81d5025e00841ec873d011a00a208ec3070235009621d8024821f262c1118091166e04ac4d283d9040a095c0d58329041d009604a802480d30ffc5814025800a26240488985060a262c59b810f130a0c144c6894909b2001c4c4800513162cdc40b854711a206644688547102e26240488985060a26344a484d9000e262c59b818f032a065c19e80a708e20f640008217045a06ac23d813d0eba269401283cb0bce0e3c0348231030a15a42778bd3023a101c15d41998c3a087427781310266269436488d30dfa06ac4cb8aa305660554514410f931e043c0cc81d5039a07ec0dc419993160ffc4c48091166e2634098812b00420f64102832907d5043e4c58223130a0c144c6894909b22cdc0c78195032e0cf405383d908e20004012822d035502e6098813301ad02164c78817000a2624048898d03be27344c2894909b204642bb8b37100611940c28349031e0704000855d132e23440708069931e26344c2894909b21fd457187610daa12b40cc8568800f001c4c4898b166e02544c68005087a077c4e689851292136408c8577030a07042ae81b8800f025400340259316086c23880b9045a11ea003c989000a262c59b8a3d12c210f44c68803000e07cc0c689cf0442127441981150c3a2f3409783d903c62bfc01280051312262c003818d139e10f424e81f3022a04bc1108b37147a2bfc4b088d7117e01a400281f3087a06345e6854711a618741db898b131a262459b880302ca1c6c59f84ad021d01a64c78164804b05944c785210a8e23444698a9b004a212442588810909) (ReplayFast.packedGroup 6 0x444c780011322207c46889210a8e1c945a8809500aa015c2ff84cd006a212407e4035806a11cc0be847a80af264440f845c80ab007c008898f000226444908005012a1114266898d127e025a01ac43f088a1de2008c001132220a40084009927a0022009cd291a56125416687b302ee018a008c98d00022ebc0088015002600340028095131a007c0008991088a258405189850a4e262c5808988804f198c0d14011931a00044c8893f01fa00044c8898d010a001404a801f088a13343a7898b004e005c00885811311009e4c68001000a025400f8991088a13343a7898b05ee340404289851312331444982990dba101c4908027131611144c48cc51a02235c01a402780462e2c1208581006a239418f8269089a017402a8061004d00d60008991130a26340428005012a1b744908d91080e0bdc4498299003e133469f8d15172e0964613808700462be45e78b8b04821b6c2c08b251b9a0b8c505878f104e00d411b84bf09c60e2c034828103aa07445658be500ae01540f181dd17de057c1ae83791622017c07c8093170236940d2406b83ba07ba00bc189013d00460088017048e25b2034c98d09b226442f789430c6607e4035815d0c22183c0b04023844a088c4c7854712422d3a00fc1310002264403c892300d2263c2a388d1038a008c4c4824105f600044c88079124601a44c788d1103e151c0cd8725131a1d3c5d7818f003d008e4c8881f12c200fc5608022803f025400089911246275c099844513aa0b8c5e6801f097e25e4482847c80d300044c68085000226444148001132201a404389890db633143c784f304820bec00280951a7e263403c8527130a1b344918d15196204c46e6812f13ae04ac0998b9704b2309c3a7893f175e063c53c89d516022f1c5c58833179a0b8c50581e319fe2c9425f837909c608dc3c984230ca22b2c52b8afd11e202fc2c78091130a04041e380f9013603e41e38369081a24d44cd817f011a08e204dc9eb035102466d281a314ea2b546c88a610a8e234468e88d31a1206ec2a7408d82a20822045c37112be06ba03cc98d00f20004042c99112c220a45d74079931202544c5812b025e2c04222898d000226444148bae80d301e40344083932e2aaa03cc133026200044c8896111ae1bd406b406b8a122642034c0690de600044c886f9111a26340358923127e025a035c0011322095c04a812f0256262c276896c80d300044c884ed13122634000899100d6248c46b8133026212ac04a812f13ae04ac580801b105201bc47688e90e9e2544446818f00d212045e68073858e18342d1406b8002264404a812f0256262c1f182f7131213b444940698f461e9c22c81be80c72e3c3a6404d87f61132024c95301ed00d64c284d9129200d2021c54711a213fa01dc8030f4100964688a7e8043109c1fe83ee803f13bc0ef811280170b140e540079b9a1d92000c43b000a002c0c681f303aa04640998115000e263400f81b11542200c4c48091012a0bec1208449106618745e682eb03c60c4c188802100d2009400086fd08c2169c50a823d00ca1ca44c780b30ff6140c49a83d5036e06b2012c0251312007c17d8241000a0254048800b03e6045422482eb06220c4c0c681d5179a20cc099800703622a845ba8541008601944fb803b14ee086413883f50dbd00964c48007003e002c002818d036207cc0ea81190482024408a8449012a20cc5e6861d03c60bec175831306220084099898d100600944a7823d09aa0134041898711a223944c780d5009201943948591016611a403187fa80930014005818d03e60754468898f11ca007c17d898904820254048811508920bac5e6800703622a844fb803b04320d6a012c989003e0bec1208005012a024400581f3022a112417583110626063430e81e303aa04645e688330266001c4c681b11542200c27487170f4e1e8c154803b03d6019401280830a76010c4a7800311a62344472898f01aa072402488d311a2263c46a896112b627f42ba8503156a16aa024c0cb13fa102c281804913350096003898d000a007c00581b110061c5c15484e91312090404a8119026606344e78091035604f44a7820316ea13cc01288e501aa07240328ad313ed01a64a5893f0c360fbc1f4898f080e20bc2a388d10259018e0db8172809b06ac09e4049877a05c41bb404384820bec1018b7507aa16443fd804d01a900ee08c81330caa27dc569898f0e3a151c5d440258a82035c2d4895312b6176c0604021931a200c26c8949138a2b140a48aaf060a00ec4cb88db16ea02f44fe86270816140c23b899b077a25aa005c43b131a001c4c28005001615dc0ef81191292136401a8021100627144a7802501c207e41b74021901a2b3a005c43b004226344c2894909b2001c0058803138a2b1401a803b129d002e0108b9704b2007c658804f13121b6c0038985198a1e3c4c68aef175a252426c86d917f600143668d15184e34fc59b8a5b101a025417d824119fe2c9448f8be505c62e2427182370aae214c436808b0eb62fbc25f86d50f26253c5878dbb1b4a2b2c58889a712be0f7c58a8d0911e20e1c68e80bf14c2163c0bd8ad51b3637142d886c7001637341008d8e80770c140d5847b027900d64c28557014e063c48f402193120244003812b004226141828133131a252426c8803138a)))) (q (q (ReplayFast.packedGroup 6 0xf44cf8116828b26044b886e9022207e4314400b8a3e002a02fc2c500bd02ee6588b25026233144ab8d1517fa26043768b97175602ec5308d1d01462b4458a86a28273270c32185e11369019e036806682272604477896709ea136c08985f50b2a12440a288c28097012c09c411389ea23bc4b384db01ea1bf40894109800226044178aad0ce223bc2c9896708720c8c1c6898f1262284c50184fb0bea0af408489ab0bad051e24881458b3e2012026c30f075a109c026411f902e234408f4143930215fc34788ef0abe25244e28127078209dc551815509a104fe37a88948267235c12d812882632ff44c28bab172e007458283a0825304a44c5412f83f22f3207bc3cd021500ee4a489810d1e200c01d850681d7260407b80ea825b33fc1ef895719fe056c0b6412b894e028455382930369031e40b8a24816f223448b40b1899e2c5a018c0c7016e02c4347803082531f9c27e4127930215fc47780f681d7253c4a58559053d03a64c8885715e60a4415181a113f903864c6880313021ba426784e908c21ebc09387b5095212d42de84f90b86265a04fc409040e0de200ec46f175626045cb86ed160a26ca00ccb25160a2c540b785dd003229945928abb003a027a04dc943013502f64c885ff0e2900a605e802881931d5c06480e906e2052c0708dc101d6064208ec981131e23bc46884870ff212ca08dc9810afe23bc57a86e881d716cc6c840bd81d6370203cc0791409015602a8d1c80c323c403086cd0179029605180611a3a029208cc4cf073d045640084de80c7088c1d88a8b0fa9004e0318a6100262b42089c7090cbd04462b88980804f23bc40b8026816702cc5b983df1a5234ac24a866b0c45043e4c8893f105201bc4d041018bc61ce207ec98f12621c7207cc6fd116d030e47d8a7501f21ef4061819281db2b4468e8753163a064c07d40c39a5234ac24a80c30f8a0dc416580ec81f7263c6c880f8800f05ac0d980c106e2001c0a540f982d606cc06183710276001e06b800706ea369448140f78b76283416a40f58d1228d43fb40f394c203be2f187391a39023e69f80bf1a2a023a062c1f90d12215a05ecd011571023e53a8d1d01ae298405e890306e2370406240318062072c2a98638808f37040704011864e00441c58159011e1e1456583ab16e602cc6948d2b092a0f7c3dc804681db035c09d4073815e01ca01dc0b5018e00ea01ac3c503ee00d2006c00d01e903ae14b8d9b0a3903a66e3814e800f371c00340e19b8e1aaa06fcdc5029d03666e2813e81af371400340c99b3636b2062cdcd0dc5030e6e68142818337340ab40bd9b9a1d9a05cc62d02c502ce2718162815318b43c940a788061e4a047c08f0ce5028e5618d0a80cf019c4be40a185562622048c2c7012100860108990813f0dcc4994009900e0022024c8d50091026668a809880b70904177805a813726442f78b4081230bf439a40818b8a172423a40118102004200bc017132102364c8893f1242025a045c99110522eba03ec311176501ce06185ef00e501e609089bc80e7157c34781e880d310dc4cd839500d101c61fc840b01d501ae5d981db133501a617a81e113b5018e3aa8a9c80c31bbc0b3405f8b8e2f2202ec25301420c54273405b86220b8a02bc051018901562b68d08806f366c0bc402b91a2126a013c8d10afe230200bc9630c4100461938b86800b0e6c4f94001800226444148005131a2eba002c005002e07cc008844506dd005e0008991130a009c000898513222504414801701f9009e4c789210db9005e4c4801100022634042824f012a2614293898b1322077c22289d516021b74076805b174100460008991002e248c008882f172e09640028c27131a34542938085127e1d3c36689851a7e063c2ff85fb175e29e437081f3012a27544d48833179a08844ac81d503c63734095812f005633fc4c4802713120902013ca0b004e235c42381bf090201ca013ccb1010e1b6c17d8b8b178e29b41718b2500e212fc11b89f708fa108c01b8acb0756138c3c980571136331452b8afd11e202fc2c780551b4a01741bc80270a8e0d1c1a08a9b14f901764c785470499015e4c8898d127e021417d82e3097e11f4417874f031e2f342ff892300ae34544c686cd1322021c6588527172e09640428bc7164a08dc2118acb0756138c3c9882f0e9e194417d82e3097e2e2c36d8a0b1b9a2ebc4ac8985031e08845e6893f0dc234fc2798379198a295c57e88f1017e163c02e88ef175a2c1406c895f1a123474530817b02ae0dc40a587651b8a2b546d28367131a225c47488670e6e1c5c349823d08ce106c0d485a500fa00f449a817f04c501766e689910a4227ec6c880d502ea26d40ab8a070115015e4c78a1516fd01561b2832c805702545808988802f005c008882f000226345d74017931600440008991000a11144b0809505ee26244498071053a27dc01580170b0100ae000898b000a26444b08095088a0bdc449898d127e0044417829d00e227dc2668715080e01ac4c2802b000226444b084451316261446b80548057008c1208b8b0b020154273805b11ca16dc26c84bf13aa09a422680b30e3200ac49a4055800a0bdc04a8893053a004403889f700022f1c120858109ce016c25f806903a900d618984350685007e4c78a730d7a2dfa008c005003e) (q (ReplayFast.packedGroup 6 0x11241aa8165026e12841dd8103079a044410384a8804726042bf881711a2151c4988043025e0f02010c021012a0bec120899105360bac1898311043e0634000898111de26342bf891b046608ac038898f102e2344015895b12ce254c419800d129621dc07081f903a62f340f18a9b0c5d008604a82fb0482264414d82eb06260c440c68001130223bc2bf8bd50a5a044c4c7840b1066088c026801982c2266a006c98f004214a40c185de800f26344c480950002260449f8007001a235c12d897714420062006c985000e06344c6893f012a26244148001130223bc5cb8259170e2eac0028d150afe32c417d86db0482021c006898b19fe1b344918a3b184e2b2c1d58b73004600a44b086ff01f100a669f8a6d178e0b9c15382a507ba2c9425f8131129e11f466280b50782171c0968957028a07e42a88111017e2ae422d81d3026e214c436858f03ca36ec6d28d9102ea023a011c98d001a262c12082fb031a24fc04a882900022604477857f004602540c6898d001a262c51d883304820bec49f8001130215fc014892304820bec0c6898d127e20a40008981097223bc2bf8961122e00ac56d85ff131e0134009402994da0b9c15382a5097e04dc4a784b70781008e45c874104a21a1c4ac8a6d05ce0f7425f894f08fa02d41e081450d022c2a00fc095009618145184013931a26044018aa1022e253c28180b5027a0514230400d84820bec0c6893f105200044c084b9012a288414d814900462584419800d0dfe1bf43ee81ab111a02dc22b883a801b25840c6882911de15fc128802b15b6263c35b804d0a061742003c98d127e00044c0800d11ae096c00c898d0002260400688d704b61c0c5cb8259170e2eac0028095131220a45d78963184e2b2c22180851a7e24fc25c8bfd1a2a1bb417b801f11661bcc37c8a430e0a01dc6628bcb021e223425f8b251a02023402f84d502622dcc0498d9103022c544788797161e1a8c05f86470026001a00fc98d010a262404a82f711260a6414e8001130200345cb8bab10522ebc4b188ef17fa2614376805904a61e6c02e8431026e282c25f8b250a162ee408c81e303ba0de45f28abb131a00044c0800d11ae096c3818d15172e09645c38095131220a45d78963184e110c5d58005159624fc2bf8bcb129e34045b98131198a024c47880851a7e02fc2c789850a162f94477805912b225445fe86ed0db603346d2819d0f3a2864587864b099e299422886470f6a1ebc55c84a9162a34740f280a114c236443a9816b019100664c589230e961962009ca611a3a2ae436d400d80022e5c12c8b87175600144c68095131220a45d78963184e2b2c221895912a2021469f893f17fa261468a89810afe32c417d8241178e2e2c1d582e3164a12fc098801900022e5c12c8b87175600144c68095131220a45d78963184e2b2c6588085178e2c9409883a3160a090417d82e3097e110c1d58b8b0db634fc49f898117fa261468a86ed00460034459805f02b6058400989890482008c0008981131a02540428bc705f60b8c25f800d00be05840ad8829175e226c4598b9704b22e1c5d5800512c6309c5658cb1164a04c41d18b0508860eac02d8b8b14da1b6c69f893f17fa261468a857f0dda16cc4908097031e20cc662899b12ae1ae420980a911e202fc2c7801f055e11f44a780b50b8e2e0c0f282d6803f056c4cd86b9036a340455c8d1d14c205ec06083710296035c01b87570ea62b445328be51575004e6c88cc512ae004c20980611a0202e405f83970d9a253c00380b514c22c3c68e80a3162a2f940954013996233144ab8001175600146138acb17fa34544c680b307be1e5c55c80611a3a02fc0038be5002500664c58cff0d9a248c4e3847d129e2dcc1ef88f1017a063c05a83c10b8e02fc4198b0f03f21544340858f03a62f345f281e303ca007c04f8d91005222cc0038a61003203ba014c175000226043768bab172e26340428bc7164a2c1455d80b504821b6c6588829175e258c6138d3f11de34542bf89fb01aa2e3c53281011a3a2984003816b01be0e2458a814b198a00a202fc829175e226c4ac8951127e263c3808a4d11be151c490817d10f621f404b888d0016037406880d30a3225c2006c24105f6008c4ee898d010a29b414c800d00022e5c12c8b871756001404a8829175e258c6138acb19622f1c592813107460b8c25f844307562e2c36d895912a234fc4c088ef130a34542bf811909ca056c0b0824b04c21adc0c5803d051e09cc4198cc5021a255c10586b9014e104c47880bf0b1e059432987411b2214ac003805f0175059609b86a48233258c4ac8951105200044c088ef131a15fc04a898f17aa23442a3813711be142c43d84ef03ca09342e2811882c700f45c14161874a2dc20afc1dd13750576236826c82b7078c1584159831a114a0abc931149605564c5842b0f9a10b429984c5139104be09788d28063250c2f784d9006101a6129818d03be10fc04a812503b207dc0f6829b144226644c6870d062201c4034411d931a0df44c0857d0d120f044c789310856253c22884cf0396286c42c811c82a3262c590818709f9053e4c0857d0d12184a0a4c095000226042128a20825304a4500860880ab298455d805480e301c44c8409d93220a6c0c68b23013a181a030c5b500c1045e35b8263044a) (ReplayFast.packedGroup 6 0x26440c688ef131a15fc56e813f144e263c3e687d3105e29ec075898a800b02544c480030002260446b825b000a001c4c88a21130a262c217818d06460f3c04a8a21131610bc1918253141609f40c6898d001a262c217832304fa094c0c6898d012a252c30d8421054e0a9427e8a9f003100364a784bf02a20b8c15382a505fe04dc0af83911335001600089810006235c12d898d000a2624129800311ae26140038991031a263404a800113020bdc14d821f06a20bac4c784bf102e151c06382bf0fbe02c450c4005931604cc3f38a0f154220fa001c985000e26440c68001172e09645c38bab000a2ff468a898d13122604376809519620bec120804f001a34fc5108a6d178e2e2c02d82e3131633fc15382a5164a12fc3668b0500320e0c1d58b730006263404a8989000e26440068a2113161b3468a8cff1962013c0008b9704b22e1c5d5800513021bb45e38b25160a0e0c1d58b73130a090453682a5054e0bec5c5805b05c612fc00c8bfd003a34fc36d818d0afe28e42708023131e36442798797001e1a241e08cc50376295c57e88f1017e03ec5f28054801f34fc04a8991144233fc658804f00022e5c12c8b87175600144c086ed178e2c94582838307562dcc6c887970db6309c09883df11e202fc07d8a611a3a2ae46628956800711f44a7814f0046000c613898f1b2204c4009879707be26d45f288f1157602fc53280f301f500360078985000e26440c68001130223bc2bf8a3d0fa20034012898f002226240008981001a00944c78cb1009e1b6c0078cc50f1e1f7437e86ff147a26140038991031a34544c6861b0536262c67f86cd16e6262c024898d128a24dc4a58985132206344c088ef0afe03d4613801f13021a9c2e4804a803f007c0fa804309d210ac3d186950781007e4c080251b2234544c6898b0d9a33fc6588cc5172e09645c38bab000a2b2c52b8afd11e20e5c5fe8b250262255c00f8b2513021bb45d5852b162a1a8a00fcab901d900460088049147a2604477898d0afe15ec4a783c10b8e1a04088855b03560394022885d0d4e1a4a008c9911316033c14d83ff13ce01fc5cf824a801b003c3e887dd0dfa1bfc51e889f001a00444c28007132206344c68989000226042bf8095154203d44a7801f016a0f045c181f901ce2f345788986802300344c28989000e264413e800f115e33143ee86fd0dfe28f412086db05f632c40c68001172e09645c38bab000a2ff468a898d13021bb404a898b1a021a8414d821f04560d442d9887705d62c946d28d8f161e0c4407a8b05162a309c419838304fe1a8c008809d07be255c0808ad113e2018468e80a502720e5c0ba8a7501b20e2409d804712062f9404c400d931226344c28007001a262c024899104fa003c3ee86fd0dfe28f412082fb031a00044c088ef0afe025455080f5004620cc4c7804d07320c8c1e789350bf22794014400d9296264413e824105f6063404a829b00e20d442ac82eb071a0c440af800c801f262412082fb130a001c4c88001130223bc68a898d0afe025401080010056044c00740219a7e28845368bc71716016c171898b19fe0a9c1528b25097e1b3400c8bd5005e00044c0857f11de2f544c686cd097e345451c84e100420df42b2803510b2121c2b3403586fa260438788ef14561ad43a88147037900be23e814f004332c40278001172e09645c38bab000a26043768b0507060eac5b98d910f2e1b6c613813107be23c405f80fb14c2347455c8cc512ad00660c6898d000226042bf8095026e12dc0af83c1129e28e427080fd06460e4407b4013816a02bc12082fb0002260406a82870766058c3fd400f930a02540038991031a20cc00089810afe23bc0158bd5131e01344c48021131601244c6824105f6200c009894b126e251400781f50086114421587a50f460f0434a808100961d02007c001130215fc477802b17aa36444c68989130a001c010898b0d9a345467f8cb1009e2e5c12c8b87175600146138acb07562dcc592813107be23c41cb809513220634419898f009a13cc024824117fa1bb44a58937128a003c4178859079e108408880750b8e1724254858d0376081c1128019160a309c65880351b4a2f9455d8a65020234740618ad10ea5003e4c68001130215fc4778bd5131e063430d82a7128a24dc4a5898b1542200c02482fb11721d0427287cd0fbe00dc215800f0842283c53b873b005e2762007c98b131a10ac007853303fa089441c8448801f26344c58aa11006072c21586b5008a14cc007893880272634401898111de15fc2bd894f0b8e04442ad801310562174072813c802726044c68803129e171c088855b07821a045ea898f0e82139434980450025012e42c81108087143c2868629092d00de4c080b5058a051425a402b931226140038021131626440c68001130223bc04a827d005604244b38a13131e01341e7898d000226044b381150afe23bc56d870f0092090417d880315420df427a8565029e1f843d2894b126e1f8c2748b950c5221640f68935022d00ae4c28989000e264413e8021131601244c6824105f60634000898111de15fc04a883310062a84011898f009a0e6419183cf126a27943fd86b7007a0864014894f016a0f042e38b830aa2044444c81370ab607ac08b402984320c8c1208981126e251430d810b054e))) (q (ReplayFast.packedGroup 6 0x1df44c783af07fe01fc5348253024a0c8c1c8899903b20fd403e4009800226044778005012a26240068a2112ce164c00180db007209044c78817174e09941458069004d001e00280010d122602002c005131a00045778980800b000c0068009000e00144c481df012a00044c0818d15ee048c2bf89d103a626f441989fd03f210440d0800b05221972005c00b0d522634037898111de252c401857b1542003c4018981026a11fc37b400f8ee6155403d894d137e0444248882f0ace22242e78b2101c6020c4a9869280170ebc17d80390482140c3fd4009801226340008aef130100260038005131a00344c4800303be02540008981031a2bdc0918bc50afe27440e989bd03f2002404a8001130200342bf8003178a263c4c48a2100261bd443940098012003c44982fa801302540008981001a15fc4c789311312000c0ef82fb0072090435482e511fa002c4778405102a205c5d388c705f20244004842b099204d2007c98f119e2052005c09505f62624120800303be00e447e82e500022604006818d0afe263c4988159105e0cc439380650016002426488ef080a04d40ab87cb0859002e10183d51162098c11283b310c10026498895b0f9a1f7c4a98155082e1cbc24787a700162102003c00100062624006898d000a001c0008aef1301001e4c5829b012a26040c68123000e197400a80e8800f262c04a8a2100261bd42bf8bc510e6263a002c98d000e003c00480051309003e0068989000600044c0898b002e006a003c01b131a02544c4800d0006077c0038001130206342bf81d303f2005c4c58923001e04a41e0400f800226040018989001a005c4c58923012a077c0c681d303ee20cc5e2800705f600e41208a6d11fa00644c783af02a613cc3fd83b1126a2bcc1438503159202441fb83f500ca07243d5833b06c500264918203012a003400181df000e26240008981031a2f1400b857f03a607e40048011001e23bc2aa806f00f61b9408889bf0922254408280e311f1003e0a9800f00ca2bca008c0031312248c101809503be11e417d80390482004402083d4803726142f7898d0002209c4c0401992c2262c2028bdb0195005e04a857f178a28844b086e5002728840ef850b01b6263c08f400f85f600e41208a84801b26444c6800d0bee005a006c00113022644006898d012a00c44c2800f0026262c00181df0a16165c00d8a5311de0064087401b800226040068991131a00c44c2800f1316248c00d40198e9e12440c780c50281004e4c68001130200344c88031130a003c4c58923000602544c4820303be0bec01c8241002201041ea40118ff622c4131898f044a0ecc2a28b4c801b2634009898d00022604577898d012a262400680110df21bd4001877502460484580810f1315004e4c885f7002d00464c6801305f6003404a80031312263401c801111261dd400c8153148e00cc2df4019932200645298989000600344c682fb0072004404a81230eea0484580898b0e9e26344c5899100022624001800d05f600e40088a531246095c04a82e3097e26040c78905018a11f408d4019812a2624001800d131a0bec01c801102461dd40908b0113162644491801a802726140098bdc8023264437f89610dfa22345b7898f00c605744c5400d931a00344c289910bde00044138980801b26344c8800d001e262c00181df0032258c083803f0021006600680950002000c5e28991130223bc02c4011906a262c4918095000226041be8011037a10ac304803d058e0c0447e4011906a164c33c848d0ea1003e4c889890006077c04a82f7131a003c042898c801f224c14c829d148e142c2c38016801b0064001803905f626444c4800d12c603fc4c780630976262a006c003012a1dd4007801d1322000c3ba81210246003c4c683e3131600044c48011178e0bec120809505c612fc0ef803911fa248c4c08597178a003400f895111de2604004898b09560ecc46380910b3a10aa00fc991103e00244c58a4b0a7a22ec47583b3119a0244349842b0f1a14943b1401d931e054c52380330b7d00664c280131316149c4c640139322000c4c480db131e263440f809a802302144c6400f812a262417d8893010a2632006c00113021a240fc8003132202540918857031e062c0a9898f1242025c49f898c800f0f9c03c4005800200c44c04003800600040934003931a000c4a48989000226042bf809505f60904002898b000e26344c48003000a262c00089810afe23bc01d400785c612fc34786ad08fa2422002c24105f6263400089810afe025400281431319001651082e3132212fc3478073121225ba001c0011302000c46b825b131a02544c4800713222614002800d1442262c215842f031a23bc2bf801104ae29ac47a800f100e1ffc009898b1302252c49b88590842044403a84fd0b921a5a009c6590ac21d2c42e892b125e2de2007c98b001e253a008c0951312000c000898111ae096c4c28007000a00344c88a211316004400180951312001c4c88001130a00140068a21131610bc4c088d704b606344c6857f129624dc4a2800f097e1ffc37d84fd0cc224bc21084a911ea1c1c45a4011929e12fc17182fa801f26344a28a39126e252c4c5842b11ae2604477857f08a2011427081450d7e19843f987f1095204442ad885914c500364c088d704b6) (q (ReplayFast.packedGroup 4 0x2e0fe800b0ae6211a005c001000a001c00680090536262c001809503be2634008800f085601bc1be898109fa0b1c180806d00ce00b422481fd0015005612a898111de079c02b897e8027262c4c7868b1079004600680090536262c4c680051476000c0ef82a5054e291c04a818d03b207dc0af8007000226042c9898905f600e41208011075e1fec1d8893515920f3c195834506f6004a008c001130223bc00680090536262c4c680050b26263c40b8447126200442b980530d7a1d42008c2fb1312090404a8001000a0034004829b131626341be8981131e111c00882e3097e0472009c14d00a228fa008c98f1302280a004c989012a002444982fa801f01bc4c0859306fa123c20e80ad01e2002e52181bc80132634004898b00162ca4002400b8006003400583af0012262c0028989012a00044c082fb0072090417587fb131a0c44189828b14762bbc5868ad9081601ac0928112801700044c088ef000a00244c585931312000c0ef8095131e2dac40b8241088e24c417d803901122e9c47e898d1592101427a837d044a02440e3893900a610ac073846a80132624120800d0012261404a898914420bdc0038005000226044cc8a71131a12fc2e68683129213d42494009801a06340028095131228844b380011302164c00181df0012) (ReplayFast.packedGroup 2 0x130625f400084450876022c4c64001800226044c68aef0006003400482a5054e291c14d898b131a001c0008981000a164c4c481df012a06340ec837d11de0044037800f00260054224800b031a0a6c4c582a7089229dc055819f0841))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000044000000020009000000000000000084020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000044000000020009000000000000000084020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000044000000020009000000000000000084020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 91, 156, 159, 173, 206, 210, 231, 235] 0x88000044000000020009000000000000000084020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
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
